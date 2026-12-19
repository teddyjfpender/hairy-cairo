"""Propose charged executions, independently computing all ABI results.

No execution, counter, memory word, register or output from this proposer
is trusted. Lean rechecks every instruction and the entire strict family.
"""
import json
from pathlib import Path

from outcome_image import Arithmetic, ALLOC, K, P
from stone_image import RET, require

RC = 8192
LIMIT = 2**64
EMPTY = "Out of gas"
UNWRAP = "Option::unwrap failed."
ADD = "u16_add Overflow"
MUL = "u16_mul Overflow"
SUM = "u32_add Overflow"
# Withdrawal, maximum net credit, main wallet, main data, error helpers.
PROGRAMS = {
    "felt_div": (1970, 800, 3670, 12, (UNWRAP, EMPTY)),
    "u16_math": (3890, 700, 3570, 27, (ADD, MUL, EMPTY)),
    "u256_divmod": (8560, 800, 4070, int("fedcba9876543210"*3, 16), (SUM, UNWRAP, EMPTY)),
}


def _word(s):
    return int.from_bytes(s.encode("ascii"), "big")


def _pair(n):
    return [n % K, n // K]


def cases(name):
    charge, room, wallet, _, helpers = PROGRAMS[name]
    u256 = name == "u256_divmod"
    terminal = {"felt_div": (1, 17, 1), "u16_math": (1, 17), "u256_divmod": (0, 10, 17)}[name]
    open_terminal = terminal[0]
    def encode(values):
        return [_pair(x) if u256 and i < 2 else [x] for i, x in enumerate(values)]

    for gas in [0, charge-1, charge, LIMIT-room-1]:
        yield 0, [[RC], [gas], *encode([open_terminal])]
        yield 2, [[RC], [gas], *encode(terminal)]
    yield 1, [[RC], [2**40-wallet]]
    yield 1, [[RC], [0]]
    yield 0, [[RC], [charge], *encode([3])]
    yield 0, [[RC], [100_000], *encode([3])]

    # Nonterminal rounds include partial progress, finite out-of-gas,
    # overflow, high limbs, and every conversion or unwrap panic.
    if name == "felt_div":
        examples = [(0, 3, 1), (P-1, 3, 1), (1, 7, 4), (2, P-1, 11)]
    elif name == "u16_math":
        examples = [(2, 65535), (3, 65535), (21845, 0), (65535, 0), (3, 5), (0, 0)]
    else:
        examples = [(9, 10, 2**32-1), (2**32, 2**33, 7), (K, 2*K, 3),
                    (9, 10, 9), (9, 1, 0), (K, K, 3)]
    for values in examples:
        yield 2, [[RC], [charge*3 if values[0] == 0 and name == "u16_math" else 100_000],
                  *encode(values)]
    for i in range(len(helpers)):
        yield 3+i, []
    for x in (0, P-1):
        yield 3+len(helpers), [[x]]


def expected(name, index, args):
    charge, room, _, main, helpers = PROGRAMS[name]
    if index >= 3:
        word = _word(helpers[index-3]) if index-3 < len(helpers) else args[0][0]
        return [[ALLOC, ALLOC+1]], word
    rc, gas, *values = [sum(v*K**j for j, v in enumerate(group)) for group in args]
    loop = index == 2
    if not loop:
        n = main if index == 1 else values[0]
        values = {"felt_div": [1, 1, n], "u16_math": [n, 0], "u256_divmod": [n, 10, 0]}[name]

    def failure(msg):
        pad = [0] if loop and name == "u256_divmod" else []
        return [[rc], [gas], [1, *pad, ALLOC, ALLOC+1]], _word(msg)

    def success(scalar, *data):
        return [[rc], [gas + charge + room], [0, *data] if loop else [0, 0, scalar]], None

    for _ in range(256):
        rc += 1
        if gas < charge:
            return failure(EMPTY)
        gas -= charge
        if name == "felt_div":
            i, a, goal = values
            if i == goal:
                return success(a, a, i)
            if i == 0:
                return failure(UNWRAP)
            values = [(i+1) % P, (a + 7*a*pow(i, -1, P)) % P, goal]
        elif name == "u16_math":
            n, steps = values
            if n == 1:
                return success(steps, 1, steps)
            if n % 2:
                rc += 4
                if 3*n >= 65536:
                    return failure(MUL)
                if 3*n == 65535:
                    gas += 1610
                    return failure(ADD)
                n = 3*n+1
                gas += 340
            else:
                rc += 6
                n //= 2
            if steps == 65535:
                gas += 870
                return failure(ADD)
            values = [n, steps+1]
        else:
            n, divisor, total = values
            if not n:
                return success(total, total, 0, 0)
            if n % K:
                gas += 200
            quotient, remainder = divmod(n, divisor)
            rc += 15
            if remainder >= K:
                gas += 2010
                return failure(UNWRAP)
            rc += 1
            if remainder >= 2**32:
                gas += 1440
                return failure(UNWRAP)
            rc += 1
            if total + remainder >= 2**32:
                return failure(SUM)
            values = [quotient, divisor, total+remainder]
    raise ValueError("unexpected example depth")


def propose(name: str, base: Path, scratch: Path):
    code = json.loads((base / "program.casm.json").read_bytes())
    functions = json.loads((base / "program.sierra.json").read_bytes())["funcs"]
    offsets = json.loads((scratch / "cert.json").read_bytes())["functions"]
    require(len(offsets) == len(functions) == len(PROGRAMS[name][-1])+4, "wrong entry count")
    rows, excluded = [], []
    examples = list(cases(name))
    for index, args in examples + [
        (i, [xs[0], [xs[1][0]+1], *xs[2:]]) for i, xs in examples
        if i in (0, 2) and xs[1][0] == LIMIT - PROGRAMS[name][1] - 1
    ]:
        results, word = expected(name, index, args)
        function, entry = functions[index], offsets[index]["entry_pc"]
        m = Arithmetic(code, entry, args)
        steps = 0
        while not (m.fp == m.frame and m.read(m.pc) == RET):
            require(m.ap < 4096 and steps < 5000, "unexpected path length or frame")
            m.step()
            steps += 1
        require(m.ap < 4096 and max(m.mem) < RC+2048, "segment boundary")
        m.write(m.frame-2, m.ap, m.ap)
        wanted = sum(results, [])
        require(wanted == [m.read(i) for i in range(m.ap-len(wanted), m.ap)] and
                word == m.get(ALLOC) and m.allocated == (word is not None),
                f"{name} {index} {args}: arithmetic expectation {results} or panic {word}")
        target = excluded if index < 3 and args[1][0] == LIMIT - PROGRAMS[name][1] else rows
        target.append(dict(index=index, fid=function["id"]["id"], sierra=function["entry_point"],
                         entry=entry, args=args, results=results, steps=steps, cells=sorted(m.mem.items()),
                         pc=m.pc, ap=m.ap, fp=m.fp, pointer=ALLOC if word is not None else 0, word=word))
    require([x["index"] for x in excluded] == [0, 2], "missing first excluded examples")
    controls = dict(calls=rows, excluded=excluded)
    (scratch / "charged-runs.json").write_text(json.dumps(controls, separators=(",", ":")))
    return rows
