"""Concrete paid call graphs. Lean replays every assignment through RET."""
import json
from pathlib import Path

from charged_image import ALLOC, EMPTY, LIMIT, P, RC, _word
from outcome_image import Arithmetic
from stone_image import RET, require

# Every user entry, including specialized closures, starts with a run
# whose first attempted withdrawal fails. Every helper is called directly.
INPUTS = {
    "loop_sum": {0: (), 1: (), 2: (200,), 5: (17, 200)},
    "closures": {0: (7, 0), 1: (), 2: (0, 7, 7), 3: (12, 0, 0, 7, 7)},
    "loop_break": {0: (4,), 1: (), 2: (4,), 3: (4,), 4: (2, 4), 7: (2, 4), 8: (2, 2, 4)},
    "mutual_recursion": {0: (0,), 1: (1,), 2: (), 5: (), 7: (12, 30)},
    "recursion_fib": {0: (0,), 1: (), 3: ()},
}
HELPERS = {
    "loop_sum": {3: EMPTY, 4: "u64_add Overflow", 6: "u64_mul Overflow", 7: None},
    "closures": {4: "u32_add Overflow", 5: EMPTY, 6: "u32_mul Overflow", 7: None},
    "loop_break": {5: "u32_add Overflow", 6: EMPTY, 9: "Division by 0", 10: "u32_mul Overflow", 11: None},
    "mutual_recursion": {3: "u32_sub Overflow", 4: EMPTY, 6: None, 8: "u32_add Overflow"},
    "recursion_fib": {2: EMPTY, 4: None},
}
# index, starting gas, arguments, range cells, remaining gas, expected result
# or panic. Full rendered payloads include enum discriminants and padding.
PAID = {
    "loop_sum": [
        (2, 1840, (200,), 1, 2540, (0, 200)),
        (5, 2310, (17, 200), 1, 3010, (17, 200)),
        (5, 5010, (17, 199), 4, 3400, (17+199**2, 200)),
        (5, 2310, (2**64-1, 1), 3, 970, "u64_add Overflow"),
        (2, 1840, (2**32,), 2, 0, "u64_mul Overflow"),
    ],
    "closures": [
        (0, 1940, (7, 0), 1, 2840, (0, 0)),
        (2, 1940, (0, 7, 7), 1, 2840, (0, 0)),
        (3, 3380, (12, 0, 0, 7, 7), 1, 4080, (12, 0)),
        (0, 30000, (7, 3), 11, 22000, (0, sum(7*i+1+7 for i in range(3)))),
    ],
    "loop_break": [
        (0, 20000, (4,), 6, 17450, (0, 2*100+4//2)),
        (2, 20000, (4,), 6, 17450, (2, 2*100+4//2)),
        (3, 20000, (4,), 1, 20600, (2, 1)),
        (4, 20000, (2, 4), 9, 16040, (2, 2*100+4//2)),
        (7, 20000, (2, 4), 3, 19660, (2, 1)),
        (8, 20000, (2, 2, 4), 3, 19760, (2, 1)),
    ],
    "mutual_recursion": [
        (0, 1770, (0,), 1, 2670, (0, 1)),
        (1, 0, (0,), 0, 1970, (0, 0)),
        (0, 40000, (7,), 4, 34890, (0, 0)),
        (1, 40000, (8,), 4, 34890, (0, 0)),
        (7, 4710, (30, 12), 1, 5410, (12, 30)),
    ],
    "recursion_fib": [
        (0, 4550, (0,), 1, 5450, (0, 0)),
        (0, 4550, (1,), 1, 5250, (0, 1)),
        (0, 100000, (5,), 15, 74350, (0, 5)),
        (0, 10000, (2,), 3, 7050, (0, 1)),
        (3, 4250, (), 2, 0, EMPTY),
    ],
}
# Direct terminal, first withdrawal, prepaid reserve, net credit, data.
BOUND = {
    "loop_sum": (2, 1840, 1870, 700, (0, 200)),
    "closures": (2, 1940, 1870, 900, (0, 0)),
    "loop_break": (3, 1270, 1870, 600, (2, 1)),
    "mutual_recursion": (0, 1770, 1870, 900, (0, 1)),
    "recursion_fib": (0, 4550, 1980, 900, (0, 0)),
}


def examples(name, native):
    users = INPUTS[name]
    which, charge, reserve, credit, result = BOUND[name]
    threshold = LIMIT - reserve - 1
    for i, gas, values, rc, remaining, data in [
        *((i, 0, xs, 1, 0, EMPTY) for i, xs in users.items()), *PAID[name],
        (which, charge-1, users[which], 1, charge-1, EMPTY),
        (which, threshold, users[which], 1, threshold+credit, result),
    ]:
        # Native closures pass the two captures ahead of the loop indices.
        if native and name == "closures" and i in (2, 3):
            values = (values[-2:] + values[:-2] if i == 2 else
                      values[:1] + values[-2:] + values[1:-2])
        args = [[RC], [gas], *[[v] for v in values]]
        panic = isinstance(data, str)
        enum = [1, ALLOC, ALLOC+1] if panic else [0, *data]
        yield i, args, [[RC+rc], [remaining], enum], _word(data) if panic else None
    for i, message in HELPERS[name].items():
        for word in ((_word(message),) if message else (0, P-1)):
            yield i, [] if message else [[word]], [[ALLOC, ALLOC+1]], word


def propose(name: str, base: Path, scratch: Path, native: bool):
    code = json.loads((base / "program.casm.json").read_bytes())
    functions = json.loads((base / "program.sierra.json").read_bytes())["funcs"]
    offsets = json.loads((scratch / "cert.json").read_bytes())["functions"]
    indices = set(INPUTS[name]) | set(HELPERS[name])
    require(len(offsets) == len(functions) and indices == set(range(len(functions))),
            "wrong entry set")
    rows = []
    for i, args, results, word in examples(name, native):
        f, entry = functions[i], offsets[i]["entry_pc"]
        m = Arithmetic(code, entry, args)
        steps = 0
        while not (m.fp == m.frame and m.read(m.pc) == RET):
            require(m.ap < 4096 and steps < 5000, "unexpected path length or frame")
            m.step()
            steps += 1
        require(m.ap < 4096 and max(m.mem) < RC+2048, "segment boundary")
        m.write(m.frame-2, m.ap, m.ap)
        wanted = sum(results, [])
        actual = [m.read(j) for j in range(m.ap-len(wanted), m.ap)]
        require(wanted == actual and word == m.get(ALLOC) and m.allocated == (word is not None),
                f"{name}/{native}/{i} {args} expected {wanted} got {actual} or wrong panic")
        rows.append(dict(index=i, fid=f["id"]["id"], sierra=f["entry_point"], entry=entry,
                         args=args, results=results, steps=steps, cells=sorted(m.mem.items()),
                         pc=m.pc, ap=m.ap, fp=m.fp, pointer=ALLOC if word is not None else 0, word=word))
    (scratch / "charged-network.json").write_text(json.dumps(rows, separators=(",", ":")))
    return rows
