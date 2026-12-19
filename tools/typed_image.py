"""Propose finite Stone executions for deterministic Sierra entries.

Neither the hints nor these stack projections are trusted. The Lean checker
reconstructs the exact run and the grouped, typed return independently.
"""
import json
import re
from pathlib import Path

from outcome_image import Arithmetic, K, P, RC
from stone_image import require


# Exact group widths for the supplied examples, in source declaration order.
# Lean rederives both sides of every signature from the actual Sierra types.
OUTPUTS = {
    "ap_revocation": [[1], [1]],
    "conversions": [[1, 7], [1, 1]],
    "gas_balance": [[1, 2]],
    "i128_ops": [[1, 1], [1, 1], [1, 7]],
    "int_consts": [[1], [1], [1], [3]],
    "sint_ops": [[1, 1]] * 5 + [[1, 14]],
    "sn_addresses": [[1, 1], [1, 1], [1], [1, 1]],
    "u512_divmod": [[1, 2], [1, 3], [1, 4]],
}


class Deterministic(Arithmetic):
    def hint(self, hint):
        if not hint.startswith("Core(Core(LinearSplit "):
            return super().hint(hint)
        parts = re.findall(r"CellRef \{ register: (AP|FP), offset: (-?\d+) \}"
                           r"|BigIntAsHex \{ value: (\d+) \}", hint)
        require(len(parts) == 5 and [bool(n) for _, _, n in parts] == [False, True, True, False, False],
                "unexpected split operands")
        value, scalar, bound, x, y = [int(n) if n else (self.ap if r == "AP" else self.fp) + int(off)
                                      for r, off, n in parts]
        require(0 < scalar < P and bound < K, "bad split bounds")
        operand = self.read(value)
        first = min(bound, operand // scalar)
        self.write(x, first)
        self.write(y, operand - first * scalar)

    def witness(self, index, function, widths):
        entry = self.pc - 1
        row = self.build(index)
        offset = self.ap - sum(widths)
        groups = []
        for n in widths:
            groups.append([self.read(j) for j in range(offset, offset + n)])
            offset += n
        require(not self.allocated, "unexpected nondeterministic allocation")
        return dict(row, fid=function["id"]["id"], sierra=function["entry_point"], entry=entry,
                    pc=self.pc, ap=self.ap, fp=self.fp, results=groups)


def cases(name):
    def words(x):
        return [x % K, x // K]

    def pair(a, b):
        return [[RC], [a % P], [b % P]]

    if name == "ap_revocation":
        yield 0, [[14], [6]]
        yield 0, [[P-1], [3]]
        yield 1, []
    elif name == "conversions":
        for x in [0, 255, 256, 2**32, 2**64, K-1]:
            yield 0, [[RC], [x]]
        yield 1, [[RC]]
    elif name == "gas_balance":
        for x in [2**40-300, 0, 2**64-1]:
            yield 0, [[x]]
    elif name == "i128_ops":
        edge = K // 2
        for a, b in [(-edge, 1), (edge-1, 1), (-1, -1)]:
            yield 0, pair(a, b)
        for x in [P-edge, P-edge-1, edge-1, edge]:
            yield 1, [[RC], [x]]
        yield 2, [[RC]]
    elif name == "int_consts":
        yield 0, []
        yield 1, []
        yield 2, [[0]]
        yield 2, [[P-1]]
        yield 3, []
    elif name == "sint_ops":
        for i, width in enumerate([8, 16, 32, 64]):
            limit = 2**(width-1)
            yield i, pair(-limit, 1)
            yield i, pair(limit-1, 1)
        for x in [P-128, 2**63]:
            yield 4, [[RC], [x]]
        yield 5, [[RC]]
    elif name == "sn_addresses":
        for i in [0, 1]:
            for x in [2**251-1, 2**251, P-1]:
                yield i, [[RC], [x]]
        yield 2, []
        yield 3, [[RC]]
    elif name == "u512_divmod":
        m = K*K
        yield 0, [[RC], words(0), words(0), words(1)]
        yield 0, [[RC], words(m-1), words(m-2), words(m-3)]
        yield 1, [[RC]]
        yield 2, [[RC], words(m-1), words(m-1)]
    else:
        raise ValueError(f"unreviewed program {name}")


def propose(name: str, base: Path, scratch: Path):
    program = json.loads((base / "program.sierra.json").read_bytes())
    code = json.loads((base / "program.casm.json").read_bytes())
    cert = json.loads((scratch / "cert.json").read_bytes())
    entries = cert["functions"]
    require(len(entries) == len(program["funcs"]) == len(OUTPUTS[name]), "entry count")
    rows = [
        Deterministic(code, entries[i]["entry_pc"], args).witness(i, program["funcs"][i], OUTPUTS[name][i])
        for i, args in cases(name)
    ]
    require({r["index"] for r in rows} == set(range(len(entries))), "entry coverage")
    (scratch / "typed-runs.json").write_text(json.dumps(rows, separators=(",", ":")))
    return rows
