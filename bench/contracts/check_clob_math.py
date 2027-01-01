"""Check individual arithmetic identities extracted from a BookManager patch.

Requires z3-solver. This is not a Cairo parser or a contract refinement proof.
The assumptions include the outer guards, the original assertions, primitive
integer operations, and the control flow that selects each field.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from clob_search import FACTORS, Q

MASK = (1 << 62) - 1
PRIME = (1 << 251) + 17 * (1 << 192) + 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def prove(failure, name):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(failure)
    status = solver.check()
    require(status == z3.unsat, f"{name} did not pass ({status})")


def limb(source, word, new):
    """Read only generated arithmetic. Evaluate in 256 bits and check every
    intermediate u128 result for overflow, including partial shift products."""

    def visit(node):
        if isinstance(node, ast.Name) and node.id == "hc_new":
            return new
        if (
            isinstance(node, ast.Attribute)
            and isinstance(node.value, ast.Name)
            and node.value.id in {"packed", "_packed"}
        ):
            require(node.attr in {"high", "low"}, "unknown word member")
            offset = 128 if node.attr == "high" else 0
            return z3.ZeroExt(128, z3.Extract(offset + 127, offset, word))
        if (
            isinstance(node, ast.Constant)
            and type(node.value) is int
            and 0 <= node.value < 2**128
        ):
            return z3.BitVecVal(node.value, 256)
        if not isinstance(node, ast.BinOp):
            raise TypeError(f"unknown expression {source}")
        left, right = visit(node.left), visit(node.right)
        if isinstance(node.op, ast.Div):
            require(
                z3.is_bv_value(right) and right.as_long() > 0,
                "invalid constant divisor",
            )
            return z3.UDiv(left, right)
        if isinstance(node.op, ast.BitAnd):
            return left & right
        if isinstance(node.op, ast.BitOr):
            return left | right
        if isinstance(node.op, ast.Add):
            result = left + right
        elif isinstance(node.op, ast.Mult):
            result = left * right
        else:
            raise TypeError(f"unsupported operator in {source}")
        prove(z3.UGE(result, 2**128), source)
        return result

    return visit(ast.parse(source, mode="eval").body)


def check(patch: bytes):
    added = "\n".join(
        row[1:]
        for row in patch.decode().splitlines()
        if row.startswith("+") and not row.startswith("+++")
    )
    table = re.findall(r"const HC_BITS: \[u128; 128\] = \[(.*?)\];", added, re.DOTALL)
    require(len(table) == 1, "expected one mask table")
    bits = [int(x.strip(), 0) for x in table[0].split(",") if x.strip()]
    require(len(bits) == 128, "wrong table length")
    require(
        all(
            piece in added
            for piece in (
                "if hc_power > 255 {",
                "return fast_power(2_u256, hc_power);",
                "(hc_power.low & 127)",
                "if hc_power.low < 128 {",
            )
        ),
        "unexpected mask selection",
    )
    for power in range(256):
        value = bits[power & 127] << (128 if power >= 128 else 0)
        require(value == 2**power, f"wrong mask at {power}")
    # Check the reduced table against every isolated bit, including bit 255.
    scan = re.findall(r"const HC_INDEX: \[u8; 128\] = \[(.*?)\];", added, re.DOTALL)
    require(len(scan) == 1, "missing bit-index table")
    inverse = [int(x.strip()) for x in scan[0].split(",") if x.strip()]
    sequences = re.findall(r"u128_wide_mul\(hc_bit, (0x[0-9a-f]+)\)", added)
    require(len(inverse) == 128 and len(sequences) == 1, "invalid lookup")
    sequence = int(sequences[0], 0)
    require(
        "hc_offset + *HC_INDEX.span().at((hc_low / 0x2000000000000000000000000000000)"
        in added,
        "unexpected bit-index shift",
    )
    for bit in range(256):
        key = ((sequence << (bit % 128)) % 2**128) >> 121
        require((bit & 128) + inverse[key] == bit, f"bad bit index {bit}")
    word = z3.BitVec("word", 256)
    new = z3.ZeroExt(194, z3.BitVec("new", 62))
    reads = re.findall(
        r"return \(([^;\n]*_packed\.[^;\n]*)\)\.try_into\(\)\.unwrap\(\);", added
    )
    lanes = re.findall(r"let hc_lane: u128 = (.*?);", added)
    writes = re.findall(
        r"let hc_result = u256 \{\s*low: (.*?),\s*high: (.*?),\s*\};", added
    )
    require(len(reads) == len(lanes) == len(writes) == 4, "expected four packed fields")
    require(
        re.findall(r"if s <= (\d+) && e > (\d+) \{", added)
        == [(str(i), str(i)) for i in range(4)],
        "wrong summation interval",
    )
    require(4 * MASK < 2**64, "sum overflow")
    for i, (read, lane, (low, high)) in enumerate(
        zip(reads, lanes, writes, strict=True)
    ):
        offset = i * 62
        expected = z3.LShR(word, offset) & MASK
        prove(limb(read, word, new) != expected, f"read {i}")
        prove(limb(lane, word, new) != expected, f"sum lane {i}")
        written = limb(low, word, new) | (limb(high, word, new) << 128)
        replaced = (word & ~(MASK << offset)) | (new << offset)
        prove(written != replaced, f"write {i}")
    # Under the emitted entry guard the product is at most Q**2.
    # Keeping each truncation in its original position makes this bound inductive.
    factors = re.findall(r"\bR(\d+) == (0x[0-9a-f]+)_u256", added)
    require(
        [int(i) for i, _ in sorted(factors, key=lambda x: int(x[0]))]
        == list(range(1, 19)),
        "missing guard",
    )
    require(
        max(int(c, 0) for _, c in factors) <= Q and Q**2 < PRIME, "field wrap possible"
    )
    require(
        "if price.high == 0 && price.low <= 0x1000000000000000000000000" in added,
        "wrong running price bound",
    )
    require(
        all(int(c, 0) == FACTORS[int(i)] for i, c in factors), "unexpected multiplier"
    )
    updates = re.findall(
        r"if absTick & (0x[0-9a-f]+) != 0 \{\s+(?:core::gas::withdraw_gas\(\).expect\('Out of gas'\);\s+)?let hc_product: felt252 = hc_value.into\(\) \* R(\d+).low.into\(\);",
        added,
    )
    require(
        [(int(mask, 0), int(i)) for mask, i in updates]
        == [(1 << i, i) for i in range(1, 19)],
        "unexpected update order",
    )
    scales = re.findall(
        r"hc_value = hc_high \* (0x[0-9a-f]+) \+ hc_low / (0x[0-9a-f]+);", added
    )
    require(len(scales) == 18, "missing truncation")
    product = z3.Int("product")
    for mul, den in set(scales):
        estimate = (product / (1 << 128)) * int(mul, 0) + (product % (1 << 128)) / int(
            den, 0
        )
        prove(
            z3.And(
                product >= 0,
                product <= Q**2,
                z3.Or(estimate != product / Q, estimate > Q),
            ),
            "Q96 split",
        )
    return {
        "patch_sha256": hashlib.sha256(patch).hexdigest(),
        "z3": z3.get_version_string(),
        "mask_values": 256,
        "isolated_bits": 256,
        "read_fields": len(reads),
        "sum_fields": len(lanes),
        "write_fields": len(writes),
        "q96_steps": len(scales),
        "scope": "arithmetic identities under stated assumptions",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("patch", type=Path)
    print(json.dumps(check(parser.parse_args().patch.read_bytes()), indent=2))
