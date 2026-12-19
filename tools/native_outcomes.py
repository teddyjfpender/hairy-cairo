"""Native execution assignments for strict Sierra outcome families.

The examples check the complete grouped return, native range consumption and
the realized error cell. They give no source-level proof or claim that the
unconstrained Sierra allocation has unique contents.
"""

from hashlib import sha256
import json
from math import isqrt
import os
from pathlib import Path
import subprocess

import outcome_image
from outcome_image import ALLOC, K, P, RC
import semantic_coverage as semantic
from stone_image import require
from typed_image import Deterministic

ROOT = Path(__file__).resolve().parents[1]
M = K * K
POINT = "Struct(i64,i64)"
U256 = "Struct(u128,u128)"
NONZERO = f"NonZero({U256})"
BOOL = "Enum(Struct(),Struct())"
PAYLOAD = "Struct(Struct(),Array(felt252))"
# Open arguments, open and main data types, then actual native RC increments
# in sample order, with the main call last. Postconditions include enum padding.
SIGNATURES = {
    "match_enum": (("Enum(u32,Struct(u32,u32),Struct())",), "u32", "u32", [1,1,1,1,1,1,1,0,4]),
    "storage_roundtrip": (("felt252",), "felt252", "felt252", [3, 3, 3, 3, 3, 3, 3]),
    "u32_math": (("u32", "u32"), "u32", "u32", [1, 9, 9, 9]),
    "u64_math": (("u64", "u64"), "u64", "u64", [1, 4, 4, 4]),
    "u128_math": (("u128", "u128"), "u128", "u128", [2, 11, 16, 15, 16]),
    "integer_sqrt": (("u64", "u128", U256), "u128", "u128", [17, 17, 17, 17]),
    "div_rem": (("u32", "u64", "u128"), "u128", "u128", [15, 15, 15]),
    "panic_path": (("u32", "u32"), "u32", "u32", [0, 3, 3, 0]),
    "wide_mul": (("u64", "u64", "u128", "u128"), U256, U256, [11, 11, 11]),
    "tuple_struct": ((POINT, POINT), f"Struct(i64,{BOOL})", "i64", [8, 8, 7, 2, 2, 8]),
    "small_checks": (("u16", "u16", "u8", "u8"), "u16", "Struct(u16,u16)", [1, 1, 1, 1, 1, 2]),
    "u256_math": ((U256, U256), U256, U256, [64, 32, 29, 64, 64]),
    "u256_muldiv": ((U256, U256, NONZERO, BOOL), f"Enum({U256},Struct())",
                    f"Struct({U256},{U256},{BOOL})", [99, 99, 99, 99, 297]),
    "i8_math": (("i8", "i8"), "i8", "i8", [16, 5, 5, 16, 5, 4, 4, 1, 1, 23]),
    "struct_option": ((POINT,), "Enum(u64,Struct())", "u64", [7, 9, 9, 11, 7, 2, 5, 2, 19]),
    "i128_math": (("i128",), "i128", "i128", [44, 44, 44, 44, 44, 30, 30, 13, 13, 89]),
    "u512_divmod": ((U256, U256, NONZERO), U256, U256, [99, 99, 99, 99, 99]),
}
EXTRA_ERRORS = {
    "panic_path": {"u32_add Overflow"},
    "i8_math": {"Division by 0", "attempt to divide with overflow"},
    "u512_divmod": {"Option::unwrap failed."},
}


def _word(message):
    return int.from_bytes(message.encode(), "big")


def _limbs(value):
    require(0 <= value < M, "invalid u256 result")
    return [value % K, value // K]


def _as_number(cells):
    if len(cells) == 1:
        return cells[0] if cells[0] <= P // 2 else cells[0] - P
    lo, hi = cells
    return lo + K * hi


def _answer(name, args):
    """Independent integer calculations for the selected open arguments."""
    if name == "match_enum":
        (selector, x, y), = args
        require((selector == 5 and x == 0 or selector == 3 or selector == 1 and x == y == 0)
                and 0 <= x < 2**32 and 0 <= y < 2**32, "invalid Shape value")
        area = y*y if selector == 5 else x*y
        return [area] if area < 2**32 else "u32_mul Overflow"
    if name == "storage_roundtrip":
        (x,), = args
        return [x] if x < 2**251 else "Option::unwrap failed."
    if name == "tuple_struct":
        (x, y), (u, v) = ([a if a <= P // 2 else a - P for a in point] for point in args)
        dx, dy = abs(x - u), abs(y - v)
        if max(dx, dy) >= 2**63:
            return "i64_sub Overflow"
        return "i64_add Overflow" if dx + dy >= 2**63 else [dx + dy, int((x, y) == (u, v))]
    if name == "struct_option":
        x, y = [abs(a if a <= P // 2 else a - P) for a in args[0]]
        return "i64_neg Underflow" if max(x, y) >= 2**63 else [0, x + y]
    values = [_as_number(group) for group in args]
    if name == "i128_math":
        x, = values
        if any(not -K // 2 <= z < K // 2 for z in (3*x, 3*x*x, 17*x)):
            return "i128_mul Overflow"
        diff = 3*x*x - 17*x
        if not -K // 2 <= diff < K // 2:
            return "i128_sub Overflow" if diff >= 0 else "i128_sub Underflow"
        return "i128_add Overflow" if diff + 5 >= K // 2 else [(diff + 5) % P]
    a, b, *rest = values
    if name == "u32_math":
        if a < b:
            return "u32_sub Overflow"
        q, r = divmod(a - b, 1000)
        return [q + r * 3]
    if name == "u64_math":
        v = a * b
        return "u64_mul Overflow" if v >= 2**64 else [abs(v - ((v - 1) % 2**64))]
    if name == "u128_math":
        if b + 2**64 >= K:
            return "u128_add Overflow"
        product = (b + 2**64) * 65535
        if product >= K:
            return "u128_mul Overflow"
        result = product % 7 if a + b < K else a + b - K + product // 3
        return "u128_add Overflow" if result >= K else [result]
    if name == "integer_sqrt":
        value = sum(map(isqrt, values))
        return "u128_add Overflow" if value >= K else [value]
    if name == "div_rem":
        return [sum(sum(divmod(x, y)) for x, y in zip(values, (7, 1000003, 2**64 - 5), strict=True))]
    if name == "panic_path":
        return [a // b] if b else "division by zero"
    if name == "wide_mul":
        c, d = rest
        return _limbs(a*b + c*d)
    if name == "small_checks":
        c, d = rest
        value = a + b if c == d else a - b
        score = value - 1 if c == d else value + 1
        if min(value, score) < 0:
            return "u16_sub Overflow"
        return "u16_add Overflow" if max(value, score) >= 2**16 else [score]
    if name == "u256_math":
        if b*b >= M:
            return "u256_mul Overflow"
        return "u256_add Overflow" if a + b*b >= M else _limbs(sum(divmod(a + b*b, 65536)))
    if name == "u256_muldiv":
        divisor, up = rest
        q, r = divmod(a*b, divisor)
        if q >= M:
            return [1, 0, 0]
        result = q + int(up and r != 0)
        return "u256_add Overflow" if result >= M else [0, *_limbs(result)]
    if name == "i8_math":
        v = a - b
        if not -128 <= v <= 127:
            return "i8_sub Underflow" if v < 0 else "i8_sub Overflow"
        if v == -128:
            return "i8_neg Underflow"
        return "i8_mul Overflow" if v >= 64 else [-v // 2 if v < 0 else 2*v]
    if name == "u512_divmod":
        return _limbs((a*b) % rest[0])
    raise ValueError(f"unreviewed arithmetic {name}")


def _table(decls):
    entries = {d["id"]["id"]: d["long_id"] for d in decls}
    require(len(entries) == len(decls), "duplicate declaration")
    return entries


def _shape(types, ref, fuel=16):
    require(fuel > 0, "cyclic or unsupported type")
    decl = types[ref["id"]]
    generic, args = decl["generic_id"], decl["generic_args"]
    if generic in ("Struct", "Enum"):
        require(set(args[0]) == {"UserType"}, "missing nominal declaration")
        args = args[1:]
    elif generic not in ("NonZero", "Array"):
        require(not args, "unexpected scalar arguments")
        return generic
    return generic + "(" + ",".join(_shape(types, a["Type"], fuel - 1) for a in args) + ")"


def _role(name, types, function):
    sig = function["signature"]
    require([p["ty"]["id"] for p in function["params"]] == [p["id"] for p in sig["param_types"]],
            "function parameter mismatch")
    params, outputs = [tuple(_shape(types, t) for t in sig[k]) for k in ("param_types", "ret_types")]
    inputs, data, main, _ = SIGNATURES[name]
    if params == () and outputs == (PAYLOAD,):
        return "constant"
    if params == ("felt252",) and outputs == (PAYLOAD,):
        return "terminal"
    rc = "RangeCheck"
    if params == (rc,) and outputs == (rc, f"Enum(Struct({main}),{PAYLOAD})"):
        return "main"
    if name == "u256_math" and params == (rc, U256, U256) and outputs == (rc, f"Struct({U256},{BOOL})"):
        return "product"
    result = data if name == "u512_divmod" else f"Enum(Struct({data}),{PAYLOAD})"
    require(params == (rc, *inputs) and outputs == (rc, result), f"{name}: wrong ABI {params}, {outputs}")
    return "open"


def _literal(p, types, libfuncs, f):
    # Use the actual constant specialization. Debug names are irrelevant.
    row = p["statements"][f["entry_point"]]["Invocation"]
    decl = libfuncs[row["libfunc_id"]["id"]]
    ref, = decl["generic_args"]
    ty = types[ref["Type"]["id"]]
    base, raw = ty["generic_args"]
    sign, limbs = raw["Value"]
    require(decl["generic_id"] == "const_as_immediate" and not row["args"] and ty["generic_id"] == "Const"
            and _shape(types, base["Type"]) == "felt252" and sign == 1 and 0 < len(limbs) <= 8
            and limbs[-1] != 0 and all(type(x) is int and 0 <= x < 2**32 for x in limbs), "bad panic literal")
    return sum(x << (32*i) for i, x in enumerate(limbs))


def _render(answer, used, ordinary=False, minimum=2):
    error = isinstance(answer, str)
    require(not ordinary or not error, "unexpected failure of ordinary helper")
    data = [ALLOC, ALLOC + 1] if error else answer
    result = data if ordinary else [int(error), *([0] * max(0, minimum - len(data))), *data]
    return [[RC + used], result], _word(answer) if error else None


def _open(name, count):
    if name == "u512_divmod":
        for a, b, d in [(0, 0, 1), (M-1, M-2, M-3), (1+2*K, 3+4*K, K),
                        (0x123456789abcdef0123456789abcdef0123, 0xfedcba9876543210fedcba98765432,
                         0xfffffffffffffffffffffffffffffffeffffffffffffffff)]:
            yield [[RC], _limbs(a), _limbs(b), _limbs(d)]
    else:
        for original, args in outcome_image.cases(name, count):
            if original == 0:
                yield args


def _samples(name, role, count, obs, word):
    counts = SIGNATURES[name][3]
    if role == "open":
        for args, used in zip(_open(name, count), counts[:-1], strict=True):
            answer = _answer(name, args[1:])
            yield args, *_render(answer, used, name == "u512_divmod", 3 if name == "u256_muldiv" else 2)
    elif role == "main":
        values = [int(v) for v in obs["values"]]
        require(obs["status"] == ("panic" if name == "panic_path" else "success"), "pinned main status")
        answer = "division by zero" if name == "panic_path" else values
        yield [[RC]], *_render(answer, counts[-1])
    elif role == "product":
        for a, b, used in [(0, 0, 30), (M - 1, M - 1, 29), (1, K, 30)]:
            data = [*_limbs(a*b % M), int(a*b >= M)]
            yield [[RC], _limbs(a), _limbs(b)], *_render(data, used, True)
    elif role == "constant":
        yield [], [[ALLOC, ALLOC+1]], word
    elif role == "terminal":
        for x in (0, 1, P-1):
            yield [[x]], [[ALLOC, ALLOC+1]], x
    else:
        raise ValueError("unknown entry")


def propose(name, base, work):
    p = json.loads((work / "program.sierra.json").read_bytes())
    code = json.loads((work / "program.casm.json").read_bytes())
    cert = json.loads((work / "cert.json").read_bytes())
    obs = json.loads((base / "run.json").read_bytes())
    types = _table(p["type_declarations"])
    libfuncs = _table(p["libfunc_declarations"])
    roles, literals, rows = [], [], []
    for i, (f, claim) in enumerate(zip(p["funcs"], cert["functions"], strict=True)):
        role = _role(name, types, f)
        roles.append(role)
        literal = None
        if role == "constant":
            literal = _literal(p, types, libfuncs, f)
            literals.append(literal)
        for args, result, word in _samples(name, role, len(p["funcs"]), obs, literal):
            cpu = Deterministic(code, claim["entry_pc"], args)
            row = cpu.build(i)
            words = sum(result, [])
            require(cpu.allocated == (word is not None) and cpu.mem.get(ALLOC) == word and
                    [cpu.read(j) for j in range(cpu.ap-len(words), cpu.ap)] == words,
                    f"{name}/{i}: native run disagrees with expected integer result or panic payload")
            params, rets = [[r["id"] for r in f["signature"][k]] for k in ("param_types", "ret_types")]
            rows.append(dict(row, role=role, fid=f["id"]["id"], sierra=f["entry_point"],
                             entry=claim["entry_pc"], params=params, rets=rets, results=result, word=word))
    expected = set(filter(None, outcome_image.ERRORS.get(name, []))) | EXTRA_ERRORS.get(name, set())
    require(sorted(literals) == sorted(_word(s) for s in expected) and roles[-1] == "terminal"
            and sorted(r for r in roles if r != "constant") ==
            (["main", "open", "product", "terminal"] if name == "u256_math" else ["main", "open", "terminal"]),
            f"{name}: changed native helper scope")
    (work / "native-outcomes.json").write_text(json.dumps(rows, separators=(",", ":")))
    return rows


# Independently reviewed native counts: entries, statements, samples, steps
# including RET, and one-cell allocations. This includes no reference runs.
FLOOR = {
    "match_enum": (5, 119, 14, 204, 7),
    "storage_roundtrip": (4, 29, 11, 138, 6),
    "u32_math": (6, 69, 10, 163, 7),
    "u64_math": (5, 75, 9, 132, 6),
    "u128_math": (5, 97, 10, 296, 7),
    "integer_sqrt": (4, 46, 8, 282, 5),
    "div_rem": (4, 81, 7, 174, 4),
    "panic_path": (6, 95, 10, 103, 8),
    "wide_mul": (4, 80, 7, 179, 4),
    "tuple_struct": (7, 226, 13, 291, 10),
    "small_checks": (5, 106, 11, 183, 9),
    "u256_math": (6, 263, 13, 1360, 7),
    "u256_muldiv": (5, 301, 10, 2318, 6),
    "i8_math": (11, 308, 21, 574, 15),
    "struct_option": (5, 185, 14, 437, 8),
    "i128_math": (8, 511, 18, 2145, 12),
    "u512_divmod": (4, 133, 9, 1582, 4),
}
# The three-way enum dispatch differs across releases. Bind every assignment per release.
TRIALS_SHA = "fad511620efd0c772bfcfc49531299d58638a2756eb405161e37f2f11d17982b"
TRIALS_SHA_V2 = "e01bc1274bcb957b77f028d154d67dcb6e228c480fc86e10b9a78dd8ee36d88e"


def _expected(version, name, base, work, row):
    entries, statements, runs, steps, allocations = FLOOR[name]
    if name == "match_enum" and version == "2.22.0":
        steps = 226
    backend = row["operations"]["native"]["backend"]
    lir = row["native_lir"]
    semantic.check_lir(version, lir, backend, entries, statements)
    contract = semantic.contract(version, "exact-family", backend, entries, statements, lir)
    require(row["status"] == ("typed" if name == "u512_divmod" else "conditional")
            and semantic.encoded(row["semantics"]["native"]) == semantic.encoded(contract),
            f"{name}: changed native outcome policy")
    files = dict(sierra=work / "program.sierra.json", casm=work / "program.casm.json",
                 certificate=work / "cert.json", meta=work / "meta.json", costs=work / "costs.json")
    hashes = {key: sha256(path.read_bytes()).hexdigest() for key, path in files.items()}
    require(backend["format"] == "hc-check/sierra-casm/v1" and backend["kernel"] is True
            and backend["mode"] == "metered" and backend["scope"] == "complete"
            and all(backend[key + "_sha256"] == digest for key, digest in hashes.items())
            and hashes["sierra"] == sha256(row["native_sierra"].encode()).hexdigest(),
            f"{name}: detached native backend")
    extra = dict(observation=base / "run.json", trials=work / "native-outcomes.json",
                 lir=work / "lir.json", lir_certificate=work / "lir-cert.json",
                 lir_receipt=work / "lir-receipt.json")
    hashes.update({key: sha256(path.read_bytes()).hexdigest() for key, path in extra.items()})
    require(lir["lir_sha256"] == hashes["lir"] and lir["certificate_sha256"] == hashes["lir_certificate"]
            and semantic.encoded(lir) == semantic.encoded(json.loads(extra["lir_receipt"].read_bytes())),
            f"{name}: detached native placement")
    payload = dict(entry=statements-6, execution="HairyCairoChecker.Source.CompiledPayload.execute",
                   returns="HairyCairoChecker.Source.CompiledPayload.all_returns",
                   word="HairyCairoChecker.Source.CompiledPayload.word_exact",
                   ownership="requires-prior-ownership")
    report = dict(case=name, profile=version, entries=entries, statements=statements, runs=runs,
                  steps=steps, allocations=allocations, sha256=hashes, terminal_payload=payload,
                  theorem="HairyCairoChecker.V1.AutomaticOutcome.Realized.total")
    if name == "match_enum":
        report["first_entry_theorem"] = "HairyCairoChecker.V1.Area.Source.evaluation_iff"
    return report


def _attach(version, base, scratch, rows, reports):
    by_case = {row["case"]: row for row in rows}
    require(len(rows) == len(by_case) and FLOOR.keys() <= by_case.keys()
            and all("native_outcome_execution" not in row for row in rows),
            "stale, missing or duplicate native outcome rows")
    require(len(reports) == len(FLOOR), "missing or surplus native outcome reports")
    for name, report in zip(FLOOR, reports, strict=True):
        expected = _expected(version, name, base / name, scratch / name / "native", by_case[name])
        require(semantic.encoded(report) == semantic.encoded(expected),
                f"{version}/{name}: changed native execution evidence")
    trials = [(r["case"], r["sha256"]["trials"]) for r in reports]
    pin = sha256(semantic.encoded(trials)).hexdigest()
    require(pin == {"2.19.6": TRIALS_SHA, "2.22.0": TRIALS_SHA_V2}[version],
            f"{version}: unreviewed native outcome trials {pin}")
    for report in reports:
        by_case[report["case"]]["native_outcome_execution"] = report
    counts = {k: sum(r[k] for r in reports) for k in ("entries", "statements", "runs", "steps", "allocations")}
    return dict(programs=len(reports), terminal_helpers=len(reports), **counts)


def verify(version, base, scratch, rows):
    """Check the native samples in a paired metered coverage run."""
    require(version in ("2.19.6", "2.22.0") and FLOOR.keys() == SIGNATURES.keys(),
            "unreviewed native outcome profile")
    base, scratch = Path(base).resolve(), Path(scratch).resolve()
    for name in FLOOR:
        propose(name, base / name, scratch / name / "native")
    check = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                            "--run", "../tools/check_native_outcomes.lean", version, base, scratch, *FLOOR],
                           cwd=ROOT / "checker", text=True, capture_output=True, timeout=300)
    require(check.returncode == 0, f"{version}: native outcomes failed: {check.stdout[-400:]} {check.stderr[:400]}")
    return _attach(version, base, scratch, rows, [json.loads(line) for line in check.stdout.splitlines()])
