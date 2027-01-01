"""Recover small arithmetic domains from hc's parser output. Never grant source equivalence."""

import ast
import os
import re
import subprocess

from history import digest, require
from measure import run

IDENT = r"[A-Za-z_]\w*"
PRIME = 2**251 + 17 * 2**192 + 1


def literals(catalog):
    result = {}
    for _, s in catalog["constants"]:
        m = re.search(r"\bconst (\w+):(u\d+)=(0x[\da-fA-F_]+|[\d_]+);$", s)
        if m:
            k, t, v = m.groups()
            result[k] = (t, int(v, 0)) if k not in result else None
    return result


def composition(f, parts, rule, domain, notes):
    row = {k: f[k] for k in ("file", "line", "function")}
    edits = [{"file": f["file"], "span": span, "text": text} for span, text in parts]
    return dict(
        row,
        rule=rule,
        domain=domain,
        parts=edits,
        key=digest([rule, edits]),
        review=notes,
    )


def helper(expr, catalog, file, word):
    """Inline only an unambiguous same-file, single-expression primitive projection."""
    m = re.fullmatch(rf"({IDENT})\({word}\)", expr)
    if not m:
        return expr
    found = [g for g in catalog["functions"] if g["function"] == m[1]]
    if len(found) != 1:
        return ""
    g = found[0]
    if (
        g["file"] != file
        or len(g["params"]) != 1
        or len(g["statements"]) != 1
        or g["returns"] != "u64"
    ):
        return ""
    name, ty, ref = g["params"][0]
    if ty != "u256" or ref:
        return ""
    return re.sub(rf"\b{name}\b", word, g["statements"][0]["tokens"])


def layout(f, catalog, constants):
    if [p[1:] for p in f["params"]] != [
        ["felt252", False],
        ["u8", False],
        ["u8", False],
    ] or f["returns"] != "u64":
        return
    raw, lo, hi = [p[0] for p in f["params"]]
    stmts = f["statements"]
    if len(stmts) not in (5, 6):
        return
    guard, cast, *body = [s["tokens"] for s in stmts]
    bound = re.fullmatch(rf"assert\({hi}<=(\d+),'[^']*'\);", guard)
    w = re.fullmatch(rf"let mut ({IDENT}):u256={raw}\.into\(\);", cast)
    if not bound or not w:
        return
    count = int(bound[1])
    word = w[1]
    tail = body[-1]
    loop = body[-2]
    if not re.fullmatch(IDENT, tail) or f"let mut {tail}:u64=0;" not in body[:-2]:
        return
    if len(stmts) == 6:
        idx = re.fullmatch(
            r"let mut (\w+):u8=0;",
            next(s for s in body[:-2] if s != f"let mut {tail}:u64=0;")
            if len(set(body[:-2])) == 2
            else "",
        )
        if not idx:
            return
        i = idx[1]
        starts = (f"while {i}<{hi}{{", f"while {i}!={hi}{{", f"while {hi}>{i}{{")
        if not loop.startswith(starts) or not loop.endswith(f"{i}+=1;}}"):
            return
        inner = loop.split("{", 1)[1].removesuffix(f"{i}+=1;}}")
    else:
        it = re.fullmatch(rf"for (\w+) in 0\.\.{hi}\{{(.+)\}}", loop)
        if not it:
            return
        i, inner = it.groups()
    if len({word, lo, hi, tail, i}) != 5:
        return
    cond = re.fullmatch(
        rf"if (?:{i}>={lo}|{lo}<={i})\{{(?:{tail}\+=|{tail}={tail}\+)([^;]+);\}}(.+)",
        inner,
    )
    if not cond:
        return
    op = helper(cond[1], catalog, f["file"], word)
    op = re.sub(
        r"(?:core::traits::)?BitAnd::bitand\((\w+),(\w+)\.into\(\)\)",
        r"(\1&\2.into())",
        op,
    )
    op = re.sub(r"^\((\(\w+&\w+\.into\(\)\))\)\.", r"\1.", op)
    op = re.sub(
        r"(?:core::traits::)?Rem::rem\((\w+),(\w+)\.into\(\)\)", r"(\1%\2.into())", op
    )
    op = re.sub(r"^\((\(\w+%\w+\.into\(\)\))\)\.", r"\1.", op)
    advance = re.sub(
        r"(?:core::traits::)?Div::div\((\w+),(\w+)\.into\(\)\)",
        r"\1/\2.into()",
        cond[2],
    )
    lane = re.fullmatch(
        rf"\({word}([&%])(\w+)\.into\(\)\)\.try_into\(\)\.unwrap\(\)", op
    )
    div = re.fullmatch(rf"{word}(?:/=|={word}/)(\w+)\.into\(\);", advance)
    if not lane or not div:
        return

    def value(s):
        if s[0].isdigit():
            return int(s, 0)
        t, n = constants.get(s) or (None, 0)
        return n if t in ("u64", "u128") else 0

    radix = value(div[1])
    width = radix.bit_length() - 1
    if not (
        1 <= width <= 63
        and radix == 1 << width
        and value(lane[2]) == radix - (lane[1] == "&")
    ):
        return
    if not (2 <= count <= 8 and count * width <= 256 and count * (radix - 1) < 2**64):
        return
    return {
        "op": "packed",
        "width": width,
        "count": count,
        "word": word,
        "lo": lo,
        "hi": hi,
        "divisor": div[1],
        "mask": lane[2],
        "mode": lane[1],
        "types": f["params"],
    }


def lane_expr(word, width, index):
    off = width * index
    shift = off % 128
    limb = word + (".low" if off < 128 else ".high")
    x = f"({limb} / {1 << shift:#x})" if shift else limb
    rest = 128 - shift
    if width <= rest:
        return f"{x} & {(1 << width) - 1:#x}"
    return f"{x} + ({word}.high & {(1 << (width - rest)) - 1:#x}) * {1 << rest:#x}"


def packed(f, domain):
    width, n = domain["width"], domain["count"]
    mask = (1 << width) - (domain["mode"] == "&")
    for kind in ("felt252", "u128"):
        guards = [
            f"{k} == {v:#x}"
            for k, v in [(domain["divisor"], 1 << width), (domain["mask"], mask)]
            if not k[0].isdigit()
        ]
        parts = [
            "if " + (" && ".join(guards) or "true") + " {",
            f"let mut hc_total: {kind} = 0;",
        ]
        for i in range(n):
            parts.extend(
                [
                    f"if {domain['lo']} <= {i} && {domain['hi']} > {i} {{",
                    f"let hc_lane: u128 = {lane_expr(domain['word'], width, i)};",
                    "hc_total += hc_lane"
                    + (".into()" if kind == "felt252" else "")
                    + ";",
                    "}",
                ]
            )
        parts.extend(["return hc_total.try_into().unwrap();", "}"])
        at = f["statements"][2]["span"][0]
        yield composition(
            f,
            [([at, at], "\n".join(parts) + "\n")],
            "packed-" + kind,
            domain,
            "Unsigned primitive projection and bounded sum. Confirm binding of methods and constants.",
        )


def quotient(f, constants):
    """Recognize a single unsigned division with a zero low divisor limb."""
    if (
        len(f["params"]) != 1
        or f["params"][0][1:] != ["u256", False]
        or f["returns"] != "u256"
        or len(f["statements"]) != 1
    ):
        return
    stmt = f["statements"][0]
    word = f["params"][0][0]
    text = stmt["tokens"]
    if text.startswith("return ") and text.endswith(";"):
        text = text[7:-1]
    text = re.sub(r"^(?:core::traits::)?Div::div\((\w+),(\w+)\)$", r"\1/\2", text)
    m = re.fullmatch(rf"{word}/({IDENT})", text)
    if not m or m[1] == word:
        return
    ty, q = constants.get(m[1]) or (None, 0)
    if ty != "u256" or not 2**128 <= q < 2**256 or q % 2**128:
        return
    domain = {
        "op": "quotient",
        "word": word,
        "types": f["params"],
        "scale": m[1],
        "q": q,
    }
    expr = (
        f"{word}.high.into()" if q == 2**128 else f"({word}.high / {q >> 128}).into()"
    )
    yield composition(
        f,
        [(stmt["span"], expr)],
        "split-quotient",
        domain,
        "Constant unsigned division by a multiple of 2^128. Compare the complete resolved graph to both canonical kernels.",
    )


def quotient_query(edit):
    d = edit["domain"]
    v, q = d["word"], d["q"]
    require(2**128 <= q < 2**256 and q % 2**128 == 0, "invalid divisor")
    expected = (
        f"{v}.high.into()" if q == 2**128 else f"({v}.high / {q // 2**128}).into()"
    )
    require(
        len(edit["parts"]) == 1 and edit["parts"][0]["text"] == expected,
        "unexpected quotient expression",
    )
    return f"""(set-logic QF_LIA)
(declare-const lo Int)
(declare-const hi Int)
(assert (and (<= 0 lo) (< lo {2**128}) (<= 0 hi) (< hi {2**128})))
(assert (distinct (div hi {q >> 128}) (div (+ lo (* {2**128} hi)) {q})))
(check-sat)
"""


def fixed(f, constants):
    # Pure two-operand Q multiplication, including the commuted form.
    if (
        [p[1:] for p in f["params"]] != [["u256", False], ["u256", False]]
        or f["returns"] != "u256"
        or len(f["statements"]) not in (1, 2)
    ):
        return
    first, *tail = f["statements"]
    text = re.sub(
        r"(?:core::traits::)?Mul::mul\((\w+),(\w+)\)", r"(\1*\2)", first["tokens"]
    )
    if not tail:
        if text.startswith("return ") and text.endswith(";"):
            text = text[7:-1]
        text = re.sub(r"^(\w+\*\w+)/(\w+)$", r"(\1)/\2", text)
    if tail:
        temp = re.fullmatch(r"let (\w+)(?::u256)?=([\w*()]+);", text)
        if not temp or temp[1] in {p[0] for p in f["params"]}:
            return
        division = re.fullmatch(rf"{temp[1]}/(\w+)", tail[0]["tokens"])
        if not division or division[1] == temp[1]:
            return
        prod = temp[2]
        if re.fullmatch(r"\w+\*\w+", prod):
            prod = f"({prod})"
        text = prod + "/" + division[1]
    text = re.sub(
        r"(?:core::traits::)?Div::div\((\(\w+\*\w+\)),(\w+)\)", r"\1/\2", text
    )
    stmt = {"tokens": text, "span": [first["span"][0], f["statements"][-1]["span"][1]]}
    m = re.fullmatch(r"\((\w+)\*(\w+)\)/(\w+)", text)
    if not m or {m[1], m[2]} != {p[0] for p in f["params"]}:
        return
    a, b, scale = m.groups()
    ty, q = constants.get(scale) or (None, 0)
    if ty != "u256" or not 1 < q <= 2**120 or q & (q - 1):
        return
    domain = {
        "op": "fixed",
        "q": q,
        "types": f["params"],
        "a": a,
        "b": b,
        "scale": scale,
    }
    for method in ("limbs", "division", "cold"):
        expr = "product / " + scale
        if method != "division":
            expr = f"let reduced: u128 = product.high * {(2**128) // q:#x} + product.low / {q:#x};\n reduced.into()"
        fallback = stmt["tokens"]
        if method == "cold":
            fallback = "core::gas::withdraw_gas().expect('Out of gas'); " + fallback
        code = f"""if {scale} == {q:#x}_u256 && {a} <= {scale} && {b} <= {scale} {{
    let v: felt252 = {a}.low.into() * {b}.low.into();
    let product: u256 = v.into();
    {expr}
}} else {{
    {fallback}
}}"""
        yield composition(
            f,
            [(stmt["span"], code)],
            "fixed-" + method,
            domain,
            "Preserve floor division and the original overflow path above Q.",
        )


def adjacent(f, source):
    if not f["state"] or not f["params"] or f["params"][0][1] != "@ContractState":
        return
    # Only direct scalar storage members and adjacent immutable declarations.
    # Never make a claim about omitted calls in arbitrary control flow.
    if len(f["statements"]) != 3 or f["returns"] not in (
        "felt252",
        "u64",
        "u128",
        "u32",
    ):
        return
    pattern = rf"let ({IDENT})=self\.({IDENT})\.read\(\);"
    for a, b in zip(f["statements"], f["statements"][1:]):
        x, y = (re.fullmatch(pattern, t["tokens"]) for t in (a, b))
        if not x or not y or x[2] != y[2] or x[1] == y[1] or x[1] in ("_", "self"):
            continue
        ty = re.findall(
            rf"\b{x[2]}\s*:\s*(felt252|u8|u16|u32|u64|u128|bool)\s*[,}}]", source
        )
        if f["statements"][-1]["tokens"] != f"{x[1]}+{y[1]}" or x[1] == y[1]:
            continue
        if len(ty) != 1 or ty[0] != f["returns"]:
            continue
        yield composition(
            f,
            [(b["span"], f"let {y[1]} = {x[1]};")],
            "adjacent-read",
            {"op": "storage", "field": x[2], "primitive": ty[0], "frame": "same"},
            "Experimental only. Assumes standard, deterministic, successful storage reads and unobserved gas. No changes to writes.",
        )


def recognize(catalog, root, reads, project=None):
    constants = literals(catalog)
    extra = []
    sources = {
        f: (root / f).read_text() for f in {fn["file"] for fn in catalog["functions"]}
    }
    for f in catalog["functions"]:
        source = sources[f["file"]]
        if re.search(
            r"\b(?:impl\s+\w+\s+of\s+(?:[\w:]*::)?(?:Into|TryInto|Div|Add|Mul|Rem|BitAnd|Store)\b|(?:type|struct)\s+(?:u\d+|felt252)\b)",
            source,
        ):
            continue
        first = len(extra)
        domain = layout(f, catalog, constants)
        if domain and not any(p[0].startswith("hc_") for p in f["params"]):
            extra.extend(packed(f, domain))
        extra.extend(fixed(f, constants))
        extra.extend(quotient(f, constants))
        if project and first != len(extra):
            try:
                info = resolved(project, catalog, f, extra[first]["domain"], constants)
            except (ValueError, KeyError, subprocess.TimeoutExpired):
                del extra[first:]
            else:
                for c in extra[first:]:
                    c["domain"]["resolved"] = info
        if reads:
            extra.extend(adjacent(f, source))
    if reads:
        from reuse import bitmaps, projections

        extra.extend(forwarded_reads(catalog, root))
        extra.extend(projections(catalog, root))
        extra.extend(bitmaps(catalog, root))
    changes = extra + catalog["changes"]
    for c in changes:
        if c["rule"] in ("fixed-point", "fixed-point-sparse") and (
            d := chain(c, catalog, constants)
        ):
            c["domain"] = d
        domain = c.get("domain", {})
        c["shape"] = (
            f"packed:{domain['width']}:{domain['count']}"
            if domain.get("op") == "packed"
            else (
                "Q" + str(domain["q"].bit_length() - 1)
                if domain.get("op") in ("chain", "fixed")
                else domain.get("primitive", "general")
            )
        )
    return changes


def bv(n):
    require(0 <= n < 2**128, "bad u128 constant")
    return f"(_ bv{n} 256)"


def translate(node, word, safety):
    # Parse the actual generated projection, independently of lane_expr.
    if isinstance(node, ast.Constant) and type(node.value) == int:
        return bv(node.value)
    if (
        isinstance(node, ast.Attribute)
        and isinstance(node.value, ast.Name)
        and node.value.id == word
    ):
        require(node.attr in ("low", "high"), "unexpected limb")
        return (
            "((_ zero_extend 128) ((_ extract "
            + ("127 0" if node.attr == "low" else "255 128")
            + ") x))"
        )
    require(isinstance(node, ast.BinOp), "unsupported expression")
    a = translate(node.left, word, safety)
    b = translate(node.right, word, safety)
    op = {ast.BitAnd: "bvand", ast.Add: "bvadd", ast.Div: "bvudiv", ast.Mult: "bvmul"}[
        type(node.op)
    ]
    if op == "bvudiv":
        safety.append(f"(= {b} {bv(0)})")
    expr = f"({op} {a} {b})"
    safety.append(f"(bvugt {expr} {bv(2**128 - 1)})")
    return expr


def obligation(c):
    d = c.get("domain", {})
    if d.get("op") == "quotient":
        return quotient_query(c)
    if d.get("op") not in ("packed", "fixed", "chain"):
        return None
    code = c["parts"][0]["text"]
    if d["op"] == "packed":
        width, n = d["width"], d["count"]
        require(
            0 < width < 64
            and 2 <= n <= 8
            and width * n <= 256
            and n * (2**width - 1) < 2**64,
            "sum overflow",
        )
        expected_guards = [
            f"{k} == {v:#x}"
            for k, v in (
                (d["divisor"], 2**width),
                (d["mask"], 2**width - int(d["mode"] == "&")),
            )
            if not k[0].isdigit()
        ]
        kind = c["rule"].removeprefix("packed-")
        require(kind in ("felt252", "u128"), "unsupported accumulator")
        require(
            code.startswith(
                "if "
                + (" && ".join(expected_guards) or "true")
                + " {\n"
                + f"let mut hc_total: {kind} = 0;\n"
            ),
            "missing binding guards",
        )
        suffix = ".into()" if kind == "felt252" else ""
        require(
            code.count(f"hc_total += hc_lane{suffix};") == n
            and code.endswith("return hc_total.try_into().unwrap();\n}\n"),
            "changed reduction",
        )
        matches = re.findall(
            r"if (\w+) <= (\d+) && (\w+) > (\d+) \{\s*let hc_lane: u128 = ([^;]+);",
            code,
        )
        require(len(matches) == n, "missing fields")
        conditions = []
        for i, (lo, a, hi, b, expr) in enumerate(matches):
            require(
                (lo, a, hi, b) == (d["lo"], str(i), d["hi"], str(i)),
                "changed summation guard",
            )
            val = translate(ast.parse(expr, mode="eval").body, d["word"], conditions)
            expected = f"((_ zero_extend {256 - width}) ((_ extract {(i + 1) * width - 1} {i * width}) x))"
            conditions.append(f"(distinct {val} {expected})")
        return (
            "(set-logic QF_BV)\n(declare-const x (_ BitVec 256))\n(assert (or "
            + " ".join(conditions)
            + "))\n(check-sat)\n"
        )
    q = d["q"]
    require(q * q < PRIME and q < 2**128 and 2**128 % q == 0, "invalid scale")
    if d["op"] == "fixed":
        scale, a, b = d["scale"], d["a"], d["b"]
        require(
            code.startswith(
                f"if {scale} == {q:#x}_u256 && {a} <= {scale} && {b} <= {scale} {{\n    let v: felt252 = {a}.low.into() * {b}.low.into();"
            ),
            "missing bounds",
        )
        require(code.endswith(f"({a}*{b})/{scale}\n}}"), "changed fallback")
    if d["op"] == "chain":
        check_chain(d, code)
        rhs = f"(+ (* (div z {2**128}) {2**128 // q}) (div (mod z {2**128}) {q}))"
    elif c["rule"] != "fixed-division":
        m = re.search(
            r"product.high \* (0x[\da-f]+) \+ product.low / (0x[\da-f]+);", code
        )
        require(m and int(m[2], 0) == q, "changed rounding")
        scale = int(m[1], 0)
        rhs = f"(+ (* (div z {2**128}) {scale}) (div (mod z {2**128}) {q}))"
    else:
        require("product / " + d["scale"] in code, "changed scale")
        rhs = f"(div z {q})"
    return f"""(set-logic QF_NIA)
(declare-const a Int)
(declare-const b Int)
(declare-const z Int)
(assert (and (<= 0 a {q}) (<= 0 b {q}) (<= 0 z {q * q})))
(assert (or (> (* a b) {q * q}) (>= (* a b) {PRIME})
    (distinct (div z {q}) {rhs}) (> {rhs} {q})))
(check-sat)
"""


def solve(query, timeout=5):
    if not query:
        return "unresolved"
    try:
        result = subprocess.run(
            [os.getenv("HC_Z3", "z3"), "-in"],
            input=query.encode(),
            capture_output=True,
            timeout=timeout,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return "unavailable"
    if result.returncode:
        return "unavailable"
    verdict = result.stdout.strip()
    if verdict == b"sat":
        return "refuted"
    return "solver-unsat" if verdict == b"unsat" else "unresolved"


def certificate(c, project, raw):
    query = obligation(c)
    status = solve(query)
    domain = c.get("domain") or {}
    op = domain.get("op")
    evidence = {
        "source_lowering": "unresolved",
        "gas_thresholds": "unresolved",
        "primitive_dispatch": "full Scarb unit matched primitive lowering"
        if domain.get("resolved")
        else "unresolved",
    }
    if op == "packed":
        evidence.update(
            bit_extraction=status,
            limb_overflow=status,
            positive_divisors=status,
            accumulator_max=domain["count"] * ((1 << domain["width"]) - 1),
            range_panic="original guard retained",
            evaluation="immutable primitive projection",
        )
    if op == "quotient":
        evidence.update(
            limb_overflow=status, floor_division=status, positive_divisor=domain["q"]
        )
    if op in ("fixed", "chain"):
        evidence.update(
            product_overflow=status,
            floor_each_step=status,
            positive_divisor=domain["q"],
            fallback="original arithmetic retained",
            evaluation="guarded primitive operands",
            steps=len(domain.get("steps", [1])),
        )
    return {
        "obligations": evidence,
        "source": project.inputs["source"],
        "compiler": project.inputs["compiler"],
        "class_sha256": digest(raw),
        "edit_sha256": digest(c["parts"]),
        "rule": c["rule"],
        "domain": c.get("domain"),
        "file": c["file"],
        "line": c["line"],
        "spans": [p["span"] for p in c["parts"]],
        "assumptions": c["review"],
        "query": query,
        "arithmetic": status,
        "source_equivalence": "unresolved",
    }


def resolved(project, catalog, func, domain, constants):
    """Compile the closed kernel in isolation with Cairo's final lowering queries.
    This corroborates primitive type resolution, not name resolution in arbitrary modules.
    """
    import json
    import tempfile
    from pathlib import Path

    from measure import ORACLE

    file = func["file"]
    code = (project.member / file).read_bytes()
    name = func["function"]

    def source(f):
        lo, hi = f["span"]
        return code[lo:hi].decode()

    defs = [source(func)]
    if domain["op"] == "packed":
        for helper in catalog["functions"]:
            if (
                helper["file"] == file
                and helper != func
                and re.search(r"\b" + re.escape(helper["function"]) + r"\s*\(", defs[0])
            ):
                defs.append(source(helper))
    prefix = []
    for k in ("divisor", "mask", "scale"):
        x = domain.get(k)
        if constants.get(x):
            ty, n = constants[x]
            prefix.append(f"const {x}: {ty} = {n};")
    src = "\n".join(sorted(set(prefix)) + defs)
    core = next(
        Path(p["root"]) / "src" for p in project.meta["packages"] if p["name"] == "core"
    )
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        path = tmp / "kernel.cairo"
        path.write_text(src)
        run(ORACLE, "lowered", path, "--corelib", core, "-o", tmp / "lowered.json")
        lir = json.loads((tmp / "lowered.json").read_bytes())
    key = "kernel::kernel::" + name
    body = lir["functions"][key]
    types = [
        v.replace("core::integer::", "")
        for v in body["param_types"]
        if v not in ("GasBuiltin", "Bitwise", "RangeCheck")
    ]
    require(
        types == [x[1] for x in func["params"]]
        and (
            body["ret_types"][-1] == "core::integer::" + func["returns"]
            or "::" + func["returns"] + "," in body["ret_types"][-1]
        ),
        "resolution mismatch",
    )
    calls = set()

    def visit(node):
        if isinstance(node, dict):
            if "callee" in node:
                callee = node["callee"]
                if "user" in callee:
                    require(
                        callee["user"].startswith(("core::", "kernel::kernel::")),
                        "unresolved dispatch",
                    )
                    calls.add(callee["user"])
                if "extern" in callee:
                    calls.add(callee["extern"])
            for x in node.values():
                visit(x)
        if isinstance(node, list):
            for x in node:
                visit(x)

    visit(lir["functions"])
    require(not any("syscall" in c for c in calls), "effectful projection")
    from resolution import match

    project_binding = match(project, name, src)
    # Independently re-lower the original as a canonical operator expression.
    # This rules out custom division, swapped operands, different constants or
    # extra statements even if the recognizer misclassifies a token sequence.
    if domain["op"] in ("fixed", "quotient") and not domain.get("resolved"):
        params = ", ".join(k + ": u256" for k, _, _ in func["params"])
        lhs = (
            domain["word"]
            if domain["op"] == "quotient"
            else "(" + domain["a"] + " * " + domain["b"] + ")"
        )
        canonical = f"fn {name}({params}) -> u256 {{ {lhs} / {domain['scale']} }}"
        match(project, name, "\n".join(prefix + [canonical]))
        project_binding["reference"] = digest(canonical.encode())
    return {
        "project": project_binding,
        "kernel_sha256": digest(src.encode()),
        "parameter_types": types,
        "returns": body["ret_types"],
        "callees": sorted(calls),
    }


def chain(change, catalog, constants):
    """Match normalized conditional multiplies against the lowered fast path, in order."""
    lo, hi = change["parts"][0]["span"]
    seq = [
        s
        for f in catalog["functions"]
        if f["file"] == change["file"] and f["function"] == change["function"]
        for s in f["statements"]
        if lo <= s["span"][0] and s["span"][1] <= hi
    ]
    steps = []
    for s in seq:
        m = re.fullmatch(
            r"if (\w+)&(\w+)!=0\{(\w+)=\(\3\*(\w+)\)/(\w+);\}", s["tokens"]
        )
        if not m:
            return None
        flags, bit, value, factor, scale = m.groups()
        if not constants.get(scale) or not constants.get(factor):
            return None
        q = constants[scale][1]
        multiplier = constants[factor][1]
        if not 0 <= multiplier <= q or not (1 < q <= 2**120 and q & (q - 1) == 0):
            return None
        steps.append([flags, bit, value, factor, scale, multiplier, q])
    if not steps:
        return None
    return {"op": "chain", "q": steps[0][-1], "steps": steps}


def check_chain(d, code):
    fast, slow = (re.sub(r"\s+", "", s) for s in code.split("} else {", 1))
    q = d["q"]
    p = d["steps"][0][2]
    require(fast.startswith(f"if{p}.high==0&&{p}.low<={q:#x}&&"), "missing Q guard")
    guards, body = fast.split("{letmuthc_value:u128=" + p + ".low;", 1)
    expected = set()
    fallback = ""
    charge = "core::gas::withdraw_gas().expect('Outofgas');"
    for flags, bit, value, factor, scale, multiplier, unit in d["steps"]:
        require(p == value and unit == q and 0 <= multiplier <= q, "inconsistent bound")
        expected.update([f"{factor}=={multiplier:#x}_u256", f"{scale}=={q:#x}_u256"])
        cond = f"if{flags}&{bit}!=0{{"
        fallback += cond + f"{p}=({p}*{factor})/{scale};}}"
        pattern = (
            cond + f"lethc_product:felt252=hc_value.into()*{factor}.low.into();"
            "letu256{low:hc_low,high:hc_high}=hc_product.into();"
            f"hc_value=hc_high*{2**128 // q:#x}+hc_low/{q:#x};}}"
        )
        body = body.replace(cond + charge, cond, 1)
        require(body.startswith(pattern), "changed rounding or multiplier")
        body = body[len(pattern) :]
    require(
        set(guards.split("&&")[2:]) == expected
        and body == p + "=hc_value.into();"
        and slow == charge + fallback + "}",
        "changed guard, fallback or final value",
    )


def forwarded_reads(catalog, root):
    """Specialize a read-only call chain at the caller with a live map lookup.

    Only copy straight-line local view bodies with matching argument bindings.
    A successful pattern is a proposal. Trace certification is mandatory.
    """
    functions = catalog["functions"]
    for fn in functions:
        if not fn["state"]:
            continue
        file = fn["file"]

        def view(name, file=file):
            found = [
                f for f in functions if f["file"] == file and f["function"] == name
            ]
            if (
                len(found) == 1
                and found[0]["params"]
                and found[0]["params"][0] == ["self", "@ContractState", False]
                and not any(p[2] for p in found[0]["params"])
            ):
                return found[0]

        def source(stmt, file=file):
            a, b = stmt["span"]
            return (root / file).read_bytes()[a:b].decode()

        live = {}
        for stmt in fn["statements"]:
            t = stmt["tokens"]
            read = re.fullmatch(r"let (?:mut )?(\w+)=self\.(\w+)\.read\((\w+)\);", t)
            if read:
                live[read[2], read[3]] = read[1]
                continue
            call = re.fullmatch(r"let (\w+)=self\.(\w+)\((\w+),(\w+)\);", t)
            if call and live and (outer := view(call[2])):
                if [p[0] for p in outer["params"]] != ["self", call[3], call[4]]:
                    continue
                body = outer["statements"]
                if len(body) < 3:
                    continue
                head = re.fullmatch(
                    r"let (\w+)=self\.(\w+)\((\w+),(\w+)\);", body[0]["tokens"]
                )
                sub = re.fullmatch(
                    r"let (\w+)=self\.(\w+)\((\w+),(\w+)\.(\w+)\);", body[1]["tokens"]
                )
                if (
                    not head
                    or not sub
                    or not (prefix := view(head[2]))
                    or not (inner := view(sub[2]))
                ):
                    continue
                if len(prefix["statements"]) != 1 or not re.fullmatch(
                    r"self\.\w+\.read\(\(\w+,\w+\)\)", prefix["statements"][0]["tokens"]
                ):
                    continue
                innerbody = inner["statements"]
                if len(innerbody) < 2 or len(inner["params"]) != 3:
                    continue
                load = re.fullmatch(
                    r"let (\w+)=self\.(\w+)\.read\((\w+)\);", innerbody[0]["tokens"]
                )
                if (
                    not load
                    or load[3] != inner["params"][1][0]
                    or load[3] != call[3]
                    or sub[3] != call[3]
                    or sub[4] != call[4]
                    or live.get((load[2], load[3])) != load[1]
                ):
                    continue
                if any(
                    re.search(
                        r"\b(return|break|continue|ref|syscalls)\b|\.write\(",
                        x["tokens"],
                    )
                    for x in body + innerbody
                ):
                    continue
                binding = inner["params"][2][0]
                if binding in (load[1], load[3]) or head[1] in (
                    load[1],
                    load[3],
                    call[4],
                ):
                    continue
                lines = [
                    f"let {call[1]} = {{",
                    source(body[0]),
                    f"let {sub[1]} = {{",
                    f"let {binding} = {sub[4]}.{sub[5]};",
                    *map(source, innerbody[1:]),
                    "};",
                    *map(source, body[2:]),
                    "};",
                ]
                yield composition(
                    fn,
                    [(stmt["span"], "\n".join(lines))],
                    "forward-map-read",
                    {
                        "op": "storage",
                        "field": load[2],
                        "key": load[3],
                        "path": [fn["function"], call[2], sub[2]],
                        "primitive": "map",
                    },
                    "Read-only inlining. Check all effects under successful-read, ample-gas semantics.",
                )
                live.clear()
            elif (
                any(
                    x in t
                    for x in (
                        "self.",
                        "ref ",
                        "syscall",
                        "withdraw_gas",
                        "return",
                        "::call",
                    )
                )
                or not t.startswith(("let ", "let(", "assert("))
                or any(
                    re.search(rf"\blet (mut )?({v}|{k})\b", t)
                    for (_, k), v in live.items()
                )
            ):
                live.clear()
