"""Cross-check the two released OpenZeppelin Falcon-512 forward graphs.

Usage: python3 -I tools/falcon_graph.py --source /path/to/ecosystem/src

Reads pinned Cairo sources only. No checkout scripts or generator are run.
The checker compares the straight-line arithmetic, constants, output layout
and intervals to the public specification in Verify/FalconPacking.lean.
It is independent structural evidence. Lean does not import this report.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from typing import NamedTuple

REPO = "OpenZeppelin/cairo-contracts"
REVISION = "bba6a71b15b2cd9b9a215b145aa49af8a6043a45"
SOURCE_SHA256 = "538a320ddb26715b77cbc88193be874c04d245a7fe76e085666cc576581aa447"
PINS = Path(__file__).resolve().parents[1] / "bench/ecosystem/sources.json"
BASE = "packages/account/src/falcon_512/"
PRESETS = "packages/presets/src/"
FAST = "ntt/falcon512_fast.cairo"
PAIRED = "ntt/falcon512_packed.cairo"
FILES = {
    **{name: BASE + name for name in (
        FAST, PAIRED, "ntt/roots_felt.cairo", "ntt/roots_scaled.cairo", "ntt/bitrev.cairo",
        "ntt/falcon512.cairo", "ntt/engine.cairo", "ntt.cairo", "falcon.cairo", "zq.cairo",
        "packing.cairo", "account.cairo", "verifier_impls.cairo", "hashing/hash_to_point.cairo",
        "hashing/shake256.cairo",
    )},
    "account_module": "packages/account/src/falcon_512.cairo",
    "preset_hint": PRESETS + "falcon_512_shake_account.cairo",
    "preset_direct": PRESETS + "falcon_512_shake_direct_account.cairo",
}
P = (1 << 251) + 17 * (1 << 192) + 1
Q, N, DEPTH = 12289, 512, 9
RADIX = 1 << 123
SHIFT = 2305326338167692580222332728864932068
CHANNEL_MAX = 4610229656480558268426730215781171428
OFFSET = 4610229656480558268426730215781171709
PACKED_SHIFT = SHIFT * (1 + RADIX)
PACKED_MAX = CHANNEL_MAX * (1 + RADIX)
OPS = 3 * (N // 2) * DEPTH
BOUND = 34_034_726


class Mismatch(ValueError):
    """A required correspondence is absent."""


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise Mismatch(reason)


def same(actual, expected, label: str) -> None:
    if actual != expected:
        raise Mismatch(f"{label}: expected {str(expected)[:100]}, found {str(actual)[:100]}")


def compact(text: str) -> str:
    """Normalize the fixed generated syntax, including multi-line type arguments."""
    text = re.sub(r"//[^\n]*", "", text)
    return re.sub(r",(?=[>\]\)])", "", re.sub(r"\s+", "", text))


def pinned_sources(source: Path) -> tuple[dict[str, str], dict[str, str]]:
    # Match bench/ecosystem/prepare.py's sorted Cairo + Scarb manifest.
    pin = json.loads(PINS.read_text(encoding="utf-8"))["repositories"][REPO]
    same(pin["rev"], REVISION, "ecosystem revision")
    same(pin["source_sha256"], SOURCE_SHA256, "ecosystem source digest")
    checkout = REPO.replace("/", "__")
    roots = [source, source / checkout, source / "src" / checkout]
    candidates = [path for path in roots if (path / FILES[FAST]).is_file()]
    require(len(candidates) == 1, "expected one Cairo Contracts checkout or ecosystem source root")
    root = candidates[0]
    require(not root.is_symlink(), "refusing a symlinked checkout")
    wanted = {path: name for name, path in FILES.items()}
    manifest = sha256()
    texts, digests = {}, {}
    for path in sorted(root.rglob("*")):
        if path.suffix != ".cairo" and path.name not in ("Scarb.toml", "Scarb.lock"):
            continue
        require(path.is_file() and not path.is_symlink(), f"invalid source file {path}")
        rel = path.relative_to(root).as_posix()
        data = path.read_bytes()
        digest = sha256(data).hexdigest()
        manifest.update(f"{digest}  {rel}\n".encode())
        if rel in wanted:
            texts[wanted[rel]] = compact(data.decode("utf-8"))
            digests[rel] = digest
    same(manifest.hexdigest(), SOURCE_SHA256, f"source drift at {REPO} {REVISION}")
    same(sorted(texts), sorted(FILES), "missing public verifier source")
    return texts, digests


def function(text: str, name: str, signature: str | None = None) -> str:
    """Return the single balanced body in the pinned, normalized source."""
    prefix = f"fn{name}("
    same(text.count(prefix), 1, f"function {name}")
    start = text.index(prefix)
    brace = text.index("{", start)
    if signature is not None:
        same(text[start:brace], prefix + signature, f"{name} signature")
    level = 1
    for mark in re.finditer(r"[{}]", text[brace + 1:]):
        level += 1 if mark[0] == "{" else -1
        if level == 0:
            return text[brace + 1:brace + 1 + mark.start()]
    raise Mismatch(f"unterminated {name}")


def once(text: str, part: str, label: str) -> None:
    same(text.count(compact(part)), 1, label)


def names(prefix: str, count: int, suffix: str = "") -> str:
    return ",".join(f"{prefix}{i}{suffix}" for i in range(count))


def constant_array(text: str, name: str, ty: str, length: int) -> list[int]:
    key = f"const{name}:[{ty};{length}]=["
    same(text.count(key), 1, name)
    data, end, _ = text.split(key, 1)[1].partition("];")
    require(end and re.fullmatch(r"\d+(?:,\d+)*", data), f"malformed table {name}")
    values = list(map(int, data.split(",")))
    same(len(values), length, name)
    return values


def tables(files: dict[str, str]) -> tuple[list[list[int]], list[int]]:
    # Validate the smaller-root convention independently of either emitted
    # transform. Also check the inverse multiplier at every table position.
    direct = files["ntt/roots_felt.cairo"]
    inverse = files["ntt/roots_scaled.cairo"]
    lookups = [
        function(direct, "get_even_roots_felt"), function(inverse, "get_scaled_inv_roots")
    ]
    parent = [Q - 1]
    layers = []
    for depth in range(DEPTH):
        half = 1 << depth
        degree = 2 * half
        pair = []
        for source, body, kind in zip((direct, inverse), lookups, ("felt", "inv_scaled"), strict=True):
            name = f"phi{2 * degree}_roots_zq_{kind}"
            pair.append(constant_array(source, name, "felt252", half))
            dispatch = (f"if degree == {degree} {{" if degree < N else
                        'else { assert!(degree == 512, "no root table for degree");')
            once(body, dispatch + f"{name}.span() }}", f"dispatch {name}")
        roots, scaled = pair
        for j, (r, v, target) in enumerate(zip(roots, scaled, parent, strict=True)):
            require(0 < r <= Q // 2 and r * r % Q == target,
                    f"wrong smaller root at degree {degree}, index {j}")
            require(0 < v < Q and 2 * r * v % Q == 1,
                    f"wrong scaled reciprocal at degree {degree}, index {j}")
        parent = [x for r in roots for x in (r, Q - r)]
        layers.append(roots)
    same(len(set(parent)), N, "distinct final points")
    require(all(pow(v, N, Q) == Q - 1 for v in parent), "invalid negacyclic evaluation points")
    bitrev = files["ntt/bitrev.cairo"]
    perm = constant_array(bitrev, "BITREV_512", "u16", N)
    same(perm, [int(f"{i:09b}"[::-1], 2) for i in range(N)], "bit reversal")
    same(function(bitrev, "bitrev_512"), "BITREV_512.span()", "permutation access")
    return layers, perm


class Op(NamedTuple):
    kind: str
    left: str
    right: int | str


class Interval(NamedTuple):
    lo: int
    hi: int

    def scale(self, k: int) -> Interval:
        return Interval(self.lo * k, self.hi * k)

    def shifted(self, k: int) -> Interval:
        return Interval(self.lo + k, self.hi + k)

    def check(self, label: str) -> None:
        require(-(P // 2) < self.lo <= self.hi < P // 2 and self.hi - self.lo < P,
                f"{label}: ambiguous signed interval {self}")


def binary(kind: str, left: Interval, right: Interval) -> Interval:
    if kind == "add":
        return Interval(left.lo + right.lo, left.hi + right.hi)
    if kind == "sub":
        return Interval(left.lo - right.hi, left.hi - right.lo)
    require(kind == "mul" and 0 <= right.lo == right.hi, "expected fixed nonnegative scaling")
    return left.scale(right.lo)


def array_items(text: str) -> list[str]:
    require(text.startswith("[") and text.endswith("]"), "missing final array")
    items = text[1:-1].split(",")
    same(len(items), N, "output array length")
    return items


def scalar(text: str) -> tuple[list[Op], list[str], dict[str, Interval]]:
    once(text, f"const SHIFT: felt252 = {SHIFT};", "scalar shift")
    body = function(text, "ntt_falcon512_fast_inner", names("f", N, ":felt252") + ")->[felt252;512]")
    *statements, result = body.split(";")
    same(len(statements), OPS, "scalar operation count")
    nodes = []
    bounds = {f"f{i}": Interval(0, Q - 1) for i in range(N)}
    for i, statement in enumerate(statements):
        m = re.fullmatch(r"let(v\d+)=([fv]\d+)([+*-])([fv]?\d+)", statement)
        require(m is not None, f"malformed scalar node {i}")
        dest, left, operator, right = m.groups()
        same(dest, f"v{i}", "scalar row numbering")
        require(left in bounds, f"unknown left operand at {dest}")
        kind = {"+": "add", "-": "sub", "*": "mul"}[operator]
        if kind == "mul":
            require(right.isdigit() and 0 < int(right) < Q, f"non-root multiplier at {dest}")
            right = int(right)
            arg = Interval(right, right)
        else:
            require(right in bounds, f"unknown right operand at {dest}")
            arg = bounds[right]
        out = binary(kind, bounds[left], arg)
        out.check(dest)
        bounds[dest] = out
        nodes.append(Op(kind, left, right))
    outputs = []
    for i, word in enumerate(array_items(result)):
        require(word.endswith("+SHIFT"), f"missing shift on scalar output {i}")
        ref = word.removesuffix("+SHIFT")
        require(ref in bounds, f"unknown scalar output {i}")
        shifted = bounds[ref].shifted(SHIFT)
        require(0 <= shifted.lo <= shifted.hi <= CHANNEL_MAX < RADIX < 2**128,
                f"unsafe scalar output {i}: {shifted}")
        outputs.append(ref)
    same(max(bounds[ref].hi + SHIFT for ref in outputs), CHANNEL_MAX, "release channel maximum")
    same(SHIFT % Q, 0, "release shift modulo q")
    return nodes, outputs, bounds


def reference(nodes: list[Op], outputs: list[str], layers: list[list[int]], perm: list[int]) -> None:
    """Match the recursive generated order to an independent level-wise layout.

    No test vectors are involved. Each reference operation consumes one
    distinct source node by operand identity. Checking the 512 final names
    also checks the output permutation, including the signs of each pair.
    """
    pending = {node: f"v{i}" for i, node in enumerate(nodes)}
    same(len(pending), len(nodes), "unique scalar expressions")

    def use(kind: str, x: str, y: int | str) -> str:
        op = Op(kind, x, y)
        require(op in pending, f"missing or repeated butterfly node {op}")
        return pending.pop(op)

    work = [f"f{i}" for i in perm]
    for roots in layers:
        half = len(roots)
        merged = []
        for start in range(0, N, 2 * half):
            for j, root in enumerate(roots):
                x, y = work[start + j], work[start + half + j]
                scaled = use("mul", y, root)
                merged.extend((use("add", x, scaled), use("sub", x, scaled)))
        work = merged
    require(not pending, "unconsumed scalar operations")
    for i, (actual, expected) in enumerate(zip(outputs, work, strict=True)):
        same(actual, expected, f"reference output {i}")


def declarations(text: str) -> tuple[dict[str, Interval], dict[str, tuple[str, ...]]]:
    bounds = {"PackingZq": Interval(0, Q - 1)}
    pattern = r"type(Bound\d+)=BoundedInt<(-?\d+),(-?\d+)>;"
    for name, lo, hi in re.findall(pattern, text):
        require(name not in bounds, f"duplicate interval {name}")
        bounds[name] = Interval(int(lo), int(hi))
        bounds[name].check(name)
    same(set(bounds) - {"PackingZq"}, {f"Bound{i}" for i in range(1, 2564)}, "bounded type IDs")
    helpers = {}
    pattern = (r"impl(Arithmetic\d+)of(Add|Sub|Mul)Helper<(\w+),(\w+)>"
               r"\{typeResult=(\w+);\}")
    for name, kind, left, right, result in re.findall(pattern, text):
        require(name not in helpers, f"duplicate helper {name}")
        require(all(t in bounds for t in (left, right, result)), f"undeclared type in {name}")
        helpers[name] = kind.lower(), left, right, result
    same(set(helpers), {f"Arithmetic{i}" for i in range(2047)}, "arithmetic helper IDs")
    same(bounds["Bound1"], Interval(0, (Q - 1) * (1 + RADIX)), "packed input bound")
    same(bounds["Bound2559"], Interval(RADIX, RADIX), "packed divisor")
    same(bounds["Bound2561"], Interval(0, PACKED_MAX), "packed result bound")
    same(bounds["Bound2562"], Interval(0, CHANNEL_MAX), "upper lane bound")
    same(bounds["Bound2563"], Interval(0, RADIX - 1), "lower lane bound")
    once(text, "type PackedOutput = Bound2561;", "packed output alias")
    return bounds, helpers


_TYPED = re.compile(r"let(v\d+)=(mul|add|sub)::<(\w+),(\w+),(Arithmetic\d+)>\((\w+),(\w+)\)")


def typed_rows(statements: list[str], inputs: dict[str, str], bounds: dict[str, Interval],
               helpers: dict[str, tuple[str, ...]], used: set[str]) -> tuple[list[Op], list[Interval]]:
    types = dict(inputs)
    nodes, measured = [], []
    for i, statement in enumerate(statements):
        match = _TYPED.fullmatch(statement)
        require(match is not None, f"malformed typed operation {i}")
        dest, kind, lhs, rhs, helper, left, right = match.groups()
        same(dest, f"v{i}", "packed row numbering")
        require(helper in helpers, f"missing {helper} at {dest}")
        same(helpers[helper][:3], (kind, lhs, rhs), f"{helper} at {dest}")
        used.add(helper)
        same(types.get(left), lhs, f"left operand type at {dest}")
        if right.isdigit():
            right = int(right)
            same(bounds[rhs], Interval(right, right), f"literal type at {dest}")
        else:
            same(types.get(right), rhs, f"right operand type at {dest}")
        result = helpers[helper][3]
        interval = binary(kind, bounds[lhs], bounds[rhs])
        same(bounds[result], interval, f"inclusive result interval at {dest}")
        types[dest] = result
        nodes.append(Op(kind, left, right))
        measured.append(interval)
    return nodes, measured


def packed(text: str, nodes: list[Op], outputs: list[str],
           scalar_bounds: dict[str, Interval]) -> dict:
    bounds, helpers = declarations(text)
    used = set()
    body = function(text, "pack", "a:PackingZq,b:PackingZq)->Bound1")
    *statements, result = body.split(";")
    inputs, ranges = typed_rows(statements, {"a": "PackingZq", "b": "PackingZq"}, bounds, helpers, used)
    same(inputs, [Op("mul", "b", RADIX), Op("add", "a", "v0")], "input channel packing")
    same(result, "v1", "pack result")
    same(ranges[-1], bounds["Bound1"], "pack result interval")

    body = function(text, "inner", names("f", N, ":Bound1") + ")->[PackedOutput;512]")
    *statements, result = body.split(";")
    same(len(statements), OPS + N, "packed operation and shift count")
    inputs = {f"f{i}": "Bound1" for i in range(N)}
    ops, ranges = typed_rows(statements, inputs, bounds, helpers, used)
    same(used, set(helpers), "coverage of generated arithmetic helpers")
    for i, op in enumerate(nodes):
        same(ops[i], op, f"scalar and packed expressions v{i}")
        same(ranges[i], scalar_bounds[f"v{i}"].scale(RADIX + 1), f"scaled interval v{i}")
    for i, ref in enumerate(array_items(result)):
        idx = OPS + i
        same(ref, f"upcast(v{idx})", f"packed output order {i}")
        same(ops[idx], Op("add", outputs[i], PACKED_SHIFT), f"packed shift operand {i}")
        expected = scalar_bounds[outputs[i]].shifted(SHIFT).scale(RADIX + 1)
        same(ranges[idx], expected, f"paired shifted interval {i}")
        require(0 <= expected.lo <= expected.hi <= PACKED_MAX < P, f"output upcast {i}")
    require(((1 << 128) - 1) * (1 + RADIX) < P, "u128 pair may wrap the Cairo field")
    return {
        "arithmetic_helpers": len(used),
        "bounded_types": len(bounds) - 1,
        "paired_operations": len(ops),
        "max_absolute_signed_intermediate": max(abs(x) for pair in ranges for x in pair),
        "min_shifted_single": min(scalar_bounds[x].lo + SHIFT for x in outputs),
        "max_shifted_single": CHANNEL_MAX,
        "packed_max": PACKED_MAX,
        "radix": RADIX,
        "shift": SHIFT,
        "packed_shift": PACKED_SHIFT,
    }


def product_remainder(text: str) -> dict:
    maximum = (RADIX - 1) * (2**16 - 1)
    low, high = OFFSET - CHANNEL_MAX, maximum + OFFSET
    require(0 < low <= high < P and OFFSET % Q == 0 and high // Q < 2**128,
            "product-remainder bounds")
    expected = {
        "CheckProduct": (0, maximum), "CheckOffset": (OFFSET, OFFSET),
        "CheckShifted": (OFFSET, high), "CheckDifference": (low, high),
        "CheckDivisor": (Q, Q),
    }
    for name, (lo, hi) in expected.items():
        once(text, f"type {name} = BoundedInt<{lo},{hi}>;", name)
    once(text, """impl Split of DivRemHelper<Bound2561,Bound2559> {
        type DivT=Bound2562; type RemT=Bound2563; }""", "div_rem channels")
    for name, left, right, result in [
        ("Mul", "Bound2563", "u16", "CheckProduct"),
        ("Add", "CheckProduct", "CheckOffset", "CheckShifted"),
        ("Sub", "CheckShifted", "Bound2562", "CheckDifference"),
    ]:
        once(text, f"impl Check{name} of {name}Helper<{left},{right}>{{type Result={result};}}", name)
    once(text, f"""impl CheckDiv of DivRemHelper<CheckDifference,CheckDivisor> {{
        type DivT=BoundedInt<{low // Q},{high // Q}>; type RemT=PackingZq; }}""", "remainder types")
    actual = function(text, "product_remainder", "value:PackedOutput,key:u16)->felt252")
    expected_body = compact(f"""
        let divisor: NonZero<Bound2559> = {RADIX};
        let (b,a)=div_rem::<Bound2561,Bound2559,Split>(value,divisor);
        let product=mul::<Bound2563,u16,CheckMul>(a,key);
        let shifted=add::<CheckProduct,CheckOffset,CheckAdd>(product,{OFFSET});
        let difference=sub::<CheckShifted,Bound2562,CheckSub>(shifted,b);
        let q:NonZero<CheckDivisor>={Q};
        let (_,remainder)=div_rem::<CheckDifference,CheckDivisor,CheckDiv>(difference,q);
        upcast(remainder)
    """)
    same(actual, expected_body, "packed remainder data flow")
    return {"offset": OFFSET, "min_dividend": low, "max_dividend": high, "max_quotient": high // Q}


def wrappers(fast: str, paired: str) -> None:
    """Check every input and output lane in both generated entry points."""
    for definition in [
        f"type Falcon512Zq=BoundedInt<0,{Q - 1}>;",
        f"type Falcon512Q=UnitInt<{Q}>;",
        f"type U128AsBounded=BoundedInt<0,{2**128 - 1}>;",
        f"const FALCON512_Q_NZ:NonZero<Falcon512Q>={Q};",
        "impl Falcon512FastDivRemImpl of DivRemHelper<U128AsBounded,Falcon512Q>{"
        f"type DivT=BoundedInt<0,{(2**128 - 1) // Q}>; type RemT=Falcon512Zq;}}",
    ]:
        once(fast, definition, "scalar conversion types")
    same(function(fast, "felt252_as_u128", "value:felt252)->u128"),
         compact("value.try_into().expect('fast NTT: output too large')"), "u128 conversion")
    body = function(fast, "ntt_falcon512_fast_u16_unchecked", "mutf:Span<u16>)->Array<u16>")
    direct = f"""
        assert(f.len()==512,'fast NTT: bad length');
        let boxed=f.multi_pop_front::<512>().unwrap();
        let [{names('f', N)}]=boxed.unbox();
        let raw=ntt_falcon512_fast_inner({names('f', N, '.into()')});
        let mut output=array![];
        let mut values=raw.span();
        while let Some(chunk)=values.multi_pop_front::<8>(){{
        let [{names('v', 8)}]=(*chunk).unbox();
    """
    for i in range(8):
        direct += f"""let bounded:U128AsBounded=upcast(felt252_as_u128(v{i}));
                      let (_,reduced)=bounded_int_div_rem(bounded,FALCON512_Q_NZ);
                      output.append(upcast(reduced));"""
    same(body, compact(direct + "}output"), "scalar argument and output order")

    body = function(paired, "ntt_falcon512_packed",
                    "muta:Span<PackingZq>,mutb:Span<PackingZq>)->Array<PackedOutput>")
    pair = f"""
        assert(a.len()==512 && b.len()==512,'packed NTT: bad length');
        let mut packed=array![];
        while let Some(chunk)=a.multi_pop_front::<32>(){{
        let [{names('a', 32)}]=(*chunk).unbox();
        let [{names('b', 32)}]=(*b.multi_pop_front::<32>().unwrap()).unbox();
    """
    pair += "".join(f"packed.append(pack(a{i},b{i}));" for i in range(32))
    pair += f"""}}
        let mut packed=packed.span();
        let [{names('f', N)}]=packed.multi_pop_front::<512>().unwrap().unbox();
        let raw=inner({names('f', N)});
        let mut values=raw.span();
        let mut output=array![];
        while let Some(chunk)=values.multi_pop_front::<32>(){{
        let [{names('o', 32)}]=(*chunk).unbox();
    """
    pair += "".join(f"output.append(o{i});" for i in range(32))
    same(body, compact(pair + "}output"), "packed channel, argument and output order")


def inverse_schedule(files: dict[str, str]) -> dict:
    """Check the release split constants, selected equations and range schedule."""
    cfg = files["ntt/falcon512.cairo"]
    same(function(cfg, "inverse_config"), "config_with_perm(512,9,bitrev_512(),false)",
         "inverse configuration")
    for constant in (
        f"const Q_NZ:NonZero<u128>={Q};", f"const Q_FELT:felt252={Q};",
        f"const I2_FELT:felt252={(Q + 1) // 2};", "const REDUCED_BITS:u32=14;",
        "const PRODUCT_BITS:u32=28;", f"const PRODUCT_BOUND_FELT:felt252={Q**2};",
        "inv_growth_felt:24578,", "inv_growth_bits:15,",
        "split_scaled.append(get_scaled_inv_roots(size));",
    ):
        once(cfg, constant, "inverse constants")
    engine = files["ntt/engine.cairo"]
    once(engine, "const SAFE_BITS:u32=126;", "inverse safe bit count")
    split = function(engine, "split_level")
    for i in range(4):
        once(split, f"out.append(i2*(x{i}0+x{i}1));tmp.append(w{i}*x{i}0+off-w{i}*x{i}1);",
             f"inverse split pair {i}")
    once(split, "out.append(i2*(x0+x1));tmp.append(*w*x0+off-*w*x1);", "scalar inverse split")
    once(split, "".join(f"out.append(t{i});" for i in range(4)), "inverse odd output order")
    reduction = function(engine, "reduce_pass")
    for i in range(8):
        once(reduction, f"let (_,r{i})=DivRem::div_rem(v{i}.try_into().unwrap(),q_nz);",
             f"reduction lane {i}")
    once(reduction, "".join(f"out.append(r{i}.into());" for i in range(8)), "reduction order")
    inv = function(engine, "intt")
    once(inv, """while h!=1{
        if bits+growth_bits>SAFE_BITS{
            cur=reduce_pass(cur,q_nz).span(); bits=qbits; bound=q_felt;
        }
        cur=split_level(cur,*split_roots.at(level),i2,n,h,bound*q_felt).span();
        bound=bound*growth_felt; bits+=growth_bits; h=h/2; level-=1;
    }""", "inverse level recurrence")
    once(inv, """if bits+growth_bits>SAFE_BITS{
        cur=reduce_pass(cur,q_nz).span(); bound=q_felt;
    }""", "final inverse level range guard")
    once(inv, "last.append(i2*(x0+x1));last.append(t0*x0+off-t0*x1);", "final inverse split")
    once(inv, """let vu:u128=(*out_src.at((*p).into())).try_into().unwrap();
        let (_,rem)=DivRem::div_rem(vu,q_nz); out.append(rem.into());""", "final permutation")
    # For a,b<B, i2*(a+b) and v*a+B*q-v*b are both in [0,2qB).
    # No sign assumption on (a-b) is needed. Offsets vanish modulo q.
    levels, reductions = [], []
    bound, bits = Q**2, 28
    for depth in reversed(range(DEPTH)):
        if bits + 15 > 126:
            require(bound <= 2**128, "unsafe intermediate reduction")
            reductions.append(depth)
            bound, bits = Q, 14
        top = 2 * Q * bound
        require((Q + 1) * (bound - 1) < top and
                (Q - 1) * (bound - 1) <= bound * Q and
                (Q - 1) * (bound - 1) + bound * Q < top,
                f"inverse interval at depth {depth}")
        bits += 15
        require(top <= 2**bits <= 2**126 < P, f"inverse overflow at depth {depth}")
        levels.append({"depth": depth, "exclusive_bound": top, "bits": bits})
        bound = top
    return {"raw_product_levels": levels, "reduce_before_depth": reductions}


def slot_codec(packing: str) -> None:
    """Check every extraction, canonicality guard, conversion and output position."""
    once(packing, "const PACKED_SLOTS:u32=29;", "polynomial length")
    once(packing, "type PackingZq=BoundedInt<0,12288>;", "coefficient range")
    once(packing, f"type PackingQ=UnitInt<{Q}>;", "digit divisor type")
    once(packing, f"const PACKING_Q_NZ:NonZero<PackingQ>={Q};", "digit divisor")
    for i in range(1, 9):
        quotient = "PackingZq" if i == 1 else f"Acc{i-1}"
        once(packing, f"type Acc{i}=BoundedInt<0,{Q**(i+1)-1}>;", f"{i+1}-digit bound")
        once(packing, f"impl PackingDivRemAcc{i}Impl of DivRemHelper<Acc{i},PackingQ>{{"
             f"type DivT={quotient}; type RemT=PackingZq;}}", f"{i+1}-digit quotient")
    for name, impl, ty, convert in [
        ("unpack_512_zq", "PackingCanonical", "PackingZq", "value"),
        ("unpack_512_u16", "PackingU16", "u16", "upcast(value)"),
    ]:
        sig = f"packed:Span<felt252>)->Option<Array<{ty}>>"
        same(function(packing, name, sig), "unpack_512_as(packed)", f"decoder {name}")
        once(packing, f"impl {impl} of PackingConversion<{ty}>{{#[inline(always)]"
             f"fn convert(value:PackingZq)->{ty}{{{convert}}}}}", f"digit conversion {name}")

    generic = "<T,+Drop<T>,+PackingConversion<T>>"
    expected = """
        if packed.len()!=PACKED_SLOTS {return None;}
        let mut coeffs:Array<T>=array![];
        let mut full_slots=packed.slice(0,PACKED_SLOTS-1);
        while let Some(chunk)=full_slots.multi_pop_front::<7>(){
            let [f0,f1,f2,f3,f4,f5,f6]=(*chunk).unbox();
            if """ + "||".join(f"!unpack_full_slot_as(f{i},ref coeffs)" for i in range(7)) + """
            {return None;}
        }
        let last:u256=(*packed.at(PACKED_SLOTS-1)).into();
        if last.high!=0||!unpack_half8_as(last.low,ref coeffs){return None;}
        Some(coeffs)
    """
    same(function(packing, "unpack_512_as" + generic, "packed:Span<felt252>)->Option<Array<T>>"),
         compact(expected), "four groups of seven full slots and one short slot")
    same(function(packing, "unpack_full_slot_as" + generic, "felt:felt252,refcoeffs:Array<T>)->bool"),
         compact("""let value:u256=felt.into();
            unpack_half9_as(value.low,ref coeffs)&&unpack_half9_as(value.high,ref coeffs)"""),
         "low and high half order")
    for count in (9, 8):
        steps = f"let Some(value):Option<Acc{count-1}>=downcast(value)else{{return false;}};"
        for j in range(count-1):
            src = "value" if j == 0 else "rest"
            steps += f"let (rest,d{j})=bounded_int_div_rem({src},PACKING_Q_NZ);"
        for digit in [f"d{j}" for j in range(count-1)] + ["rest"]:
            steps += f"coeffs.append(PackingConversion::convert({digit}));"
        same(function(packing, f"unpack_half{count}_as" + generic, "value:u128,refcoeffs:Array<T>)->bool"),
             compact(steps + "true"), f"{count}-digit decoding and final quotient")
    require(4 * 7 * 18 + 8 == N and Q**9 < 2**128 and (1+2**128) * (Q**9-1) < P,
            "canonical polynomial packing extent")


def account_boundary(account: str) -> None:
    """Check data dependencies of the account layer separately from each verifier."""
    # Separate the implementation from the ABI mixin that forwards the same names.
    base = account.split("#[embeddable_as(SRC6CamelOnlyImpl)]", 1)[0]
    once(account, "#[embeddable_as(SRC6CamelOnlyImpl)]", "end of public implementation")
    for name in ("__validate__", "__validate_declare__", "__validate_deploy__"):
        same(function(base, name), "self.validate_transaction::<Verifier>()", name)
    query = function(base, "is_valid_signature")
    same(query, "ifVerifier::verify(hash,self.read_public_key().span(),signature.span())"
                "{starknet::VALIDATED}else{0}", "query response")
    internal = account.replace("<implVerifier:Falcon512SignatureVerifier>(", "(")
    same(function(internal, "validate_transaction"),
         "lettx_info=starknet::get_tx_info().unbox();assert(Verifier::verify(tx_info.transaction_hash,"
         "self.read_public_key().span(),tx_info.signature),Errors::INVALID_SIGNATURE);starknet::VALIDATED",
         "transaction verification and return")
    same(function(internal, "assert_only_self"),
         "letcaller=starknet::get_caller_address();letself=starknet::get_contract_address();"
         "assert(self==caller,Errors::UNAUTHORIZED);", "caller binding")
    owner = function(internal, "assert_valid_new_owner")
    same(owner, "letmessage_hash=PoseidonTrait::new().update_with('StarkNetMessage')"
                ".update_with('accept_ownership').update_with(starknet::get_contract_address())"
                ".update_with(poseidon_hash_span(current_owner)).finalize();"
                "assert(Verifier::verify(message_hash,new_owner,signature),Errors::INVALID_SIGNATURE);",
         "new-owner verification inputs")
    setter = function(base, "set_public_key")
    fragments = [
        "self.assert_only_self();", "assert(Verifier::is_valid_public_key(new_public_key.span()),"
        "Errors::INVALID_PUBLIC_KEY);", "letcurrent_public_key=self.read_public_key();",
        "letremoved_owner_guid=poseidon_hash_span(current_public_key.span());",
        "letcurrent_owner=current_public_key.span();", "letnew_owner=new_public_key.span();",
        "self.assert_valid_new_owner::<Verifier>(current_owner,new_owner,signature);",
        "self.emit(OwnerRemoved{removed_owner_guid});", "self._set_public_key(new_public_key);",
    ]
    same(setter, "".join(fragments), "rotation check, write and event order")
    key = "self.Falcon512Account_public_key"
    same(function(account, "read_public_key"),
         "letmutpublic_key=array![];letlen=" + key + ".len();letmutindex=0;whileindex!=len{"
         "public_key.append(" + key + ".at(index).read());index+=1;}public_key", "indexed storage read")
    same(function(account, "_set_public_key"),
         "letnew_owner_guid=poseidon_hash_span(new_public_key.span());letstored_len=" + key + ".len();"
         "ifstored_len==0{forfeltinnew_public_key{" + key + ".push(felt);}}else{"
         "assert(stored_len==new_public_key.len().into(),Errors::INVALID_PUBLIC_KEY);letmutindex=0;"
         "forfeltinnew_public_key{" + key + ".at(index).write(felt);index+=1;}}"
         "self.emit(OwnerAdded{new_owner_guid});", "fixed-width storage write")
    init = function(internal, "initializer")
    require(init.startswith("assert(Verifier::is_valid_public_key(public_key.span()),Errors::INVALID_PUBLIC_KEY);")
            and init.endswith("self._set_public_key(public_key);"), "initializer registration order")


def verification_layout(implementations: str, account: str) -> None:
    """Bind the public verifier predicates and the separate key registration checks."""
    for key in ("public_key", "new_public_key"):
        once(account, f"assert(Verifier::is_valid_public_key({key}.span()),Errors::INVALID_PUBLIC_KEY);",
             f"account key guard {key}")
    once(account, "Verifier::verify(message_hash,new_owner,signature)", "ownership signature dispatch")
    once(account, "Verifier::verify(tx_info.transaction_hash,self.read_public_key().span(),"
         "tx_info.signature)", "transaction signature dispatch")

    salts = """
        let salt_a=*signature.at(PUBLIC_KEY_FELTS);
        let salt_b=*signature.at(PUBLIC_KEY_FELTS+1);
    """
    decoded = """
        let h_ntt=packing::unpack_512_u16(public_key)?;
        let s1=packing::unpack_512_u16(signature.slice(0,PUBLIC_KEY_FELTS))?;
    """ + salts + "Some((h_ntt,s1,salt_a,salt_b))"
    same(function(implementations, "decode_direct", "public_key:Span<felt252>,signature:Span<felt252>)"
                  "->Option<(Array<u16>,Array<u16>,felt252,felt252)>"),
         compact(decoded), "direct key, polynomial and salt positions")
    hint = """
        let Some(h_ntt)=packing::unpack_512_zq(public_key)else{return false;};
        let Some(s1)=packing::unpack_512_zq(signature.slice(0,PUBLIC_KEY_FELTS))else{return false;};
    """ + salts + """
        let Some(mul_hint)=packing::unpack_512_zq(
            signature.slice(DIRECT_SIGNATURE_FELTS,PUBLIC_KEY_FELTS))else{return false;};
    """
    direct = """
        let Some((h_ntt,s1,salt_a,salt_b))=decode_direct(public_key,signature)else{return false;};
    """
    challenge = """
        let Some(message_point)=hash_to_point_shake_512(message_hash,salt_a,salt_b)else{return false;};
    """
    for tag, decoder, count, parsing, verify in [
        ("", "zq", "SIGNATURE_FELTS", hint,
         "verify_512_with_hint_canonical(s1.span(),h_ntt.span(),mul_hint.span(),message_point.span())"),
        ("Direct", "u16", "DIRECT_SIGNATURE_FELTS", direct,
         "verify_512_direct_u16(s1.span(),h_ntt.span(),message_point.span())"),
    ]:
        name = f"Falcon512Shake{tag}Verifier"
        header = f"pubimpl{name}ofFalcon512SignatureVerifier{{"
        once(implementations, header, f"{name} implementation")
        impl = implementations.split(header, 1)[1].split("pubimpl", 1)[0]
        checks = f"if public_key.len()!=PUBLIC_KEY_FELTS||signature.len()!={count}{{return false;}}"
        same(function(impl, "verify",
                      "message_hash:felt252,public_key:Span<felt252>,signature:Span<felt252>)->bool"),
             compact(checks + parsing + challenge + "falcon::" + verify), f"{name} verifier body")
        guard = """
            if public_key.len()!=PUBLIC_KEY_FELTS{return false;}
            for value in public_key{
                if *value!=0{
                    return packing::unpack_512_""" + decoder + """(public_key).is_some();
                }
            }
            false
        """
        same(function(impl, "is_valid_public_key", "public_key:Span<felt252>)->bool"),
             compact(guard), f"{name} nonzero canonical key guard")


def verifier_paths(files: dict[str, str]) -> None:
    """Selected source bindings from the two presets to the release paths."""
    account = files["account.cairo"]
    account_boundary(account)
    require("Verifier::verify(hash,self.read_public_key().span(),signature.span())" in account,
            "missing account signature dispatch")
    implementations = files["verifier_impls.cairo"]
    verification_layout(implementations, account)
    for variant, tag in [("hint", ""), ("direct", "Direct")]:
        preset = files["preset_" + variant]
        impl = f"Falcon512Shake{tag}Verifier"
        once(preset, f"pub mod Falcon512Shake{tag}AccountUpgradeable {{", "preset module")
        once(preset, f"Falcon512AccountComponent::Falcon512AccountMixinImpl<ContractState,{impl}>;",
             f"{variant} account dispatch")
    for literal in (
        "const SALT_FELTS:u32=2;", "const PUBLIC_KEY_FELTS:u32=packing::PACKED_SLOTS;",
        "const DIRECT_SIGNATURE_FELTS:u32=PUBLIC_KEY_FELTS+SALT_FELTS;",
        "const SIGNATURE_FELTS:u32=DIRECT_SIGNATURE_FELTS+PUBLIC_KEY_FELTS;",
        "signature.slice(DIRECT_SIGNATURE_FELTS,PUBLIC_KEY_FELTS)",
    ):
        once(implementations, literal, "public layout")
    slot_codec(files["packing.cairo"])
    once(files["hashing/hash_to_point.cairo"], "type MsgWord=BoundedInt<0,61444>;", "raw hash range")

    body = files["falcon.cairo"]
    once(body, "#[cfg(not(test))] use super::ntt::falcon512_fast::ntt_falcon512_fast_u16_unchecked;",
         "release direct import")
    once(body, "#[cfg(not(test))] use super::ntt::falcon512_packed::"
         "{ntt_falcon512_packed as forward_ntt_pair, product_remainder};", "release packed import")
    once(body, """#[cfg(not(test))] #[inline(always)]
        fn forward_ntt(values:Span<u16>)->Array<u16>{ntt_falcon512_fast_u16_unchecked(values)}""",
         "release direct transform")
    once(body, f"const SIG_BOUND_512:u64={BOUND};", "norm threshold")
    hinted = function(body, "verify_512_with_hint_canonical")
    direct = function(body, "verify_512_direct_u16")
    once(hinted, "let transformed=forward_ntt_pair(s1,mul_hint);", "packed input order")
    once(direct, "let s1_ntt=forward_ntt(s1);", "direct input")
    once(direct, "let cfg=inverse_config();", "direct inverse config")
    once(direct, "let s1h=intt(prods.span(),PRODUCT_BITS,PRODUCT_BOUND_FELT,@cfg);", "raw inverse path")
    for path in (hinted, direct):
        require(path.endswith("letnorm:u64=acc.try_into().unwrap();norm<=SIG_BOUND_512"),
                "wrong norm conversion or inclusive comparison")
    for i in range(16):
        once(hinted, f"let r{i}=product_remainder(p{i},upcast(h{i}));", f"remainder lane {i}")
        once(direct, f"prods.append(product_as_felt(s1n{i},h{i}));", f"direct product lane {i}")
        once(hinted, f"acc+=centered_difference_sq_raw(m{i},t{i})+center_sq_zq(v{i});",
             f"packed norm lane {i}")
        once(direct, f"acc+=centered_difference_sq_raw(m{i},downcast(p{i}).unwrap())+center_sq(v{i});",
             f"direct norm lane {i}")
    total = "+".join(f"r{i}" for i in range(16))
    once(hinted, f"if{total}!=0{{return false;}}", "complete unrolled remainder sum")
    require(16 * (Q - 1) < P and N * 2 * (Q // 2)**2 < 2**36 < P, "unsafe accumulators")


def negative_controls(files: dict[str, str], nodes: list[Op], outputs: list[str],
                      bounds: dict[str, Interval], layers: list[list[int]], perm: list[int]) -> list[str]:
    """Exercise the structural checks on copies after validating the pinned bytes."""
    rejected = []

    def exercise(label, path, old, new, check):
        pattern = compact(old)
        same(files[path].count(pattern), 1, f"missing negative control anchor {label}")
        corrupted = {**files, path: files[path].replace(pattern, compact(new))}
        try:
            check(corrupted)
        except Mismatch:
            rejected.append(label)
        else:
            raise Mismatch(f"negative control accepted: {label}")

    def recheck_single(src):
        operations, order, _ = scalar(src[FAST])
        reference(operations, order, layers, perm)

    def recheck_pair(src):
        packed(src[PAIRED], nodes, outputs, bounds)

    exercise("scalar-multiplier", FAST, "let v0=f256*1479;", "let v0=f256*1478;", recheck_single)
    exercise("scalar-order", FAST, "v6145+SHIFT,v6146+SHIFT", "v6146+SHIFT,v6145+SHIFT", recheck_single)
    exercise("inverse-root", "ntt/roots_scaled.cairo", "phi4_roots_zq_inv_scaled:[felt252;1]=[5405]",
             "phi4_roots_zq_inv_scaled:[felt252;1]=[5406]", tables)
    exercise("packed-input", PAIRED, "let v0=mul::<Bound1,Bound2,Arithmetic0>(f256,1479);",
             "let v0=mul::<Bound1,Bound2,Arithmetic0>(f255,1479);", recheck_pair)
    exercise("packed-output", PAIRED, "upcast(v6912),upcast(v6913)",
             "upcast(v6913),upcast(v6912)", recheck_pair)
    exercise("packed-helper", PAIRED, "impl Arithmetic0 of MulHelper<Bound1,Bound2>{type Result=Bound3;}",
             "impl Arithmetic0 of MulHelper<Bound1,Bound2>{type Result=Bound4;}", recheck_pair)
    exercise("packed-offset", PAIRED, f"(v6145,{PACKED_SHIFT})",
             f"(v6145,{PACKED_SHIFT - 1})", recheck_pair)
    exercise("channel-pairing", PAIRED, "pack(a15,b15)", "pack(a15,b14)",
             lambda src: wrappers(src[FAST], src[PAIRED]))
    exercise("remainder-channel", PAIRED, "(b,a)=div_rem::<Bound2561,Bound2559,Split>",
             "(a,b)=div_rem::<Bound2561,Bound2559,Split>", lambda src: product_remainder(src[PAIRED]))
    exercise("remainder-omission", "falcon.cairo", "+r15!=0{", "+r14!=0{", verifier_paths)
    exercise("inverse-pair", "ntt/engine.cairo", "tmp.append(w1*x10+off-w1*x11);",
             "tmp.append(w1*x10+off-w1*x10);", inverse_schedule)
    exercise("direct-signature", "verifier_impls.cairo", "signature.len()!=DIRECT_SIGNATURE_FELTS",
             "signature.len()!=SIGNATURE_FELTS", verifier_paths)
    exercise("direct-salt-order", "verifier_impls.cairo", ";Some((h_ntt,s1,salt_a,salt_b))",
             ";Some((h_ntt,s1,salt_b,salt_a))", verifier_paths)
    exercise("hint-offset", "verifier_impls.cairo", "signature.slice(DIRECT_SIGNATURE_FELTS,PUBLIC_KEY_FELTS)",
             "signature.slice(PUBLIC_KEY_FELTS,PUBLIC_KEY_FELTS)", verifier_paths)
    for ty in ("zq", "u16"):
        check = "return packing::unpack_512_" + ty + "(public_key).is_some();"
        exercise(f"zero-key-{ty}", "verifier_impls.cairo", "if *value!=0{" + check,
                 "if *value==0{" + check, verifier_paths)
    exercise("registration-guard", "account.cairo", "Verifier::is_valid_public_key(new_public_key.span())",
             "true", verifier_paths)
    for label, original, changed in [
        ("query-failure", "starknet::VALIDATED}else{0}", "starknet::VALIDATED}else{1}"),
        ("transaction-result", "Errors::INVALID_SIGNATURE,);starknet::VALIDATED",
         "Errors::INVALID_SIGNATURE,);0"),
        ("caller-comparison", "assert(self==caller,", "assert(self!=caller,"),
        ("rotation-domain", ".update_with('accept_ownership')", ".update_with('accept_owner')"),
        ("owner-order", "(current_owner,new_owner,signature);", "(new_owner,current_owner,signature);"),
        ("read-index", ".at(index).read()", ".at(0).read()"),
        ("write-index", ".at(index).write(felt)", ".at(0).write(felt)"),
        ("stored-length", "stored_len==new_public_key.len()", "stored_len!=new_public_key.len()"),
    ]:
        exercise(label, "account.cairo", original, changed, verifier_paths)
    exercise("digit-upper-bound", "packing.cairo", f"type Acc8=BoundedInt<0,{Q**9-1}>;",
             f"type Acc8=BoundedInt<0,{Q**9}>;", verifier_paths)
    exercise("digit-order", "packing.cairo", "let(rest,d7)=bounded_int_div_rem(rest,PACKING_Q_NZ);",
             "let(rest,d6)=bounded_int_div_rem(rest,PACKING_Q_NZ);", verifier_paths)
    exercise("slot-count", "packing.cairo", "full_slots.multi_pop_front::<7>()",
             "full_slots.multi_pop_front::<8>()", verifier_paths)
    exercise("half-order", "packing.cairo", "unpack_half9_as(value.low,ref coeffs)",
             "unpack_half9_as(value.high,ref coeffs)", verifier_paths)
    exercise("tail-high", "packing.cairo", "if last.high!=0||!unpack_half8_as",
             "if last.high==0||!unpack_half8_as", verifier_paths)
    return rejected


def check(source: Path, controls: bool = False) -> dict:
    files, digests = pinned_sources(source)
    layers, perm = tables(files)
    nodes, outputs, bounds = scalar(files[FAST])
    reference(nodes, outputs, layers, perm)
    intervals = packed(files[PAIRED], nodes, outputs, bounds)
    remainder = product_remainder(files[PAIRED])
    wrappers(files[FAST], files[PAIRED])
    inverse = inverse_schedule(files)
    verifier_paths(files)
    # Bind the digest to parsed operations and the output wiring. No large graph
    # file or copy of upstream Cairo is required in this repository.
    graph = {"inputs": N, "operations": nodes, "outputs": outputs}
    encoded = json.dumps(graph, sort_keys=True, separators=(",", ":")).encode()
    return {
        "format": "hc-falcon-graph/v1",
        "status": "matched",
        "evidence": "independent Python source and integer-interval cross-check",
        "repository": REPO,
        "revision": REVISION,
        "source_sha256": SOURCE_SHA256,
        "files_sha256": digests,
        "reference": {
            "modulus": Q,
            "degree": N,
            "levels": DEPTH,
            "smaller_roots": sum(map(len, layers)),
            "scaled_inverse_roots": sum(map(len, layers)),
            "permutation": "9-bit reversal",
        },
        "common_graph_sha256": sha256(encoded).hexdigest(),
        "common_operations": len(nodes),
        "operation_counts": dict(Counter(op.kind for op in nodes)),
        "matching_outputs": len(outputs),
        "bounds": intervals,
        "product_remainder": remainder,
        "inverse_schedule": inverse,
        "slot_codec": {"full_slots": 28, "digits_per_half": 9, "tail_digits": 8,
                       "high_tail_zero": True, "coefficient_count": N},
        "key_registration": {"slots": 29, "nonzero": True, "canonical": True,
                             "decoders": ["unpack_512_u16", "unpack_512_zq"]},
        "account_boundary": {"transaction_entries": 3, "query_failure": 0, "stored_key_width": 29,
                             "rotation": ["self", "key", "owner", "removed", "write", "added"]},
        "public_paths": ["Falcon512ShakeAccountUpgradeable", "Falcon512ShakeDirectAccountUpgradeable"],
        "negative_controls": negative_controls(files, nodes, outputs, bounds, layers, perm)
        if controls else None,
        "scope": [
            "Full generated forward data flow, codec, verifier bodies and public key guards.",
            "Account validation, ownership guards and key storage, selected norm and inverse bindings.",
            "The Lean graph model requires an independent connection to this Cairo source.",
            "SHAKE correctness, Cairo execution and compiled bytecode remain separate obligations.",
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", "--ecosystem", type=Path, required=True,
                        help="pinned Cairo Contracts checkout, src directory, or ecosystem work directory")
    parser.add_argument("--report", "--out", type=Path, help="write JSON here instead of stdout")
    parser.add_argument("--negative-controls", action="store_true",
                        help="also reject in-memory mutations after source pinning")
    args = parser.parse_args()
    try:
        report = check(args.source, args.negative_controls)
        text = json.dumps(report, sort_keys=True, indent=2) + "\n"
        if args.report:
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(text, encoding="utf-8")
            print(f"Falcon source match at {REVISION}: {len(report['public_paths'])} paths, "
                  f"{report['common_operations']} arithmetic nodes, {N} outputs")
        else:
            sys.stdout.write(text)
    except (OSError, KeyError, ValueError, TypeError) as exc:
        print(f"Falcon source mismatch: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
