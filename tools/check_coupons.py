"""Check feature-gated Cairo coupons via both native CLIs and the pinned compiler.

python3 -I tools/check_coupons.py HC_ORACLE HC_HS HC [--target-cairo 2.19.6]

Use an oracle and corelib for the selected release. Rust's native front end
invokes hc-hs. The two backends independently lower the same native Sierra.
Each successful case must also run under the stock Cairo VM. The gas probe
observes the cost of the function before and after refunding the second ticket.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import textwrap

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra import INITIAL_GAS, casm  # noqa: E402


@dataclass(frozen=True)
class Case:
    body: str
    values: tuple[int, ...] = ()
    # Counts of invoked coupon_buy, coupon_refund and coupon_call, respectively.
    counts: tuple[int, int, int] = (1, 0, 1)
    targets: int = 1
    error: str | None = None
    enabled: bool = True
    status: str = "success"
    scarb: bool = False


INC = "#[inline(never)]\nfn inc(x: felt252) -> felt252 { x + 1 }\n"
IDENTITY = "fn identity<T>(x: T) -> T nopanic { x }\n"
WITNESSES = """
    trait Identity<T> { fn id(self: T) -> T; }
    impl NumId of Identity<u32> { fn id(self: u32) -> u32 { self } }
    impl Inc of Identity<u32> { fn id(self: u32) -> u32 { self + 1 } }
    fn invoke<T, impl I: Identity<T>>(x: T) -> T { I::id(x) }
"""
CASES = {
    "purchase": Case(INC + """
        fn main() -> felt252 {
            let unused: inc::Coupon = coupon_buy();
            coupon_refund(unused);
            let ticket: inc::Coupon = coupon_buy();
            inc(41, __coupon__: ticket)
        }
    """, (42,), (2, 1, 1)),
    "branch": Case(INC + """
        #[inline(never)]
        fn choose(use_it: bool) -> felt252 {
            let ticket: inc::Coupon = coupon_buy();
            if use_it { inc(9, __coupon__: ticket) } else { coupon_refund(ticket); 0 }
        }
        fn main() -> (felt252, felt252) { (choose(false), choose(true)) }
    """, (0, 10), (1, 1, 1)),
    "gas": Case("""
        use core::testing::get_unspent_gas;
        #[inline(never)]
        fn twice(x: felt252) -> felt252 { x + x }
        fn main() -> (u128, u128, u128, felt252) {
            let before = get_unspent_gas();
            let ticket: twice::Coupon = coupon_buy();
            let extra: twice::Coupon = coupon_buy();
            let middle = get_unspent_gas();
            coupon_refund(extra);
            let after = get_unspent_gas();
            (before, middle, after, twice(7, __coupon__: ticket))
        }
    """, (INITIAL_GAS, INITIAL_GAS - 200, INITIAL_GAS - 100, 14), (2, 1, 1)),
    "infer": Case("""
        fn second<S, T>(x: T) -> T { x }
        fn main() -> u16 {
            let ticket: second::<u8, u16>::Coupon = coupon_buy();
            second(9, __coupon__: ticket)
        }
    """, (9,)),
    "instantiations": Case(IDENTITY + """
        fn main() -> (u8, u32) {
            let first: identity::<u8>::Coupon = coupon_buy();
            let second: identity::<u32>::Coupon = coupon_buy();
            (identity(6, __coupon__: first), identity(8, __coupon__: second))
        }
    """, (6, 8), (2, 0, 2), targets=2),
    "witnesses": Case(WITNESSES + """
        fn main() -> (u32, u32) {
            let first: invoke::<u32, NumId>::Coupon = coupon_buy();
            let a = invoke::<u32, NumId>(7, __coupon__: first);
            let second: invoke::<u32, Inc>::Coupon = coupon_buy();
            (a, invoke::<u32, Inc>(7, __coupon__: second))
        }
    """, (7, 8), (2, 0, 2), targets=2),
    "import": Case("""
        mod library {
            pub fn add<const N: felt252>(x: felt252) -> felt252 { x + N }
        }
        use library::add as increment;
        type Token = increment::<3>::Coupon;
        struct Request { x: felt252, ticket: Token }
        fn main() -> felt252 {
            let req = Request { x: 39, ticket: coupon_buy() };
            let Request { x, ticket } = req;
            library::add::<3>(x, __coupon__: ticket)
        }
    """, (42,), scarb=True),
    "nested": Case("""
        fn marker<T>() -> felt252 nopanic { 12 }
        struct Envelope<T> { value: T, ticket: marker::<T>::Coupon }
        fn main() -> felt252 {
            let inner: Envelope<u8> = Envelope { value: 9, ticket: coupon_buy() };
            let outer: Envelope<Envelope<u8>> = Envelope { value: inner, ticket: coupon_buy() };
            let Envelope { value: payload, ticket: first } = outer;
            let Envelope { value, ticket: second } = payload;
            let a = marker::<Envelope<u8>>(__coupon__: first);
            let b = marker::<u8>(__coupon__: second);
            a + b + value.into()
        }
    """, (33,), (2, 0, 2), targets=2),
    "refund_only": Case(IDENTITY + """
        type Token = identity::<u8>::Coupon;
        #[inline(never)]
        fn issue() -> Token { coupon_buy() }
        fn main() -> felt252 { coupon_refund(issue()); 13 }
    """, (13,), (1, 1, 0)),
    "reference": Case("""
        fn bump(ref x: felt252) { x += 2; }
        fn main() -> felt252 {
            let mut value = 40;
            let ticket: bump::Coupon = coupon_buy();
            bump(ref value, __coupon__: ticket);
            value
        }
    """, (42,)),
    "panic": Case("""
        fn checked_plus(x: u8) -> u8 { x + 1 }
        fn main() -> u8 {
            let ticket: checked_plus::Coupon = coupon_buy();
            checked_plus(255, __coupon__: ticket)
        }
    """, (int.from_bytes(b"u8_add Overflow", "big"),), status="panic"),
    # corelib/src/test/coupon_test.cairo includes this prepaid recursive edge.
    "recursive": Case("""
        #[feature("corelib-internal-use")]
        fn arr_sum(arr: Array<(u128, arr_sum::Coupon)>) -> u128 nopanic {
            match arr.pop_front_consume() {
                Some((rem, (elm, ticket))) =>
                    core::integer::u128_wrapping_add(elm, arr_sum(rem, __coupon__: ticket)),
                None => 0,
            }
        }
        fn main() -> u128 {
            let mut arr: Array<(u128, arr_sum::Coupon)> = array![];
            arr.append((3, coupon_buy()));
            arr.append((4, coupon_buy()));
            arr.append((5, coupon_buy()));
            arr_sum(arr)
        }
    """, (12,), (3, 0, 1)),
    # Purchasing inside the recursive function creates a cost dependency
    # again, although the following call itself uses a ticket.
    "self_purchase": Case("""
        #[inline(never)]
        fn count(x: felt252) -> felt252 {
            if x == 0 {
                0
            } else {
                let next = x - 1;
                let ticket: count::Coupon = coupon_buy();
                1 + count(next, __coupon__: ticket)
            }
        }
        fn main() -> felt252 { count(4) }
    """, (4,)),
    "disabled": Case(INC + """
        fn main() -> felt252 {
            let ticket: inc::Coupon = coupon_buy();
            inc(41, __coupon__: ticket)
        }
    """, error="E2167", enabled=False),
    "disabled_argument": Case(INC + """
        fn main() -> felt252 { inc(41, __coupon__: 1) }
    """, error="E2030", enabled=False, scarb=True),
    "wrong_function": Case(INC + """
        fn other(x: felt252) -> felt252 { x }
        fn main() -> felt252 {
            let ticket: other::Coupon = coupon_buy();
            inc(41, __coupon__: ticket)
        }
    """, error="E2041"),
    "wrong_instantiation": Case(IDENTITY + """
        fn main() -> u8 {
            let ticket: identity::<u32>::Coupon = coupon_buy();
            identity::<u8>(9, __coupon__: ticket)
        }
    """, error="E2041"),
    "wrong_witness": Case(WITNESSES + """
        fn main() -> u32 {
            let ticket: invoke::<u32, NumId>::Coupon = coupon_buy();
            invoke::<u32, Inc>(7, __coupon__: ticket)
        }
    """, error="E2041"),
    "modifier": Case(INC + """
        fn main() -> felt252 {
            let ticket: inc::Coupon = coupon_buy();
            inc(41, mut __coupon__: ticket)
        }
    """, error="E2166"),
    "reuse": Case(INC + """
        fn main() -> felt252 {
            let ticket: inc::Coupon = coupon_buy();
            coupon_refund(ticket);
            inc(41, __coupon__: ticket)
        }
    """, error="E3001"),
    "unused": Case(INC + """
        fn main() -> felt252 {
            let _unused: inc::Coupon = coupon_buy();
            41
        }
    """, error="E3002"),
    "branch_unused": Case(INC + """
        fn choose(use_it: bool) -> felt252 {
            let ticket: inc::Coupon = coupon_buy();
            if use_it { inc(9, __coupon__: ticket) } else { 0 }
        }
        fn main() -> felt252 { choose(false) }
    """, error="E3002"),
    "zero_size": Case(INC + """
        fn bad(arr: Array<inc::Coupon>) -> Array<inc::Coupon> { arr }
        fn main() -> felt252 { 3 }
    """, error="E2053"),
    "extern": Case("""
        type Ticket = coupon_buy::<felt252>::Coupon;
        fn main() -> felt252 { 41 }
    """, error="E2165"),
    "ambiguous": Case(IDENTITY + """
        type Ticket = identity::Coupon;
        fn main() -> felt252 { 41 }
    """, error="E2314"),
}


def materialize(directory: Path, case: Case, target: str) -> None:
    src = directory / "src"
    src.mkdir(parents=True)
    features = textwrap.dedent(f"""\
        [crate_roots]
        meter = "src"
        [config.global]
        edition = "2024_07"
        [config.global.experimental_features]
        negative_impls = false
        associated_item_constraints = false
        coupons = {str(case.enabled).lower()}
        user_defined_inline_macros = false
        repr_ptrs = false
    """)
    (directory / "cairo_project.toml").write_text(features, encoding="utf-8")
    if case.scarb:
        manifest = ('[package]\nname = "meter"\nversion = "0.1.0"\nedition = "2024_07"\n'
                    + ('experimental-features = ["coupons"]\n' if case.enabled else ""))
        (directory / "Scarb.toml").write_text(manifest, encoding="utf-8")
    allow = "#[allow(extern_outside_corelib)]\n" if target == "2.22.0" else ""
    source = (f"{allow}extern fn coupon_buy<T>() -> T nopanic;\n"
              f"{allow}extern fn coupon_refund<T>(c: T) nopanic;\n" + textwrap.dedent(case.body))
    (src / "lib.cairo").write_text(source, encoding="utf-8")


def invoke(*args: str | Path, env: dict[str, str], error: str | None = None) -> bytes:
    proc = subprocess.run(args, env=env, capture_output=True, timeout=90)
    diagnostics = proc.stderr.decode("utf-8", errors="replace")
    if error is None:
        if proc.returncode == 0:
            return proc.stdout
    elif proc.returncode == 1:
        if args[1] == "compile-cairo":
            if re.search(r"FE-SEM-[1-9]", diagnostics) and error in diagnostics:
                return proc.stderr
        elif f"error[{error}]" in diagnostics:
            return proc.stderr
    wanted = "success" if error is None else error
    source = f" {Path(args[2]).name}" if len(args) >= 3 else ""
    raise ValueError(f"{Path(args[0]).name} {args[1]}{source} expected {wanted}, got exit "
                     f"{proc.returncode} {' '.join(diagnostics.splitlines()[:6])}")


def check_invocations(doc: dict, case: Case, name: str, mode: str) -> None:
    """Use actual invoked declarations. Debug text and declaration order are immaterial."""
    tickets = {}
    functions = {fn["id"]["id"] for fn in doc["funcs"]}
    for decl in doc["type_declarations"]:
        long = decl["long_id"]
        if long["generic_id"] != "Coupon":
            continue
        [value] = long["generic_args"]
        target = value["UserFunc"]["id"]
        if target not in functions or decl["declared_type_info"] != {
            "storable": True, "droppable": True, "duplicatable": False, "zero_sized": True
        }:
            raise ValueError("invalid Coupon type or missing function")
        tickets[decl["id"]["id"]] = target
    declarations = {d["id"]["id"]: d["long_id"] for d in doc["libfunc_declarations"]}
    operations = Counter()
    bought, spent = Counter(), Counter()
    for statement in doc["statements"]:
        if "Invocation" not in statement:
            continue
        call = statement["Invocation"]
        long = declarations[call["libfunc_id"]["id"]]
        op, args = long["generic_id"], long["generic_args"]
        operations[op] += 1
        if op in {"coupon_buy", "coupon_refund"}:
            target = tickets[args[0]["Type"]["id"]]
            (bought if op == "coupon_buy" else spent)[target] += 1
        if op == "coupon_call":
            spent[args[0]["UserFunc"]["id"]] += 1
        if op == "dup" and args[0]["Type"]["id"] in tickets:
            raise ValueError("duplicated linear coupon")
    counts = tuple(operations[n] for n in ("coupon_buy", "coupon_refund", "coupon_call"))
    if counts != case.counts:
        raise ValueError(f"unexpected purchase/refund/call counts {counts} != {case.counts}")
    if len(set(tickets.values())) != case.targets or set(bought) != set(spent):
        raise ValueError("coupon operations and function identities disagree")
    # In a branch the two uses are mutually exclusive. In recursion a
    # single static call consumes multiple dynamically purchased tickets.
    if name not in {"recursive", "branch"} and bought != spent:
        raise ValueError("coupon use and purchase counts disagree by function")
    if name in {"recursive", "self_purchase"}:
        paid = operations["withdraw_gas"] + operations["withdraw_gas_all"]
        expected = name == "self_purchase" and mode == "metered"
        if bool(paid) != expected:
            raise ValueError(f"unexpected number of withdrawals on a cost cycle: {paid}")


def check_vm(oracle: Path, out: Path, env: dict[str, str], flags: list[str], case: Case) -> None:
    result = json.loads(invoke(oracle, "run", out, *flags, env=env))
    outcome = (result["status"], tuple(map(int, result["values"])))
    if outcome != (case.status, case.values):
        raise ValueError(f"{out.name} unexpected VM result {outcome}, expected {(case.status, case.values)}")


def evaluate(args: argparse.Namespace, directory: Path, name: str, case: Case, mode: str) -> None:
    materialize(directory, case, args.target_cairo)
    flags = [] if mode == "metered" else ["--no-gas"]
    env = dict(os.environ, HC_CORELIB=str(args.corelib))
    native = dict(env, HC_HS=str(args.hs.absolute()), HC_ORACLE=str(directory / "absent"))
    native.pop("HC_SCARB_METADATA", None)
    base = directory / "stock.sierra.json"
    invoke(args.oracle, "compile", directory, "-o", base, *flags, env=env, error=case.error)
    if not case.error:
        # Distinguish failure to lower the reference compiler's own Sierra
        # from disagreement on the independently generated program.
        invoke(args.oracle, "casm", base, "-o", directory / "stock.casm.json", *flags, env=env)
        check_invocations(json.loads(base.read_bytes()), case, name, mode)
        check_vm(args.oracle, base, env, flags, case)

    # Both native CLIs and both corelib-index settings use this same source.
    # Identical Sierra lets us reuse the VM execution and stock backend replay.
    first = None
    stock_casm = directory / "expected.casm.json"
    stock_meta = directory / "expected.gas.json"
    settings = ["builtin", "indexed"] if args.index == "both" else [args.index]
    source = directory / "Scarb.toml" if case.scarb else directory
    for setting in settings:
        if setting == "builtin":
            native.pop("HC_CORELIB", None)
        else:
            native["HC_CORELIB"] = str(args.corelib)
        for language, compiler in [("haskell", args.hs), ("rust", args.rust)]:
            label = f"{setting}-{language}"
            out = directory / f"{label}.sierra.json"
            assembly = directory / f"{label}.casm.json"
            meta = directory / f"{label}.gas.json"
            extra = [] if flags else ["--gas-meta", meta]
            invoke(compiler, "compile-cairo", source, "-o", out, "--frontend", "native",
                   "--target-cairo", args.target_cairo, "--casm", assembly, *flags, *extra,
                   env=native, error=case.error)
            if case.error:
                if any(p.exists() for p in (out, assembly, meta)):
                    raise ValueError(f"{label} published an artifact after an error")
                continue
            if first is None:
                first = out.read_bytes()
                check_invocations(json.loads(first), case, name, mode)
                check_vm(args.oracle, out, env, flags, case)
                invoke(args.oracle, "casm", out, "-o", stock_casm, *flags, env=env)
                if not flags:
                    invoke(args.oracle, "gas-meta", out, "-o", stock_meta, env=env)
            elif out.read_bytes() != first:
                raise ValueError(f"{label} native Sierra differs across compilers or corelib settings")
            if casm(assembly) != casm(stock_casm):
                raise ValueError(f"{label} CASM differs from stock replay of the same Sierra")
            if not flags and meta.read_bytes() != stock_meta.read_bytes():
                raise ValueError(f"{label} gas metadata differs from stock replay of the same Sierra")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("hs", type=Path)
    parser.add_argument("rust", type=Path)
    parser.add_argument("--target-cairo", choices=("2.22.0", "2.19.6"), default="2.22.0")
    parser.add_argument("--corelib", type=Path)
    parser.add_argument("--only", action="append", choices=sorted(CASES), help="run only this case")
    parser.add_argument("--index", choices=("builtin", "indexed", "both"), default="both")
    parser.add_argument("--mode", choices=("metered", "unmetered", "both"), default="both")
    args = parser.parse_args()
    if args.corelib is None:
        cache = Path.home() / ".cache/hairy-cairo" / f"cairo-{args.target_cairo}" / "corelib/src"
        args.corelib = Path(os.environ.get("HC_CORELIB", cache))
    if not (args.corelib / "lib.cairo").is_file():
        parser.error("--corelib must name the pinned corelib/src directory")
    version = invoke(args.oracle, "version", env=dict(os.environ)).decode().strip()
    if version != f"cairo-lang {args.target_cairo}":
        parser.error(f"oracle reports {version}, expected cairo-lang {args.target_cairo}")
    modes = ["metered", "unmetered"] if args.mode == "both" else [args.mode]
    errors = []
    total = 0
    with tempfile.TemporaryDirectory(prefix="hc-coupons-") as tmp:
        for name, case in CASES.items():
            if args.only and name not in args.only:
                continue
            for mode in modes:
                # get_unspent_gas requires a cost schedule.
                if name == "gas" and mode == "unmetered":
                    continue
                total += 1
                try:
                    evaluate(args, Path(tmp) / mode / name, name, case, mode)
                except (KeyError, OSError, subprocess.TimeoutExpired, ValueError) as exc:
                    errors.append(f"{name} {mode}: {str(exc).replace(tmp, '$WORK')}")
    if not total:
        parser.error("no applicable cases")
    for err in errors:
        print(err, file=sys.stderr)
    print(f"coupon projects, Cairo {args.target_cairo}, {args.index} corelib, {args.mode}: "
          f"{total - len(errors)}/{total} matched across stock, native Haskell and Rust")
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
