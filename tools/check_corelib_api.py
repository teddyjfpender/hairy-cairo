"""Inventory expanded corelib declarations and optional differential adapter checks.

python3 -I tools/check_corelib_api.py HC_SYNTAX --freeze NEW.json --report REPORT.json
python3 -I tools/check_corelib_api.py HC_SYNTAX --check REVIEWED.json
Add --hs HC_HS --rust HC --oracle ORACLE_222 --legacy-oracle ORACLE_219 to run
the linked examples on both versions. No network, implicit builds or test discovery.

One identity denotes a declaration, even when reached via several public paths.
Reexports have their own records. Private implementations remain candidates for
trait search, not public names. An untested API is neither supported nor rejected
by this report. A match covers only the linked concrete calls and examples.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from dataclasses import asdict
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, UPSTREAM_VERSION, sha256_file  # noqa: E402
import check_bytearrays as examples  # noqa: E402
from fetch_corelib import RELEASES, verify_tree  # noqa: E402

SCHEMA = "hc-corelib-api-v1"
MODES = ("metered", "unmetered")

# Bind concrete cases to fully qualified declaration IDs. No method-name
# heuristics. A trait example only exercises one particular instance.
ADAPTERS = {
    "word_boundaries": {
        "core::byte_array::ByteArrayTrait::append_word_rev": "trait-method",
        "core::byte_array::ByteArrayImpl::append_word_rev": "impl-method",
        "core::byte_array::ByteArraySerde::serialize": "impl-method",
    },
    "iter_exhaustion": {
        "core::iter::traits::collect::IntoIterator::into_iter": "trait-method",
        "core::iter::traits::iterator::Iterator::next": "trait-method",
        "core::byte_array::ByteArrayIntoIterator::into_iter": "impl-method",
        "core::byte_array::ByteArrayIterator::next": "impl-method",
    },
    "collect_trait": {
        "core::iter::traits::collect::FromIterator::from_iter": "trait-method",
        "core::byte_array::ByteArrayFromIterator::from_iter": "impl-method",
    },
    "dict_default": {
        "core::dict::Felt252DictDefault": "impl",
        "core::dict::Felt252DictDefault::default": "impl-method",
    },
}


def fixtures(target):
    for case in examples.cases():
        if case.name in ADAPTERS:
            yield case, ADAPTERS[case.name], None
    ctor = """
        use core::dict::Felt252Dict;
        fn make<T, +Felt252DictValue<T>>() -> Felt252Dict<T> { Default::default() }
        fn main() -> (u32, u32) {
            let mut d = make::<u32>();
            let old = d.get(3);
            d.insert(3, 17);
            (old, d.get(3))
        }
    """
    yield examples.Case("dict_default", ctor, (examples.Sample((0, 17)),)), ADAPTERS["dict_default"], None
    # The concrete instantiation is legal in both releases. The earlier
    # Default implementation also permits the unbounded generic body.
    free = examples.Case("dict_unbounded", ctor.replace(", +Felt252DictValue<T>", ""), (examples.Sample((0, 17)),))
    view = examples.Case("span_view", "fn main()->u32 {array![1_u32].span().span().len()}", (examples.Sample((1,)),))
    if target == UPSTREAM_VERSION:
        yield free, {}, ("E2311", "Felt252DictValue")
        yield view, {"core::array::SpanToSpan": "impl", "core::array::SpanToSpan::span": "impl-method"}, None
    else:
        yield free, ADAPTERS["dict_default"], None
        yield view, {}, ("E0002", "E0002")


def digest(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def unique_keys(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key}")
        obj[key] = value
    return obj


def read_surface(driver, target, src, mode):
    metered = mode == "metered"
    flags = [] if metered else ["--no-gas"]
    command = [driver, "--target-cairo", target, "--corelib-api", *flags]
    data = subprocess.check_output(command, env=dict(os.environ, HC_CORELIB=str(src)), timeout=90)
    tree = json.loads(data, object_pairs_hook=unique_keys)
    if tree["target"] != target or tree["metered"] is not metered:
        raise ValueError(f"syntax driver returned wrong configuration for {target} {mode}")
    return inventory(tree["definitions"], tree["imports"])


def inventory(definitions, imports):
    # Traverse *resolved* public edges from the crate root. In particular a
    # pub use may expose a trait in a private module along with its members.
    rows, children = {}, defaultdict(list)
    for item in [*definitions, *imports]:
        path, kind = item["path"], item["kind"]
        if (not path.startswith("core::") or not item["signature"] or type(item["public"]) is not bool
                or not kind or kind in ("use", "inline-macro")):
            raise ValueError(f"invalid declaration {path!r} ({kind})")
        key = path if kind != "glob" else path + "=" + item["signature"]
        if key in rows:
            raise ValueError(f"duplicate declaration {key}")
        rows[key] = item
        children[path.rpartition("::")[0]].append(key)
    pending = deque(["core"])
    reached = set()
    while pending:
        key = pending.popleft()
        if key in reached:
            continue
        reached.add(key)
        for child in children[key]:
            if rows[child]["public"]:
                pending.append(child)
        if key in rows:
            item = rows[key]
            if item["kind"] in ("reexport", "glob") and item["target"] in rows:
                pending.append(item["target"])
    result = {}
    for key, item in rows.items():
        parent = item["path"].rpartition("::")[0]
        if key in reached:
            exposure = "exported"
        elif item["kind"] == "impl" or rows.get(parent, {}).get("kind") == "impl":
            exposure = "implicit-impl-candidate"
        elif item["public"]:
            # Includes public declarations in private modules and entries
            # whose public path has not been resolved. Never silently discard.
            exposure = "no-public-path-confirmed"
        else:
            continue
        result[key] = dict(item, exposure=exposure)
    return result


def example_bindings(target):
    linked = {}
    for source, expected, reject in fixtures(target):
        if source.name in linked or not source.samples:
            raise ValueError(f"duplicate adapter or missing VM sample: {source.name}")
        linked[source.name] = {"case_sha256": digest(asdict(source)), "declarations": expected,
                               "expect_rejection": list(reject) if reject else None}
    if ADAPTERS.keys() - linked.keys():
        raise ValueError("missing differential example")
    return linked


def reject_example(flags, folder, case, mode, diagnostic):
    here = folder / case.name / mode
    here.mkdir(parents=True)
    source = here / "program.cairo"
    source.write_text(case.source, encoding="utf-8")
    env = dict(os.environ, HC_CORELIB=str(flags.corelib))
    args = [] if mode == "metered" else ["--no-gas"]
    code, native_reason = diagnostic
    examples.invoke(flags.oracle, "compile", source, "-o", here / "stock.json", *args,
                    env=env, reject=True, error=code)
    native = dict(env, HC_HS=str(flags.hs.absolute()), HC_ORACLE=str(here / "no-oracle"))
    for indexed in (True, False):
        if not indexed:
            native.pop("HC_CORELIB")
        for compiler in (flags.hs, flags.rust):
            output = here / "native.json"
            error = examples.invoke(compiler, "compile-cairo", source, "-o", output, "--frontend", "native",
                                    "--target-cairo", flags.target_cairo, *args, env=native, native=True, reject=True)
            if output.exists() or native_reason.encode() not in error:
                raise ValueError(f"{case.name} {mode} wrong native refusal: {error[:240]!r}")
    return {"reference_rejection": code, "native_refusals": 4}


def run_examples(options, target, src, cases):
    oracle = options.oracle if target == UPSTREAM_VERSION else options.legacy_oracle
    version = subprocess.check_output([oracle, "version"], timeout=15).decode().strip()
    if version != "cairo-lang " + target:
        raise ValueError(f"wrong oracle for {target}: {version!r}")
    flags = argparse.Namespace(oracle=oracle, hs=options.hs, rust=options.rust,
                               target_cairo=target, corelib=src)
    evidence = {
        "tools": {name: sha256_file(getattr(flags, name)) for name in ("oracle", "hs", "rust")},
        "harness_sha256": sha256_file(Path(examples.__file__)),
        "cases": {},
    }
    # Share the existing strict comparisons. They check native Sierra equality
    # in both CLIs and both corelib paths, independent stock backend replay,
    # VM outcomes and metered metadata. Fail without issuing a match on errors.
    with tempfile.TemporaryDirectory(prefix="hc-api-") as folder:
        for case, _, diagnostic in fixtures(target):
            results = {}
            for mode in MODES:
                if diagnostic:
                    results[mode] = reject_example(flags, Path(folder), case, mode, diagnostic)
                    continue
                counts = examples.check(flags, Path(folder), case, mode == "metered")
                if counts["samples"] != len(case.samples) or any(
                    counts[compiler + "/accepted"] != 1
                    for compiler in ("hs-indexed", "hs-builtin", "rust-indexed", "rust-builtin")
                ):
                    raise ValueError(f"incomplete {target} {case.name} {mode} evidence")
                results[mode] = dict(counts)
            evidence["cases"][case.name] = results
    if set(evidence["cases"]) != set(cases):
        raise ValueError(f"{target} missing adapter results")
    return evidence


def audit(options, target, src, bindings):
    release = RELEASES[target]
    if src.name != "src" or not src.is_dir():
        raise ValueError(f"expected pinned corelib/src for {target}, got {src}")
    verify_tree(src.parent, release)
    modes = {}
    for mode in MODES:
        rows = read_surface(options.syntax, target, src, mode)
        for binding in bindings.values():
            for key, expected in binding["declarations"].items():
                if rows.get(key, {}).get("kind") != expected:
                    raise ValueError(f"{target} {mode} missing {expected} declaration {key}")
        modes[mode] = rows
    by_id = {}
    for key in sorted(set.union(*(set(rows) for rows in modes.values()))):
        entries = {mode: rows[key] for mode, rows in modes.items() if key in rows}
        if len(entries) == 2 and entries["metered"] == entries["unmetered"]:
            entries = {"both": entries["metered"]}
        by_id[key] = entries
    # Freeze identities, signatures, visibility, alias targets, mode membership
    # and the checked example bindings independently of whether tests ran today.
    pins = {key: digest(entries) for key, entries in by_id.items()}
    frozen = {"tree_sha256": release.tree_sha256, "declarations": pins}
    evidence = run_examples(options, target, src, bindings) if options.hs else None
    checked = {}
    if evidence:
        for name in evidence["cases"]:
            for key in bindings[name]["declarations"]:
                checked.setdefault(key, []).append(name)
    stats = {}
    for mode, rows in modes.items():
        stats[mode] = {
            "by_kind": dict(Counter(row["kind"] for row in rows.values())),
            "by_exposure": dict(Counter(row["exposure"] for row in rows.values())),
            "unresolved_exports": sorted(k for k, r in rows.items()
                                         if r["kind"] in ("glob", "reexport") and not r["target"]),
        }
    print(f"{target} {len(by_id)} entries across both gas modes, "
          f"{len(checked)} linked to verified examples, {len(by_id) - len(checked)} untested")
    report = {
        "tree_sha256": release.tree_sha256, "summary": stats, "evidence": evidence,
        "declarations": {k: {"surface": v, "examples": checked.get(k, []),
                             "status": "example-match" if k in checked else "untested"}
                         for k, v in by_id.items()},
    }
    return frozen, report


def delta(before, after):
    return {"removed": sorted(before.keys() - after.keys()),
            "added": sorted(after.keys() - before.keys()),
            "changed": sorted(k for k in before.keys() & after.keys() if before[k] != after[k])}


def check_freeze(path, frozen):
    expected = json.loads(path.read_bytes(), object_pairs_hook=unique_keys)
    if expected == frozen:
        return
    for target, release in frozen["targets"].items():
        previous = expected["targets"].get(target, {}).get("declarations", {})
        for change, keys in delta(previous, release["declarations"]).items():
            if keys:
                print(target, change, len(keys), *keys[:15], file=sys.stderr)
    raise ValueError(f"corelib surface, pins or example bindings changed against {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("syntax", type=Path, help="hc-syntax executable")
    parser.add_argument("--corelib", type=Path, default=RELEASES[UPSTREAM_VERSION].target / "corelib/src")
    parser.add_argument("--legacy-corelib", type=Path, default=RELEASES[LEGACY_VERSION].target / "corelib/src")
    parser.add_argument("--report", type=Path, help="full JSON report, including target delta")
    pin = parser.add_mutually_exclusive_group()
    pin.add_argument("--freeze", type=Path, help="write a new manifest for review (never overwrite)")
    pin.add_argument("--check", type=Path, help="require exact equality to reviewed manifest")
    for option in ("hs", "rust", "oracle", "legacy-oracle"):
        parser.add_argument("--" + option, type=Path)
    args = parser.parse_args()
    tools = (args.hs, args.rust, args.oracle, args.legacy_oracle)
    if any(tools) and not all(tools):
        parser.error("adapter checks require --hs, --rust, --oracle and --legacy-oracle")
    try:
        if args.report and any(path and path.resolve() == args.report.resolve() for path in (args.check, args.freeze)):
            raise ValueError("report and manifest paths must differ")
        bindings = {target: example_bindings(target) for target in (LEGACY_VERSION, UPSTREAM_VERSION)}
        frozen = {"schema": SCHEMA, "bindings": bindings, "targets": {}}
        report = {"schema": SCHEMA, "bindings": bindings, "syntax_sha256": sha256_file(args.syntax), "targets": {}}
        for target, src in [(LEGACY_VERSION, args.legacy_corelib), (UPSTREAM_VERSION, args.corelib)]:
            frozen["targets"][target], report["targets"][target] = audit(args, target, src.absolute(), bindings[target])
        changes = delta(*(frozen["targets"][v]["declarations"] for v in (LEGACY_VERSION, UPSTREAM_VERSION)))
        report["legacy_to_current"] = changes
        print("Legacy to current", ", ".join(f"{len(names)} {change}" for change, names in changes.items()))
        if args.report:
            with args.report.open("x", encoding="utf-8") as output:
                json.dump(report, output, sort_keys=True, separators=(",", ":"))
                output.write("\n")
        if args.check:
            check_freeze(args.check, frozen)
        if args.freeze:
            with args.freeze.open("x", encoding="utf-8") as output:
                json.dump(frozen, output, sort_keys=True, indent=2)
                output.write("\n")
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"corelib API check failed: {exc}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
