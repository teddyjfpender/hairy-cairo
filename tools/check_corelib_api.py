"""Inventory expanded corelib declarations and optional differential adapter checks.

python3 -I tools/check_corelib_api.py HC_SYNTAX --freeze NEW.json --report REPORT.json
python3 -I tools/check_corelib_api.py HC_SYNTAX --check REVIEWED.json
Add --hs HC_HS --rust HC --oracle ORACLE_222 to run the linked examples on the
Cairo 2.22.0 release. The release manifest pins 2.22.0 only. --legacy also
audits the legacy 2.19.6 corelib against its own manifest (--legacy-check or
--legacy-freeze) and, with adapter tools, needs --legacy-oracle ORACLE_219
(make legacy-2.19.6, not the gate). No network, implicit builds or test discovery.
For a focused diagnostic run, add --only NAME (repeatable) without a pin flag.

One identity denotes a declaration, even when reached via several public paths.
Reexports have their own records. Private implementations remain candidates for
trait search, not public names. An untested API is neither supported nor rejected
by this report. A match covers only the linked concrete calls and examples.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, UPSTREAM_VERSION, sha256_file  # noqa: E402
import check_bytearrays as examples  # noqa: E402
from _corelib_api_examples import fixtures  # noqa: E402
from fetch_corelib import RELEASES, verify_tree  # noqa: E402

SCHEMA = "hc-corelib-api-v1"
MODES = ("metered", "unmetered")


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
        if (source.name in linked or not expected or not source.name or Path(source.name).is_absolute()
                or ".." in Path(source.name).parts or bool(source.samples) == bool(reject)):
            raise ValueError(f"duplicate or malformed adapter, samples or refusal: {source.name}")
        linked[source.name] = {"case_sha256": digest(asdict(source)), "declarations": expected,
                               "expect_rejection": list(reject) if reject else None}
    if not linked:
        raise ValueError("empty adapter inventory")
    return linked


def check_binding(rows, binding, label):
    """Check owner and trait as well as the concrete member's path and kind."""
    keys = binding["declarations"]
    for key, expected in keys.items():
        if rows.get(key, {}).get("kind") != expected:
            raise ValueError(f"{label} missing {expected} declaration {key}")
        if expected not in ("impl-method", "impl-type"):
            continue
        owner, _, name = key.rpartition("::")
        target = rows[owner]["target"]
        trait_kind = "trait-method" if expected == "impl-method" else "associated-type"
        if (keys.get(owner) != "impl" or keys.get(target) != "trait"
                or keys.get(target + "::" + name) != trait_kind):
            raise ValueError(f"{label} {key} must also bind {owner} and {target}::{name}")


def reject_example(flags, folder, case, mode, diagnostic):
    here = folder / case.name / mode
    here.mkdir(parents=True)
    source = file = here / "program.cairo"
    if isinstance(case, examples.ProjectCase):
        source = here / "workspace"
        file = source / "src/lib.cairo"
        file.parent.mkdir(parents=True)
        (source / "cairo_project.toml").write_text(
            f'[crate_roots]\nprogram = "src"\n[config.global]\nedition = "{case.edition}"\n',
            encoding="utf-8")
    file.write_text(textwrap.dedent(case.source).strip() + "\n", encoding="utf-8")
    env = dict(os.environ, HC_CORELIB=str(flags.corelib))
    args = [] if mode == "metered" else ["--no-gas"]
    code, native_reason = diagnostic
    examples.invoke(flags.oracle, "compile", source, "-o", here / "stock.json", *args,
                    env=env, reject=True, error=code)
    if (here / "stock.json").exists():
        raise ValueError(f"{case.name} {mode} upstream emitted Sierra for invalid input")
    native = dict(env, HC_HS=str(flags.hs.absolute()), HC_ORACLE=str(here / "no-oracle"))
    for indexed in (True, False):
        if not indexed:
            native.pop("HC_CORELIB")
        for compiler in (flags.hs, flags.rust):
            output = here / "native.json"
            error = examples.invoke(compiler, "compile-cairo", source, "-o", output, "--frontend", "native",
                                    "--target-cairo", flags.target_cairo, *args, env=native, native=True, reject=True)
            if output.exists() or b"FE-SEM-1" not in error or native_reason.encode() not in error:
                raise ValueError(f"{case.name} {mode} wrong native refusal: {error[:240]!r}")
    return {"reference_rejection": code, "native_reason": native_reason, "native_refusals": 4}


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
        "runner_sha256": sha256_file(Path(__file__)),
        "cases": {},
    }
    # Share the existing strict comparisons. They check native Sierra equality
    # in both CLIs and both corelib paths, independent stock backend replay,
    # VM outcomes and metered metadata. Fail without issuing a match on errors.
    selected = {name for name in cases if not options.only or any(token in name for token in options.only)}
    if not selected:
        raise ValueError(f"{target} no adapter matches --only")
    attempted = set()
    with tempfile.TemporaryDirectory(prefix="hc-api-") as folder, ThreadPoolExecutor(options.jobs) as pool:
        pending, sample_counts = {}, {}
        for case, keys, diagnostic in fixtures(target):
            if case.name not in selected:
                continue
            binding = cases[case.name]
            if (case.name in attempted or digest(asdict(case)) != binding["case_sha256"]
                    or keys != binding["declarations"] or list(diagnostic or ()) != (binding["expect_rejection"] or [])):
                raise ValueError(f"{target} changed example definition for {case.name}")
            attempted.add(case.name)
            sample_counts[case.name] = len(case.samples)
            for mode in MODES:
                if diagnostic:
                    job = pool.submit(reject_example, flags, Path(folder), case, mode, diagnostic)
                else:
                    job = pool.submit(examples.check, flags, Path(folder), case, mode == "metered")
                pending.setdefault(case.name, []).append((mode, job))
        for name, tasks in pending.items():
            results = {}
            for mode, job in tasks:
                try:
                    if cases[name]["expect_rejection"]:
                        results[mode] = job.result()
                        continue
                    counts = job.result()
                    if counts["samples"] != sample_counts[name] or any(
                        counts[compiler + "/accepted"] != 1 or counts[compiler + "/metadata"] != int(mode == "metered")
                        for compiler in ("hs-indexed", "hs-builtin", "rust-indexed", "rust-builtin")
                    ):
                        raise ValueError("incomplete differential evidence")
                    results[mode] = dict(counts)
                except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
                    message = f"{target} {name} {mode}: {str(exc).replace(folder, '$WORK')}"
                    if not options.keep_going:
                        raise ValueError(message) from exc
                    print(message, file=sys.stderr, flush=True)
                    options.failures += 1
            if set(results) == set(MODES):
                evidence["cases"][name] = results
    if attempted != selected:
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
        for name, binding in bindings.items():
            check_binding(rows, binding, f"{target} {mode} {name}")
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
    checked, refused = {}, {}
    if evidence:
        for name in evidence["cases"]:
            destination = refused if bindings[name]["expect_rejection"] else checked
            for key in bindings[name]["declarations"]:
                destination.setdefault(key, []).append(name)
    stats = {}
    for mode, rows in modes.items():
        stats[mode] = {
            "by_kind": dict(Counter(row["kind"] for row in rows.values())),
            "by_exposure": dict(Counter(row["exposure"] for row in rows.values())),
            "positive_by_kind": dict(Counter(rows[key]["kind"] for key in checked)),
            "positive_by_exposure": dict(Counter(rows[key]["exposure"] for key in checked)),
            "unresolved_exports": sorted(k for k, r in rows.items()
                                         if r["kind"] in ("glob", "reexport") and not r["target"]),
        }
    only_negative = len(refused.keys() - checked.keys())
    print(f"{target} {len(by_id)} entries across both gas modes, "
          f"{len(checked)} linked to verified examples, {only_negative} refusal-only, "
          f"{len(by_id) - len(checked) - only_negative} untested, "
          f"{len(refused)} with negative controls", flush=True)
    report = {
        "tree_sha256": release.tree_sha256, "summary": stats, "evidence": evidence,
        "declarations": {k: {"surface": v, "examples": checked.get(k, []),
                             "refusals": refused.get(k, []),
                             "status": ("example-match" if k in checked else
                                        "refusal-only" if k in refused else "untested")}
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
    parser.add_argument("--jobs", type=int, default=1, help="independent example workers")
    parser.add_argument("--only", action="append", help="run cases whose names contain this substring, without pinning")
    parser.add_argument("--keep-going", action="store_true", help="report all case failures before aborting")
    pin = parser.add_mutually_exclusive_group()
    pin.add_argument("--freeze", type=Path, help="write a new manifest for review (never overwrite)")
    pin.add_argument("--check", type=Path, help="require exact equality to reviewed manifest")
    parser.add_argument("--legacy", action="store_true", help="also audit the legacy 2.19.6 corelib (not a release check)")
    legacy_pin = parser.add_mutually_exclusive_group()
    legacy_pin.add_argument("--legacy-freeze", type=Path, help="write a new legacy 2.19.6 manifest for review")
    legacy_pin.add_argument("--legacy-check", type=Path, help="require exact equality to the legacy 2.19.6 manifest")
    for option in ("hs", "rust", "oracle", "legacy-oracle"):
        parser.add_argument("--" + option, type=Path)
    args = parser.parse_args()
    if not 1 <= args.jobs <= 64:
        parser.error("expected 1 to 64 example workers")
    tools = (args.hs, args.rust, args.oracle)
    if any(tools) and not all(tools):
        parser.error("adapter checks require --hs, --rust and --oracle")
    if args.legacy_oracle and not args.legacy:
        parser.error("--legacy-oracle requires --legacy")
    if args.legacy and args.hs and not args.legacy_oracle:
        parser.error("legacy adapter checks require --legacy-oracle")
    if (args.legacy_check or args.legacy_freeze) and not args.legacy:
        parser.error("--legacy-check and --legacy-freeze require --legacy")
    if args.legacy and bool(args.check or args.freeze) != bool(args.legacy_check or args.legacy_freeze):
        parser.error("pin the legacy 2.19.6 manifest together with the release manifest")
    if args.only and (not args.hs or args.check or args.freeze):
        parser.error("--only requires the compiler tools and cannot be used with a manifest")
    args.failures = 0
    try:
        manifests = (args.check, args.freeze, args.legacy_check, args.legacy_freeze)
        if args.report and any(path and path.resolve() == args.report.resolve() for path in manifests):
            raise ValueError("report and manifest paths must differ")
        profiles = [(UPSTREAM_VERSION, args.corelib)]
        if args.legacy:
            profiles.insert(0, (LEGACY_VERSION, args.legacy_corelib))
        bindings = {target: example_bindings(target) for target, _ in profiles}
        report = {"schema": SCHEMA, "bindings": bindings, "syntax_sha256": sha256_file(args.syntax), "targets": {}}
        # One manifest per profile: the release manifest never depends on legacy data.
        frozen = {}
        for target, src in profiles:
            frozen[target] = {"schema": SCHEMA, "bindings": {target: bindings[target]}, "targets": {}}
            frozen[target]["targets"][target], report["targets"][target] = audit(
                args, target, src.absolute(), bindings[target])
        if args.failures:
            raise ValueError(f"{args.failures} example failures, no evidence or manifest written")
        if args.legacy:
            changes = delta(*(frozen[v]["targets"][v]["declarations"] for v in (LEGACY_VERSION, UPSTREAM_VERSION)))
            report["legacy_to_current"] = changes
            print("Legacy to current", ", ".join(f"{len(names)} {change}" for change, names in changes.items()))
        if args.check:
            check_freeze(args.check, frozen[UPSTREAM_VERSION])
        if args.legacy_check:
            check_freeze(args.legacy_check, frozen[LEGACY_VERSION])
        if args.report:
            with args.report.open("x", encoding="utf-8") as output:
                json.dump(report, output, sort_keys=True, separators=(",", ":"))
                output.write("\n")
        for path, target in ((args.freeze, UPSTREAM_VERSION), (args.legacy_freeze, LEGACY_VERSION)):
            if path:
                with path.open("x", encoding="utf-8") as output:
                    json.dump(frozen[target], output, sort_keys=True, indent=2)
                    output.write("\n")
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"corelib API check failed: {exc}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
