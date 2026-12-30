"""Check one original Cairo 2.22.0 counter source, its metered lowering and VM proof.

Use an HC checkout with built checker, spec and compiler, and a prepared VM
checkout. See docs/spec/metered-counter-source.md for the theorem's domain.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_class_binding as binding  # noqa: E402
import check_contract_source as contract  # noqa: E402
import check_contract_vm as vm  # noqa: E402
import metered_counter_source as bridge  # noqa: E402
import metered_instance as instance  # noqa: E402
from _common import REPO, UPSTREAM_VERSION, upstream_crate  # noqa: E402
from check_class_binding import canonical, decode, digest, require, same  # noqa: E402

FORMAT = "hc-counter-correspondence/v1"
LIMITATIONS = [
    "Typed commands and representable single-contract world with a u128 count and a 251-bit callback address.",
    "Cairo 2.22.0 testing runner, with no deployed callback for decrease. No sequencer or consensus claim.",
    "Progress requires entry admission and sufficient VM step limit. A denied call yields no receipt.",
    "The source semantics constrains requests and endings. Exact gas and resources come from the VM proof.",
    "The input checks, core compatibility extraction and the Lean executables are trusted for instantiation.",
    "No general compiler-correctness or arbitrary-contract claim.",
]


def inputs(args, work):
    """Pin the source and both original class files before trusting any projection."""
    source, original, compiled = (path.read_bytes() for path in (args.source, args.original, args.compiled_class))
    require(digest(source) == bridge.SOURCE_SHA256, "wrong counter source bytes")
    pin = decode((REPO / "docs/spec/class-binding-fixtures.json").read_bytes())[UPSTREAM_VERSION][vm.COUNTER]
    same(pin, {"original_sha256": digest(original), "compiled_sha256": digest(compiled)}, "wrong counter class pair")
    cairo, artifact = work / "counter.cairo", work / "counter.contract_class.json"
    cairo.write_bytes(source)
    artifact.write_bytes(original)
    job, saved = contract.compile_class(args, artifact, work / "hc")
    require(job["upstream_code"] and saved.read_bytes() == original, "HC and upstream class differ")
    reference = work / "reference"
    reference.mkdir()
    ref = binding.reference(args, original, reference)
    evidence = {k: Path(job[k]).read_bytes() for k in ("sierra", "casm", "costs")}
    evidence.update(certificate=Path(job["cert"]).read_bytes(), meta=(saved.parent / "meta.json").read_bytes(),
                    entries=(saved.parent / "parts/input.entries.json").read_bytes())
    verified = binding.bind(args, ref, original, compiled, evidence)
    project = contract.Source(cairo, "counter_contract", at="cairo_level_tests::contracts::new_syntax_test_contract")
    answer, rows = contract.verdict(args, project, job, work / "hc")
    same(answer["source_sha256"], {project.at: digest(source)}, "counter module or file mismatch")
    require(answer["scope"] == "every-entry-point" and len(rows) == 4 and
            all(r["result"] == "accepted" for r in rows.values()), "incomplete source agreement")
    entries = {name: {key: row[key] for key in ("kind", "price")} for name, row in rows.items()}
    expected = decode(contract.RECORD.read_bytes())["examples"][vm.COUNTER]
    same({"accepted": entries, "entry_points": len(rows), "refused": {}, "upstream_code": True,
          "source_sha256": answer["source_sha256"]}, expected, "changed counter entries or prices")
    plan = vm.plan(ref.wrapper, ref.selectors, [{"name": name} for name in rows],
                   decode(original), reference / "decoded")
    getters = [i for i, row in enumerate(plan["dispatch"]) if row["kind"] == "EXTERNAL" and row["offset"] == 0]
    require(len(getters) == 1, "missing or duplicate getter")
    hashes = {"class": digest(original), "compiled_class": digest(compiled),
              **{k: digest(data) for k, data in evidence.items()}}
    return source, plan, getters[0], entries, hashes, {
        "source_theorem": answer["theorem"], "metered_scope": verified["receipt"]["scope"],
        "compiler": UPSTREAM_VERSION,
    }


def check(args, work):
    source, plan, index, entries, hashes, result = inputs(args, work)
    lib = work / "lib"
    lib.mkdir()
    lean, env = vm.prepare(args.vm_root, lib, vm.ROOTS, vm.VM_PIN)
    checked = instance.check(lean, env, lib, plan, index, True, instance.dependencies(True))
    return compose_receipt(lean, env, lib, source, checked, hashes, entries, result)


def compose_receipt(lean, env, lib, source, checked, hashes, entries, result):
    proof = bridge.compose(lean, env, lib, source)
    require(proof["sha256"]["checked_class"] == checked["source_sha256"]["CheckedClass.lean"],
            "different VM instance in composition")
    proof["sha256"].update(hashes, vm_source=vm.VM_PIN, metered_sources=instance.COUNTER_PIN)
    proof["theorems"].update(checked["theorems"])
    return dict(ok=True, format=FORMAT, scope="four-typed-entries-and-histories", entries=entries,
                limitations=LIMITATIONS, **result, **proof)


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--class", dest="original", type=Path)
    parser.add_argument("--compiled-class", type=Path)
    parser.add_argument("--vm-root", type=Path, default=os.environ.get("HC_CAIRO_VM_LEAN"))
    parser.add_argument("--checker", type=Path, default=os.environ.get("HC_CHECK", REPO / "checker/.lake/build/bin/hc-check"))
    parser.add_argument("--hc", type=Path, default=os.environ.get("HC", REPO / "rs/target/release/hc"))
    parser.add_argument("--oracle", type=Path, default=os.environ.get("HC_ORACLE", REPO / "rs/target/release/hc-oracle"))
    parser.add_argument("--hs", type=Path, default=os.environ.get("HC_HS"))
    args = parser.parse_args()
    require(args.hs and args.vm_root, "provide --hs and --vm-root or set HC_HS and HC_CAIRO_VM_LEAN")
    if not (args.source and args.original and args.compiled_class):
        package = upstream_crate("cairo-lang-starknet")
        args.source = args.source or package / "cairo_level_tests/contracts/new_syntax_test_contract.cairo"
        args.original = args.original or package / "test_data" / (vm.COUNTER + ".contract_class.json")
        args.compiled_class = args.compiled_class or package / "test_data" / (vm.COUNTER + ".compiled_contract_class.json")
    for key, value in vars(args).items():
        setattr(args, key, value.resolve(strict=True))
    args.target_cairo = UPSTREAM_VERSION
    os.environ.update(HC_HS=str(args.hs), HC_CHECK=str(args.checker), HC_ORACLE=str(args.oracle))
    return args


def main():
    try:
        args = arguments()
        with tempfile.TemporaryDirectory(prefix="hc-counter-source-") as folder:
            result = check(args, Path(folder))
        print(canonical(result).decode())
        return 0
    except (OSError, ValueError, KeyError, TypeError, IndexError, subprocess.SubprocessError) as exc:
        print(json.dumps({"ok": False, "format": FORMAT, "reason": str(exc)[:1000]}))
        return 1


if __name__ == "__main__":
    sys.exit(main())
