"""Rebuild the counter reader proofs without Scarb, a VM checkout or a class.

This test never emits a class certificate. Run after building the HC spec.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import metered_counter_literal as literal  # noqa: E402
import metered_counter_source as bridge  # noqa: E402
from _common import upstream_crate  # noqa: E402
from check_class_binding import canonical, digest, require  # noqa: E402

VM = "leanprover/lean4:v4.23.0-rc2"


def check(lean, env, work, modules, source, names_only=False):
    """Build the source actions, controls and literal from the same bytes."""
    for name in ("MeteredCounterSource", "MeteredCounterActions", bridge.READER):
        modules[name] = (TOOLS / (name + ".lean")).read_bytes()
    actions = bridge.compile_sources(lean, env, work, modules)
    bridge.check_source(lean, env, work, source)
    inputs = literal.inputs(source, False)
    if names_only:
        inputs = {k: inputs[k] for k in ("MeteredCounterNameProof", literal.RUNNER)}
    proofs, words = literal.prove(lean, env, work, inputs)
    return dict(toolchain=env["ELAN_TOOLCHAIN"], action_theorems=actions, literal_theorems=proofs,
                names=words, source=digest(source), modules={k: digest(v) for k, v in (modules | inputs).items()})


def run(names_only):
    source = (upstream_crate("cairo-lang-starknet") /
              "cairo_level_tests/contracts/new_syntax_test_contract.cairo").read_bytes()
    require(digest(source) == bridge.SOURCE_SHA256, "different counter source")
    inputs = bridge.slices()
    with tempfile.TemporaryDirectory(prefix="hc-reader-") as folder:
        native, vm = Path(folder) / "native", Path(folder) / "vm"
        native.mkdir()
        vm.mkdir()
        lean, env = bridge.lean_hc(native)
        key = "HairyCairoChecker/SierraCasm/Keccak"
        first = check(lean, env, native, {key: inputs[key]}, source, names_only)
        env = dict(os.environ, ELAN_TOOLCHAIN=VM, LEAN_PATH=str(vm))
        lean = subprocess.check_output(["elan", "which", "lean"], env=env, cwd=vm, text=True).strip()
        second = check(lean, env, vm, inputs, source, names_only)
    require(first["names"] == second["names"], "different name calculations")
    return dict(format="hc-counter-reader/v1", scope="names" if names_only else "literal-reader",
                native=first, vm=second)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--names-only", action="store_true", help="omit only the literal source reduction")
    try:
        print(canonical(run(parser.parse_args().names_only)).decode())
    except (ValueError, OSError, subprocess.SubprocessError) as e:
        print(json.dumps(dict(ok=False, reason=str(e)[:1200])), file=sys.stderr)
        sys.exit(1)
