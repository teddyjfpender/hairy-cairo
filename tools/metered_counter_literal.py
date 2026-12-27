"""Check the original counter bytes against its typed class with explicit name equations.

Use the arguments and prepared checkouts from check_metered_counter_source.py.
The generated literal proof is checked by the VM Lean kernel. The original
checker evaluates the remaining name equations separately.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import check_metered_counter_source as base  # noqa: E402
from check_class_binding import canonical, digest, require, same  # noqa: E402
from metered_counter_source import NAMESPACE, SOURCE_SHA256, THEOREM, run_lean  # noqa: E402
from metered_instance import audit  # noqa: E402

FORMAT = "hc-counter-literal/v1"
PREFIX = NAMESPACE + "Literal."
FILES = {
    "CounterLiteralBytes": "",
    "MeteredCounterLiteral": "named_eq read_named read_exact accepted",
    "MeteredCounterLiteralClass": "dispatch linked original",
}
RUNNER = "MeteredCounterLiteralNames"
WORDS = {"constructor", "get_counter", "increase_counter", "decrease_counter", "counter",
         "other_contract", "CounterIncreased", "CounterDecreased", "decrease_allowed"}


def literal(source):
    """Only unsigned decimal byte literals are inserted in the generated input."""
    require(digest(source) == SOURCE_SHA256, "wrong original counter source bytes")
    data = ",".join(str(b) for b in source)
    return ("namespace MeteredCounter.Source.Literal\n"
            "set_option maxRecDepth 32768 in\n"
            f"def bytes : ByteArray := ⟨[{data}].toArray⟩\n"
            "end MeteredCounter.Source.Literal\n").encode()


def labels(output):
    words = {}
    for row in output.splitlines():
        name, value = row.split()
        require(name in WORDS and name not in words and value == str(int(value)) and
                0 <= int(value) < 2**250, "unexpected selector result")
        words[name] = value
    require(set(words) == WORDS, "incomplete selector results")
    return words


def extend(lean, env, lib, source, report):
    """Use only the private directory of the just-completed composition."""
    require(report["ok"] and report["format"] == base.FORMAT and report["theorem"] == THEOREM,
            "missing original counter composition")
    same(report["sha256"]["source"], digest(source), "different source in composition")
    checked = lib / "CheckedClass.lean"
    same(report["sha256"]["checked_class"], digest(checked.read_bytes()), "different typed class")
    modules = {"CounterLiteralBytes": literal(source)}
    for name in [*FILES, RUNNER]:
        if name not in modules:
            modules[name] = (TOOLS / (name + ".lean")).read_bytes()
    proofs = {}
    for name, data in modules.items():
        path = lib / (name + ".lean")
        with path.open("xb") as file:
            file.write(data)
        if name == RUNNER:
            continue
        log = run_lean(lean, env, lib, ["-DElab.async=false", "-o", name + ".olean", path.name])
        proofs.update(audit(log, [PREFIX + n for n in FILES[name].split()]))
    words = labels(run_lean(lean, env, lib, ["--run", RUNNER + ".lean"]))
    same(report["sha256"]["checked_class"], digest(checked.read_bytes()), "typed class changed")
    for name, data in modules.items():
        require((lib / (name + ".lean")).read_bytes() == data, "literal module changed: " + name)
    return dict(ok=True, format=FORMAT, composition=report, theorem=PREFIX + "linked",
                conditional_theorem=PREFIX + "original", kernel=env["ELAN_TOOLCHAIN"], theorems=proofs,
                source_sha256={name: digest(data) for name, data in modules.items()},
                reader_with_supplied_names_kernel_checked=True, original_reader_kernel_closed=False,
                remaining_premise=PREFIX + "Names HairyCairoChecker.Keccak.starknet",
                executable_name_values=words, serialized_artifact_binding="external-compiler-checks")


def check(args, work):
    source, plan, index, entries, hashes, result = base.inputs(args, work)
    lib = work / "lib"
    lib.mkdir()
    lean, env = base.vm.prepare(args.vm_root, lib, base.vm.ROOTS, base.vm.VM_PIN)
    checked = base.instance.check(lean, env, lib, plan, index, True, base.instance.dependencies(True))
    report = base.compose_receipt(lean, env, lib, source, checked, hashes, entries, result)
    return extend(lean, env, lib, source, report)


def main():
    try:
        args = base.arguments()
        with tempfile.TemporaryDirectory(prefix="hc-counter-literal-") as folder:
            result = check(args, Path(folder))
        print(canonical(result).decode())
        return 0
    except (OSError, ValueError, KeyError, TypeError, IndexError, subprocess.SubprocessError) as exc:
        print(json.dumps(dict(ok=False, format=FORMAT, reason=str(exc)[:1000])))
        return 1


if __name__ == "__main__":
    sys.exit(main())
