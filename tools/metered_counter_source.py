"""Check the original counter actions in the HC and VM Lean kernels.

The caller owns a *fresh*, private CheckedClass build directory. All source
semantics are read from this checkout. No VM or HC pin is modified.
"""
import os
from pathlib import Path
import subprocess
import sys

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
from check_class_binding import canonical, digest, require, same  # noqa: E402
from metered_instance import audit  # noqa: E402

NAMESPACE = "MeteredCounter.Source."
THEOREM = NAMESPACE + "compose"
PROOFS = {
    "MeteredCounterSource": "accepts_sound spells",
    "MeteredCounterActions": ("read_refused read_ok create_refused create_partial create_ok "
                              "dec_refused dec_failed inc_refused inc_overflow inc_no_write inc_no_event inc_ok "
                              "Live.denied Live.allowed Live.shortfall Live.no_write Live.no_event"),
    "MeteredCounterCorrespondence": "binds result_runs accepts_iff progress sequence_iff compose",
    "MeteredCounterExamples": "",
}
READER = "MeteredCounterReadSource"
FLAGS = ["-j1", "-s65536", "-DmaxRecDepth=4096", "-DautoImplicit=false", "-DwarningAsError=true"]
SOURCE_SHA256 = "c8aa6ff7b9d9adc1705011d074dd0cef359f33f3576627f0fc7cb000ccc007ba"


def lean_hc(work):
    """The complete native spec is an independent elaboration check."""
    lib = Path(".lake/build/lib/lean")
    env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT / "checker/lean-toolchain").read_text().strip(),
               LEAN_PATH=os.pathsep.join(map(str, [work, ROOT / "checker" / lib, ROOT / "spec" / lib])))
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=ROOT, env=env, text=True).strip()
    return lean, env


def between(text, start, stop):
    pos = text.index(start)
    return text[pos:text.index(stop, pos)].rstrip() + "\n"


def slices():
    """Select original declarations up to the named boundaries, in import order.

    Both toolchains check the identical source lemmas. For the 4.23 kernel
    only, omit later theorems and unrelated branches of the 4.37 import graph.
    Keep the reader and evaluator intact. Add two compatibility definitions
    from Lean core. Neither is a hypothesis of a theorem.
    """
    result = {}

    def source(name):
        return (ROOT / "spec/HairyCairoSpec" / (name.replace(".", "/") + ".lean")).read_text()

    def add(name, text):
        result["HairyCairoSpec/" + name.replace(".", "/")] = text.encode()

    def stop_at(name, stop):
        text = source(name)
        add(name, text[:text.index(stop)] + "end HairyCairoSpec." + name.split(".")[0] + "\n")

    def partial(name, imports, text):
        header = "".join("import HairyCairoSpec." + module + "\n" for module in imports.split())
        add(name, header + "\n" + text + "\nend HairyCairoSpec." + name.split(".")[0] + "\n")

    for name in ("Felt", "Cairo.Value"):
        add(name, source(name))

    # The primitive evaluator has a dependency on a later Lean core utility.
    # Use its Lean implementation only, with the runtime override omitted.
    lean, env = lean_hc(ROOT)
    prefix = subprocess.check_output([lean, "--print-prefix"], env=env, text=True).strip()
    utility = (Path(prefix) / "src/lean/Init/Data/Nat/ExtendedGcd.lean").read_text()
    utility = between(utility, "namespace Nat\n", "@[export lean_nat_extended_gcd_fallback]")
    override = '@[extern "lean_nat_extended_gcd"]\n'
    require(utility.count(override) == 1, "unexpected core source")
    add("Math.Inverse", utility.replace(override, "") + "end Nat\n" +
        between(source("Math.Inverse"), "namespace HairyCairoSpec.", "theorem modInverse_some") +
        "end HairyCairoSpec.Refine.TypedFlow\n")
    stop_at("Cairo.Wide", "/-! ## Laws")
    partial("Cairo.Primitive", "Cairo.Wide Math.Inverse",
            between(source("Cairo.Primitive"), "namespace HairyCairoSpec.Cairo", "/-! ## Upstream definitions"))
    for name in ("Cairo.Core", "Cairo.Eval"):
        add(name, source(name))
    stop_at("Cairo.Laws", "/-- `none` is the limit")
    events = between(source("EndToEnd.Open"), "namespace HairyCairoSpec.EndToEnd", "/-- A host strategy")
    partial("EndToEnd.Open", "", events.replace("open HairyCairoSpec.Source", ""))
    stop_at("EndToEnd.Observation", "/-- What the host promises")
    system = between(source("Sierra.Libfuncs.System"), "structure SystemCall where", "/-- Number of cells occupied")
    partial("Sierra.Libfuncs.System", "Felt", "namespace HairyCairoSpec.Sierra\n" + system + "end SystemCall\n")
    host = source("Starknet.Host")
    cost = next(line for line in host.splitlines() if line.startswith("def entryCost :"))
    partial("Starknet.Host", "EndToEnd.Observation",
            between(host, "namespace HairyCairoSpec.Starknet", "/-- The reply to `get_execution_info`") + cost + "\n")
    bound = next(line for line in source("Sierra.Libfuncs.Storage").splitlines() if line.startswith("def storageBound :"))
    partial("Sierra.Libfuncs.Storage", "Felt", "namespace HairyCairoSpec.Sierra\n" + bound + "\n")
    partial("Contract.Action", "Cairo.Laws Sierra.Libfuncs.System Sierra.Libfuncs.Storage Starknet.Host",
            between(source("Contract.Action"), "namespace HairyCairoSpec.Contract",
                    "/-! ## The host decides everything else"))
    partial("Contract.Entry", "Contract.Action",
            "namespace HairyCairoSpec.Contract\n" +
            between(source("Contract.Entry"), "open HairyCairoSpec.EndToEnd", "/-- The hash that") +
            between(source("Contract.Entry"), "def Runs (", "/-- **The source fixes everything"))
    for name in ("Cairo.Check", "Cairo.Surface", "Cairo.Lexer", "Cairo.Elaborate", "Cairo.Parser",
                 "Contract.Surface", "Contract.Parser", "Contract.Project", "Contract.Corelib", "Contract.Scope"):
        text = source(name)
        if name == "Cairo.Lexer":
            text = text.replace("namespace HairyCairoSpec.Cairo",
                                "abbrev String.ofList := String.mk\n\nnamespace HairyCairoSpec.Cairo", 1)
        add(name, text)
    registry = between(source("Starknet.Reader"), "def calls :", "/-- Consecutive values")
    partial("Starknet.Reader", "Sierra.Libfuncs.System",
            "namespace HairyCairoSpec.Starknet\nopen HairyCairoSpec.Sierra\n" + registry)
    add("Contract.Elaborate", "import HairyCairoSpec.Starknet.Reader\n" + source("Contract.Elaborate"))
    for name in ("Contract.Unit", "Contract.Reader"):
        add(name, source(name))
    keccak = "HairyCairoChecker/SierraCasm/Keccak"
    result[keccak] = (ROOT / "checker" / (keccak + ".lean")).read_bytes()
    return result


def run_lean(lean, env, work, args, bad=False):
    result = subprocess.run([lean, *FLAGS, *args], cwd=work, env=env, timeout=900,
                            capture_output=True, text=True)
    if bad:
        require(result.returncode != 0 and "source is not the complete counter action tree" in result.stderr,
                "source mutation did not fail for the intended reason")
        return ""
    require(result.returncode == 0 and not result.stderr,
            f"Lean failed on {args[-1]}: " + (result.stderr + result.stdout)[:1000])
    return result.stdout


def compile_sources(lean, env, work, files):
    reports = {}
    for name, data in files.items():
        path = work / (name + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        if name == READER:
            continue
        output = run_lean(lean, env, work, ["-o", name + ".olean", name + ".lean"])
        names = [NAMESPACE + n for n in PROOFS.get(name, "").split()]
        reports.update(audit(output, names))
    return reports


def check_source(lean, env, work, source):
    """Exercise acceptance and rejection in this kernel, including the unused tail."""
    path = work / "counter.cairo"
    path.write_bytes(source)
    command = ["--run", READER + ".lean", str(path)]
    same(run_lean(lean, env, work, command), "counter_contract: four exact source actions\n", "reader verdict")
    mutations = [(b"write(initial_counter)", b"write(0)"), (b"current + amount", b"current - amount"),
                 (b"current - amount", b"current + amount"), (b"get_counter", b"read_counter"),
                 (b"CounterIncreased", b"CounterChanged"), (b"CounterDecreased", b"OtherDecrease"),
                 (b"decrease_allowed", b"decrease_permitted"), (b"other_contract", b"target_contract")]
    for old, new in mutations:
        require(old in source, "missing mutation site")
        path.write_bytes(source.replace(old, new))
        run_lean(lean, env, work, command, bad=True)
    path.write_bytes(source)


def native_sources(modules):
    """Build the same selector implementation on both kernels before any reader imports it."""
    return {name: modules[name] for name in (
        "HairyCairoChecker/SierraCasm/Keccak", "MeteredCounterSource", "MeteredCounterActions", READER)}


def compose(lean, env, lib, source):
    """Extend a fresh canonical CheckedClass build with source and receipt proofs.

    Call only from a trusted producer that just ran metered_instance.check.
    A directory of prebuilt objects is not an input to the public driver.
    """
    require(digest(source) == SOURCE_SHA256, "expected original Cairo 2.22.0 counter source")
    lib = Path(lib).resolve(strict=True)
    checked = (lib / "CheckedClass.lean").read_bytes()
    files = {name: (TOOLS / (name + ".lean")).read_bytes() for name in (*PROOFS, READER)}
    native = lib / "native"
    native.mkdir()
    hlean, henv = lean_hc(native)
    modules = {**slices(), **files}
    hc = compile_sources(hlean, henv, native, native_sources(modules))
    check_source(hlean, henv, native, source)

    vm = compile_sources(lean, env, lib, modules)
    check_source(lean, env, lib, source)
    require((lib / "CheckedClass.lean").read_bytes() == checked, "class instance changed")
    identity = {name: digest(data) for name, data in modules.items()}
    return {"theorem": THEOREM, "theorems": vm, "native_theorems": hc,
            "sha256": {"source": digest(source), "proof": digest(canonical(identity)),
                       "checked_class": digest(checked)},
            "kernels": {"source": henv["ELAN_TOOLCHAIN"], "composition": env["ELAN_TOOLCHAIN"]}}
