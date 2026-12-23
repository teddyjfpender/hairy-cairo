"""Compare the machine model of the checker with cairo-vm-lean in one Lean build.

The two projects use different Lean releases, and cairo-vm-lean needs Mathlib. This script compiles the
unchanged sources of `Casm` and `Air.Step` with the external toolchain, next to the digest-pinned
sources of the other model and the unchanged bridge cairo_vm_lean.lean, and then the proofs in
tools/vm_agreement. Both models are compiled from their own files. The proofs refer to cairo-vm-lean
by import and contain no copy of its definitions. Every output goes to a temporary directory. Mutants
of our sources must break the proofs.
"""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from lean_execution import BRIDGE, prepare  # noqa: E402

VM_ROOTS = ("CairoVM.Execution.Deduction", "CairoVM.Runner.Execute", "CairoVM.Memory.Relocation",
            "CairoVM.Execution.Dispatch", "CairoVM.Refinement.Base", "CairoVM.Hints.Relation")
VM_SHA256 = "8344ca3bc5f9f4b4913eac71f0bf8d1d0e9bb6c413c1df1dd33a31f1511261f1"
FOLDERS = {"HairyCairoSpec": TOOLS.parent / "spec", "VMAgreement": TOOLS / "vm_agreement",
           BRIDGE.stem: BRIDGE.parent}
MODULES = tuple(f"VMAgreement.{p.stem}" for p in sorted((TOOLS / "vm_agreement/VMAgreement").glob("*.lean")))
OPTIONS = ("-DwarningAsError=true", "-DautoImplicit=false")

# Module, original text, wrong text, and the comparison that must notice.
MUTANTS = (
    ("HairyCairoSpec.Air.Step", "| true, false, false =>\n    match i.apAdd, i.apAdd1 with\n    | false, false => some (s.ap + 2)",
     "| true, false, false =>\n    match i.apAdd, i.apAdd1 with\n    | false, false => some (s.ap + 1)", "VMAgreement.Published"),
    ("HairyCairoSpec.Casm.Blake", ".rotateRight 12", ".rotateRight 13", "VMAgreement.Blake"),
    ("HairyCairoSpec.Casm.Blake", "0x510e527f ^^^ count", "0x510e527f + count", "VMAgreement.Blake"),
    ("HairyCairoSpec.Casm.Packed", "⟨x.a + x.a - x.b,", "⟨x.a + x.a + x.b,", "VMAgreement.Packed"),
    ("HairyCairoSpec.Casm.Packed", "a.y.a.val * 2 ^ 72", "a.y.a.val * 2 ^ 73", "VMAgreement.Packed"),
    ("HairyCairoSpec.Casm.Step", "(i.apUpdate = .regular ∨ i.apUpdate = .add1)",
     "(i.apUpdate = .regular ∨ i.apUpdate = .add)", "VMAgreement.Words"),
    ("HairyCairoSpec.Casm.Step", "  | .call => s.ap + 2", "  | .call => s.ap + 1", "VMAgreement.Steps"),
    ("HairyCairoSpec.Casm.Step", "if o.dst = 0 then", "if o.dst ≠ 0 then", "VMAgreement.Steps"),
    ("HairyCairoSpec.Casm.Step", "o.op0 = Felt.ofNat' (s.pc + i.size)", "o.op0 = Felt.ofNat' s.pc",
     "VMAgreement.Steps"),
    ("HairyCairoSpec.Casm.Step", "| .imm => addr s.pc off2", "| .imm => addr s.ap off2", "VMAgreement.Steps"),
    ("HairyCairoSpec.Casm.Step", "| .op0 => addr op0.val off2", "| .op0 => addr op0.val (off2 + 1)", "VMAgreement.Steps"),
    ("HairyCairoSpec.Casm.Step", "mem s.ap = some p", "mem s.fp = some p", "VMAgreement.Steps"),
    ("HairyCairoSpec.Casm.Blake", "mem (p.val + i.val) = some v", "mem (p.val + i.val + 1) = some v",
     "VMAgreement.Steps"),
)


def require(ok, detail):
    if not ok:
        raise SystemExit(f"machine model comparison: {detail}")


def path_of(module):
    return Path(*module.split(".")).with_suffix(".lean")


def folder(module):
    return FOLDERS[module.split(".")[0]]


def closure(roots):
    """Our modules below `roots`, dependencies first, with their direct imports."""
    graph = {}

    def visit(module):
        if module.split(".")[0] not in FOLDERS or module in graph:
            return
        imports = re.findall(r"^import (\S+)", (folder(module) / path_of(module)).read_text(), re.M)
        for dep in imports:
            visit(dep)
        graph[module] = imports

    for module in roots:
        visit(module)
    return graph


def compile_module(lean, env, root, module, work):
    obj = work / path_of(module).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    done = subprocess.run([lean, *OPTIONS, "-o", obj, path_of(module)], env=env, cwd=root, timeout=900,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return done.returncode, done.stdout


def check_mutant(lean, env, graph, work, mutant):
    module, old, new, target = mutant
    text = (folder(module) / path_of(module)).read_text()
    require(text.count(old) == 1, f"{module}: mutation target occurs {text.count(old)} times")
    with tempfile.TemporaryDirectory(prefix="mutant-", dir=work) as tmp:
        box = Path(tmp)
        for name in FOLDERS:
            if (work / name).is_dir():
                shutil.copytree(work / name, box / name)
            else:
                shutil.copyfile(work / f"{name}.olean", box / f"{name}.olean")
        changed = box / "changed"
        (changed / path_of(module)).parent.mkdir(parents=True)
        (changed / path_of(module)).write_text(text.replace(old, new))
        # Lean takes each root package from the first directory that has it.
        env = dict(env, LEAN_PATH=f"{box}:{env['LEAN_PATH']}")
        stale = set()
        for name in closure([target]):
            if name != module and not stale.intersection(graph[name]):
                continue
            stale.add(name)
            code, output = compile_module(lean, env, changed if name == module else folder(name), name, box)
            if name != target:
                require(code == 0, f"{module}: the mutant broke {name}, not the comparison:\n{output[:1500]}")
            else:
                require(code == 1 and ": error" in output, f"{module}: {target} accepted {new!r}")
                bad = re.search("heartbeats|recursion depth|nknown (identifier|constant)|invalid import", output)
                require(not bad, f"{module}: {target} failed for another reason:\n{output[:1500]}")
        require(target in stale, f"{target} does not depend on {module}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="prepared cairo-vm-lean checkout")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-vm-agreement-") as tmp:
        work = Path(tmp)
        lean, env = prepare(args.root.resolve(strict=True), work, VM_ROOTS, VM_SHA256, timeout=1500)
        graph = closure(MODULES)
        for module in graph:
            code, output = compile_module(lean, env, folder(module), module, work)
            require(code == 0 and not output, f"{module} failed:\n{output[:3000]}")
        code, output = compile_module(lean, env, TOOLS / "vm_agreement", "Audit", work)
        require(code == 0 and "axiom audit:" in output, f"audit failed:\n{output[:3000]}")
        for mutant in MUTANTS:
            check_mutant(lean, env, graph, work, mutant)
    shared = sum(m.startswith("HairyCairoSpec.") for m in graph)
    print(f"{output.strip().splitlines()[-1].split('info: ')[-1]}. {shared} modules of the main build and "
          f"{len(MODULES)} of the comparison, {len(MUTANTS)} mutants rejected")


if __name__ == "__main__":
    main()
