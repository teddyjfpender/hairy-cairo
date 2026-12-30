"""Execute a canonical, closed CASM file in an isolated cairo-vm-lean process.

The checkout and warmed dependency cache are read-only. Rebuild the selected
VM modules into a private directory because the checker uses another Lean.
The output is an untrusted witness for hc-check, never an acceptance receipt.
"""

from __future__ import annotations

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import select
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from ocaml_execution import Execution, PRIME, RET, envelope, require  # noqa: E402

# Source closure from starknet-innovation/cairo-vm-lean at 6e3a4604.
# Other revisions must use the exact same files and dependency pins.
ROOTS = ("CairoVM.Execution.Deduction", "CairoVM.Runner.Execute", "CairoVM.Memory.Relocation")
SOURCE_SHA256 = "6193ef0efb6c31a1d8d1e564ce4fda543649095713af9df0ad94101306d13293"
VERIFICATION = "d0dd8279612a248cbc6bf6d286030bf0bb2a37ff"
BRIDGE = TOOLS / "cairo_vm_lean.lean"
# Contract-qualification engine (issue #44). It also needs the builtin
# dispatch step, so its closure (same revision, more files) has its own pin.
CONTRACTS_BRIDGE = TOOLS / "cairo_vm_lean_contracts.lean"
CONTRACTS_ROOTS = ("CairoVM.Execution.Dispatch", "CairoVM.Runner.Execute")
CONTRACTS_SOURCE_SHA256 = "cbfd21ba92a5a8cbafd4b61ff9231746164e9941f9b6e4a42ad9cb74d9b89f61"


def sources(root, roots=ROOTS):
    graph = {}

    def visit(module):
        if module in graph or not module.startswith("CairoVM."):
            return
        src = Path(*module.split(".")).with_suffix(".lean")
        imports = re.findall(r"^import (CairoVM\.\S+)", (root / src).read_text(), re.M)
        for dep in imports:
            visit(dep)
        graph[module] = (src, imports)

    for module in roots:
        visit(module)
    paths = [src for src, _ in graph.values()]
    paths.extend(map(Path, ("lean-toolchain", "lakefile.lean", "lake-manifest.json")))
    entries = [f"{sha256((root / p).read_bytes()).hexdigest()}  {p.as_posix()}\n" for p in sorted(paths)]
    return graph, sha256("".join(entries).encode()).hexdigest()


def build_jobs():
    """Respect the outer build limit when each Lean process imports the VM."""
    jobs = int(os.environ.get("HC_CHECK_JOBS") or 3)
    require(jobs > 0, "HC_CHECK_JOBS must be positive")
    return min(jobs, 3)


def build_graph(graph, compile_one, jobs):
    """Compile each node once. Keep blocked and unstarted jobs outside the executor."""
    if jobs <= 0:
        raise ValueError("HC_CHECK_JOBS must be positive")
    if any(dep not in graph for deps in graph.values() for dep in deps):
        raise ValueError("missing Lean dependency")
    order = TopologicalSorter(graph)
    order.prepare()
    ready = deque()
    active = {}
    width = min(jobs, 3)
    with ThreadPoolExecutor(max_workers=width) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(active) < width:
                module = ready.popleft()
                active[pool.submit(compile_one, module)] = module
            for finished in wait(active, return_when=FIRST_COMPLETED).done:
                finished.result()
                order.done(active.pop(finished))


def prepare(root, work, roots=ROOTS, expected=SOURCE_SHA256, timeout=900):
    """Compile the pinned closure of `roots` into `work`. Return the Lean executable and its environment."""
    graph, identity = sources(root, roots)
    require(identity == expected, f"unexpected cairo-vm-lean source set: {identity}")
    lib = Path(".lake/build/lib/lean")
    verification = root / "upstream/formal-proofs"
    paths = [work, verification / "Stwo" / lib]
    packages = [(verification, VERIFICATION)]
    for package in json.loads((root / "lake-manifest.json").read_text())["packages"]:
        if package["type"] == "git":
            directory = root / ".lake/packages" / package["name"]
            packages.append((directory, package["rev"]))
            if (directory / lib).is_dir():
                paths.append(directory / lib)
    for directory, revision in packages:
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True)
        require(head.strip() == revision, f"unexpected revision for {directory}")
    require((paths[1] / "Verification/Semantics/Cpu.olean").is_file(),
            "build the external VM's pinned dependencies first")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
               ELAN_TOOLCHAIN=(root / "lean-toolchain").read_text().strip())
    lean = subprocess.check_output(["elan", "which", "lean"], env=env, cwd=root, text=True).strip()

    def build(module):
        src = graph[module][0]
        obj = work / src.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        output = subprocess.run([lean, "-o", obj, src], cwd=root, env=env, timeout=timeout,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        require(output.returncode == 0, f"{src} failed to build: {output.stdout[:1500]}")

    build_graph({name: deps for name, (_, deps) in graph.items()}, build, build_jobs())
    require(sources(root, roots)[1] == identity, "cairo-vm-lean sources changed during build")
    return lean, env


class LeanVM:
    def __init__(self, process):
        self.process = process
        self.images = self.steps = self.cells = 0

    def request(self, words, entry=0, fuel=4097):
        return self._exchange((entry, fuel, *words))

    def range_add(self, words, bits, x, y, flag):
        return self._exchange(("rc-add", bits, x, y, flag, *words))

    def _exchange(self, fields):
        line = " ".join(map(str, fields))
        self.process.stdin.write(line + "\n")
        self.process.stdin.flush()
        require(select.select([self.process.stdout], [], [], 90)[0], "cairo-vm-lean timed out")
        answer = self.process.stdout.readline(10_000_000)
        require(answer.endswith("\n"), "missing or truncated cairo-vm-lean response")
        return json.loads(answer)

    def run_image(self, words, entry, fuel=4097):
        require(0 <= entry < len(words) <= 65533 and words[-1] == RET, "invalid image")
        require(all(type(w) is int and 0 <= w < PRIME for w in words), "invalid word")
        result = self.request(words, entry, fuel)
        require(set(result) == {"registers", "memory"}, f"cairo-vm-lean: {result.get('error')}")
        rows, raw = result["registers"], result["memory"]
        require(0 < len(rows) <= fuel <= 4097 and all(len(r) == 3 and
                all(type(x) is int and 0 < x <= 65536 for x in r) for r in rows), "invalid registers")
        trace = tuple(map(tuple, rows))
        frame = len(words) + 3
        require(trace[0] == (entry + 1, frame, frame), "bad entry registers")
        pc, ap, fp = trace[-1]
        require(fp == frame and frame <= ap == len(raw) <= 65536, "bad final frame")
        memory = tuple(map(int, raw))
        require(list(map(str, memory)) == raw and all(0 <= x < PRIME for x in memory), "invalid cell")
        require(memory[0] == 0 and memory[1:frame - 2] == tuple(words), "loaded program differs")
        require(memory[frame - 2:frame] == (ap, ap), "wrong saved pointers")
        require(1 <= pc <= len(words) and memory[pc] == RET, "missing final RET")
        self.images += 1
        self.steps += len(rows)
        self.cells += len(raw) - 1
        return trace, memory

    def closed(self, blob):
        code = tuple(int(x, 16) for x in envelope(blob)["data"])
        trace, memory = self.run_image(code, 0)
        return Execution({
            "format": "hc-execution/closed/v1", "casm_sha256": sha256(blob).hexdigest(),
            "steps": len(trace) - 1, "memory": list(map(str, memory)),
        }, memory[len(code) + 3:], trace)

    def compare(self, *, kind, bytecode, entry, inputs, registers, memory):
        actual = self.run_image(bytecode, entry, len(registers))
        require(actual == (registers, memory), f"{kind} on {inputs}: external VM observations differ")


@contextmanager
def session(root, bridge=BRIDGE, client=None):
    with tempfile.TemporaryDirectory(prefix="hc-lean-vm-") as tmp:
        work = Path(tmp)
        roots, pin = (CONTRACTS_ROOTS, CONTRACTS_SOURCE_SHA256) if bridge == CONTRACTS_BRIDGE else (ROOTS, SOURCE_SHA256)
        lean, env = prepare(root.resolve(strict=True), work, roots, pin)
        command = [lean, "-DwarningAsError=true", "--run", bridge]
        process = subprocess.Popen(command, cwd=work, env=env, text=True,
                                   stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        try:
            yield (client or LeanVM)(process)
            process.stdin.close()
            require(process.wait(timeout=15) == 0 and not process.stdout.read(),
                    "unexpected cairo-vm-lean termination or trailing output")
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()
            process.stdin.close()
            process.stdout.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="prepared cairo-vm-lean checkout")
    parser.add_argument("casm", type=Path, help="hint-free closed hc CASM file")
    args = parser.parse_args()
    with session(args.root) as vm:
        witness = vm.closed(args.casm.read_bytes()).to_bytes()
    sys.stdout.buffer.write(witness)


if __name__ == "__main__":
    main()
