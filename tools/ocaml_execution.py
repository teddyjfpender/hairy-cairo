"""Run a hint-free, closed CASM image on the independent OCaml Cairo VM.

The wrapper supplies no hints, arguments, builtins, or helper code. The binary
trace has three little-endian u64 registers per row. A memory row is a u64
address and a little-endian 32-byte field element. The witness is untrusted.
Always replay it with hc-check before using the result as semantic evidence.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

PRIME = 2**251 + 17 * 2**192 + 1
RET = 2345108766317314046


def require(ok, detail):
    if not ok:
        raise ValueError(f"OCaml execution: {detail}")


@dataclass(frozen=True)
class Execution:
    witness: dict
    stack: tuple[int, ...]
    registers: tuple[tuple[int, int, int], ...]

    def to_bytes(self) -> bytes:
        """Use the same wire encoding as hc so the execution digest is reproducible."""
        return (json.dumps(self.witness, sort_keys=True, separators=(",", ":")) + "\n").encode()

    def observation(self, count: int) -> dict:
        require(0 < count <= len(self.stack), "wrong result size")
        return {"status": "success", "values": list(map(str, self.stack[-count:]))}


def envelope(blob: bytes) -> dict:
    casm = json.loads(blob)
    require(set(casm) <= {"bytecode", "instructions", "producer"}, "unknown CASM field")
    code = [int(x) for x in casm["bytecode"]]
    require(0 < len(code) <= 65533 and all(0 <= x < PRIME for x in code)
            and list(map(str, code)) == casm["bytecode"], "invalid word")
    pc = 0
    for row in casm["instructions"]:
        require(pc < len(code) and row["pc"] == pc, "noncontiguous instruction list")
        require(row["hints"] == [], "unsupported hints")
        size = 2 if code[pc] & (1 << 50) else 1
        require(row["size"] == size, "instruction size mismatch")
        pc += size
    require(pc == len(code) and code[-1] == RET, "expected a final RET")
    return {
        "prime": hex(PRIME), "data": list(map(hex, code)), "builtins": [], "hints": {},
        "identifiers": {"__main__.main": {"pc": 0, "type": "function"}},
        "main_scope": "__main__", "reference_manager": {"references": []},
        "attributes": [], "debug_info": None,
    }


def execute(vm: Path, blob: bytes) -> Execution:
    program = envelope(blob)
    size = len(program["data"])
    with tempfile.TemporaryDirectory(prefix="hc-ocaml-") as tmp:
        work = Path(tmp)
        (work / "program.json").write_text(json.dumps(program), encoding="utf-8")
        subprocess.run(
            [str(vm.resolve(strict=True)), "--trace_file", "trace", "--memory_file", "memory",
             "--layout", "plain", "program.json"],
            cwd=work, stdout=subprocess.PIPE, check=True, timeout=20,
        )
        trace, memory = work / "trace", work / "memory"
        trace_size, memory_size = trace.stat().st_size, memory.stat().st_size
        require(0 < trace_size <= 4097 * 24 and trace_size % 24 == 0, "unexpected trace length")
        require(0 < memory_size <= 65536 * 40 and memory_size % 40 == 0, "unexpected memory size")
        states = list(struct.iter_unpack("<QQQ", trace.read_bytes()))
        cells = {}
        for address, raw in struct.iter_unpack("<Q32s", memory.read_bytes()):
            value = int.from_bytes(raw, "little")
            require(0 < address < 65536 and address not in cells and value < PRIME, "invalid cell")
            cells[address] = value
    frame = size + 3
    require(states[0] == (frame, frame, 1), "incorrect initial frame")
    ap, fp, pc = states[-1]
    require(frame <= ap <= 65536 and fp == frame and cells.get(pc) == RET, "no final return")
    require(cells.get(frame - 1) == cells.get(frame - 2) == ap, "saved return pointers differ")
    require(all(cells.get(i) == int(w, 16) for i, w in enumerate(program["data"], 1)),
            "loaded bytecode differs")
    require(max(cells) < ap, "unexpected cells beyond the stack")
    stack = tuple(cells[i] for i in range(frame, ap))
    return Execution({
        "format": "hc-execution/closed/v1", "casm_sha256": sha256(blob).hexdigest(),
        "steps": len(states) - 1, "memory": [str(cells.get(i, 0)) for i in range(ap)],
    }, stack, tuple((pc, ap, fp) for ap, fp, pc in states))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vm", type=Path)
    parser.add_argument("casm", type=Path)
    args = parser.parse_args()
    sys.stdout.buffer.write(execute(args.vm, args.casm.read_bytes()).to_bytes())


if __name__ == "__main__":
    main()
