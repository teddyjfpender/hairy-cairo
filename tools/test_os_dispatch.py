"""Check compiled December dispatch on pinned sparse PIEs and reject independently changed inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_batch as batch  # noqa: E402
import check_os_replay as replay  # noqa: E402
from test_os_december import fixture, require  # noqa: E402


def unique_address(raw, segment, offset):
    """Return a byte index in memory.bin. Only record starts can be addresses."""
    word = (1 << 63) + (segment << 47) + offset
    hits = [i * 40 + 8 for i, (key,) in enumerate(struct.iter_unpack("<Q32x", raw)) if key == word]
    require(len(hits) == 1, "expected one cell")
    return hits[0]


def controls(work, runner, checker, height):
    archive, sample = fixture(height, work)
    expected = sample["replay"]
    memory, trace = work / "memory.bin", work / "trace.bin"
    with zipfile.ZipFile(archive) as z:
        cells = z.read("memory.bin")
        _, sizes = batch.relocate(json.loads(z.read("metadata.json")))
    original = subprocess.check_output([runner, archive])
    steps, calls = expected["steps"], expected["calls"]
    require(len(original) == 32 * steps, "runner length")
    cmd = [checker, memory, trace, "16090", str(steps), *map(str, sizes)]

    def run(reason=None, *, mem=cells, rows=original):
        memory.write_bytes(mem)
        trace.write_bytes(rows)
        result = subprocess.run(cmd, capture_output=True, text=True)
        lines = result.stdout.splitlines()
        if reason is not None:
            require(result.returncode != 0 and reason in result.stderr + result.stdout,
                    f"expected a specific rejection for {reason}")
            return
        require(result.returncode == 0, result.stderr)
        replay.confirm_dispatch(lines, 16090, calls)
        require(f"Lean checked {steps} transitions in sparse PIE memory." in lines, "CPU check")
        frames = [line for line in lines if line.startswith("OS_FRAME ")]
        require(len(frames) == calls, "frame count")
        digest = hashlib.sha256("".join(line + "\n" for line in frames).encode()).hexdigest()
        require(digest == expected["lean_frames_sha256"], "dispatch frames changed")

    run()
    count = 0
    nodes = {}
    for index, (segment, pc, ap, fp) in enumerate(replay.REGS.iter_unpack(original)):
        if segment == 0 and pc in (1454, 6905, 8889, 16148):
            nodes.setdefault(pc, (index, fp))
    setup = "December initialization or exit differs"
    dispatch = "compiled call selection or validation differs"
    for pc in (1454, 6905, 16148):
        require(pc in nodes, f"missing instruction {pc}")
    # Change a register that the partition and the old observer do not inspect
    # at this instruction. Require refusal by the compiled-fragment check itself.
    for pc, (index, fp) in nodes.items():
        copy = bytearray(original)
        struct.pack_into("<Q", copy, 32 * index + 24, fp - 1)
        run(setup if pc == 16148 else dispatch, rows=copy)
        count += 1
    if height == 20216624:
        # The legacy call code is part of the required image even on a
        # modern-only run. The CPU trace alone would not read this word.
        require(8889 not in nodes, "expected a modern-only run")
        copy = bytearray(cells)
        copy[unique_address(cells, 0, 8906)] ^= 1
        run(setup, mem=copy)
    else:
        require(8889 in nodes, "expected an executed legacy context")
        copy = bytearray(cells)
        copy[unique_address(cells, 0, 8889)] ^= 1
        run(dispatch, mem=copy)
    print(f"{height} verified {calls} dispatches, rejected {count+1} mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for height in (20216624, 20216734):
            controls(Path(tmp), args.runner.resolve(strict=True), args.checker.resolve(strict=True), height)


if __name__ == "__main__":
    main()
