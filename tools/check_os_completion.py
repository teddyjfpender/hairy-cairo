"""Check an ephemeral completion of a December PIE with the upstream VM.

The derived ZIP is private to the check. Never submit it as a source archive.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_records as records  # noqa: E402
from check_os_replay import need, runner_trace  # noqa: E402


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def propose(source, target, words):
    """Preserve all original bytes in each member. Only append checked outputs."""
    need(words and len(words) % records.CELL.size == 0, "incomplete or empty proposal")
    with zipfile.ZipFile(source) as raw, zipfile.ZipFile(target, "x") as derived:
        names = raw.namelist()
        need(len(names) == len(set(names)) and "memory.bin" in names, "unexpected archive members")
        for name in names:
            with raw.open(name) as src, derived.open(name, "w") as dst:
                shutil.copyfileobj(src, dst)
                if name == "memory.bin":
                    dst.write(words)


def traces(runner, sources, tmp, steps):
    """Compare bytes including segment indices, PC offsets, AP and FP, in step order."""
    original, completed = (tmp / name for name in ("original.trace", "completed.trace"))
    for source, target in zip(sources, (original, completed), strict=True):
        runner_trace(runner, source, target, steps)
    with original.open("rb") as a, completed.open("rb") as b:
        while chunk := a.read(1 << 20):
            need(chunk == b.read(len(chunk)), "different execution after completion")
        need(not b.read(1), "trailing completed trace")
    return digest(original)


def check(archive, runner):
    refs = records.references()
    runner_id = digest(runner)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        source, target = root / "input.zip", root / "local.zip"
        shutil.copyfile(archive, source)
        args = argparse.Namespace(historical=False, require_complete=False)
        buffer = io.BytesIO()
        original = records.audit(source, args, refs, proposals=buffer)
        words = buffer.getvalue()
        count = sum(sum(row["missing_outputs"]) for row in original["records"].values())
        need(len(words) == count * records.CELL.size, "proposal count")
        propose(source, target, words)
        args.require_complete = True
        complete = records.audit(target, args, refs)
        for key in ("blocks", "program_hash", "steps"):
            need(original[key] == complete[key], "different " + key)
        for name, row in original["records"].items():
            verified = complete["records"][name]
            need(verified["complete"] == verified["rows"] == row["rows"], "incomplete " + name)
        trace = traces(runner, [source, target], root, original["steps"])
        need(original["sha256"] == digest(source) == digest(archive) and complete["sha256"] == digest(target)
             and digest(runner) == runner_id, "inputs changed")
        return dict(source_sha256=original["sha256"], runner_sha256=runner_id, blocks=original["blocks"],
                    steps=original["steps"], equal_trace_sha256=trace, proposed_outputs=count,
                    proposals_sha256=hashlib.sha256(words).hexdigest(), original_complete=False,
                    scope="Local alternative memory only. Prover memory unknown.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("pie", type=Path, nargs="+")
    args = parser.parse_args()
    for path in args.pie:
        print(json.dumps(check(path, args.runner), sort_keys=True))


if __name__ == "__main__":
    main()
