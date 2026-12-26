"""Exercise the pinned multisig projection, including mutations, without an external package.

Supply --manifest and --runner to compare the projection to a fresh release and stock execution.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from oz_multisig import IDENTITY, REVISION, SCENARIO, SOURCE, STOCK, registry, scenario, selectors  # noqa: E402
from registry_history import INFO, SIGNER, UNAUTHORIZED, actions, check_history, history  # noqa: E402
from storage_layout import decode, digest, encode, require  # noqa: E402

# Measured by the --profile oz-multisig command in docs/reference/storage-layout.md.
# The projection covers every field, key, call, step count, effect and committed signer list.
PROJECTION = "763344bfcfcd59605d82d623c589b16a7c4ce1052798d0b450e47a0a5971c44c"
STEPS = (995, 58, 61, 48, 58, 554, 58, 59, 640, 58, 61, 381, 61, 59, 189, 58)


def effect(op):
    """Synthesize the runner's row shape. The unobserved gas counters are placeholders."""
    match op:
        case ("read", key, value):
            return ["StorageRead", "0", "0", key, "0", "0", value]
        case ("write", key, value):
            return ["StorageWrite", "0", "0", key, value, "0", "0"]
        case ("context",):
            return ["GetExecutionInfo", "0", "0", "0"]
        case ("event", keys, data):
            return ["EmitEvent", "0", keys, data, "0", "0"]
        case _:
            raise ValueError(f"unexpected operation {op}")


def fixture(slots, names):
    state = dict.fromkeys(slots, 0)
    rows = []
    for (request, ops, _), steps in zip(history(), STEPS, strict=True):
        ctx = dict(format="o2-execution-context/v1", contract_address=str(request["address"]),
                   caller_address=str(request["caller"]), entry_point_selector=names[request["name"]])
        rows.append(dict(name=request["name"], execution_context=ctx, steps=steps,
                         status="panic" if "probe_status" in request else "success",
                         values=list(map(str, request.get("expect", [UNAUTHORIZED]))),
                         effects=[effect(op) for op, _ in actions(ops, slots, names, state)]))
        rows[-1]["syscalls"] = dict(Counter(e[0] for e in rows[-1]["effects"]))
    return dict(calls=rows)


def projection(fields, slots, calls):
    require(digest(encode([fields, slots, calls])) == PROJECTION, "projection differs from the release measurement")
    first, after, final = (calls[i]["post"] for i in (0, 11, 15))
    require(first["packed"] == after["packed"] == "8589934595" and first["signers"] == ["11", "22", "33"]
            and after["signers"] == final["signers"] == ["22", str(SIGNER), "33"]
            and final["packed"] == "4294967299", "signer rotation or final quorum differs")


def mutate(report, slots, names):
    def refuse(i, reason, change):
        wrong = deepcopy(report)
        change(wrong["calls"][i])
        try:
            check_history(wrong, slots, names)
        except ValueError as error:
            require(f"call {i} " in str(error) and reason in str(error), f"unexpected rejection: {error}")
            return
        raise ValueError(f"accepted changed call {i} ({reason})")

    def replace(index, column, value):
        def edit(row):
            row["effects"][index][column] = value

        return edit

    refuse(3, "context", lambda row: row["execution_context"].update(caller_address="12345"))
    refuse(3, "outcome", lambda row: row.update(status="success"))
    refuse(3, "outcome", lambda row: row.update(values=[]))
    refuse(5, "effect", replace(4, 4, "2"))
    refuse(8, "effect", replace(6, 4, "3"))
    refuse(8, "effect", replace(9, 4, str(SIGNER)))
    refuse(11, "effect", replace(7, 3, slots[INFO]["cells"][0]["key"]))
    refuse(11, "effect", lambda row: row["effects"][-1][2].reverse())
    refuse(11, "effect", lambda row: row["effects"].reverse())
    refuse(14, "effect", replace(3, 4, "8589934595"))
    refuse(14, "effect count", lambda row: row["effects"].pop())
    refuse(15, "effect", replace(0, 6, "8589934595"))


def exercise(work, args):
    release = decode((ROOT / "bench/ecosystem/sources.json").read_bytes())
    source = release["repositories"]["OpenZeppelin/cairo-contracts"]
    require(source["rev"] == REVISION and source["tree_sha256"] == SOURCE, "release changed")
    fields, slots = registry(work, args.oracle)
    names = selectors(work, args.oracle)
    report = fixture(slots, names)
    require(digest(scenario()) == SCENARIO, "scenario changed")
    projection(fields, slots, check_history(report, slots, names))
    mutate(report, slots, names)

    def cli(manifest, *opts, reject=None):
        cmd = [sys.executable, "-I", ROOT / "tools/storage_layout.py", manifest, "--profile", "oz-multisig",
               "--oracle", args.oracle, "--runner", args.runner, *opts]
        result = subprocess.run(cmd, cwd=work, text=True, capture_output=True, timeout=120)
        if reject:
            require(result.returncode == 1 and not result.stdout and result.stderr.startswith("[OBL-STORAGE-LAYOUT]")
                    and reject in result.stderr, f"expected rejection {reject}: {result.stderr[:300]}")
            return None
        require(result.returncode == 0, f"profile failed: {result.stderr[:300]}")
        return decode(result.stdout)

    wrong = work / "Scarb.toml"
    wrong.write_text('[package]\nname = "openzeppelin"\n')
    cli(wrong, reject="OpenZeppelin tree differs")
    cli(wrong, "--class", wrong, "--casm", wrong, reject="unexpected multisig class pair")
    cli(wrong, "--key", "signers:0", reject="fixed keys and calls")
    (work / "extra\nentry").write_text("")
    cli(wrong, reject="regular OpenZeppelin source tree")
    print("Multisig projection and mutation controls passed on the recorded case.")
    if args.manifest:
        actual = cli(args.manifest.resolve())
        obs = actual["observations"]
        require(actual["format"] == "hc-oz-multisig/v1" and actual["production"] is False
                and actual["identity"] == IDENTITY and obs["input_sha256"] == SCENARIO
                and obs["stock_sha256"] == STOCK, "multisig identity differs")
        projection(actual["fields"], actual["slots"], obs["calls"])
        print("Fresh multisig release and stock execution matched the same projection.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    args = parser.parse_args()
    args.oracle, args.runner = args.oracle.resolve(), args.runner.resolve()
    try:
        with TemporaryDirectory() as tmp:
            exercise(Path(tmp).resolve(), args)
    except (ValueError, TypeError, KeyError, IndexError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-STORAGE-LAYOUT] {error}")
