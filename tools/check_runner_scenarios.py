"""Run local contract scenarios against classes built with the pinned oracle."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_metered import build as optimize  # noqa: E402

PROBE = """
#[feature("corelib-internal-use")]
fn constructor(_data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let i = core::starknet::get_execution_info();
    array![i.entry_point_selector].span()
}

#[feature("corelib-internal-use")]
fn observed(_data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let i = core::starknet::get_execution_info();
    array![i.entry_point_selector, i.caller_address.into(), i.contract_address.into(),
           i.tx_info.transaction_hash, i.block_info.block_number.into(),
           i.block_info.block_timestamp.into()].span()
}

#[feature("corelib-internal-use")]
fn other(data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let i = core::starknet::get_execution_info();
    if !data.is_empty() { panic(array![i.entry_point_selector]); }
    array![i.entry_point_selector].span()
}
"""


def require(ok, message):
    if not ok:
        raise ValueError(f"[RUNNER] {message}")


def command(*args, reject=()):
    done = subprocess.run(args, text=True, capture_output=True, timeout=180)
    if reject:
        require(done.returncode == 1 and not done.stdout and all(x in done.stderr for x in reject),
                f"expected {reject} in error, got {done.returncode} {done.stderr}")
    else:
        require(done.returncode == 0, f"{args}: {done.stderr}")
    return done.stdout


@dataclass
class Class:
    file: Path
    stock: Path
    decoded: Path
    selectors: dict

    def run(self, runner, calls, *, candidate=None, reject=(), **options):
        scenario = self.decoded / "scenario.json"
        scenario.write_text(json.dumps(dict(calls=calls, **options)))
        flags = ["--casm", candidate] if candidate else []
        out = command(runner, "contract", self.decoded / "input.sierra.json", "--class", self.file,
                      "--stock", self.stock, "--entry-costs", self.decoded / "input.entries.json",
                      "--scenario", scenario, *flags, reject=reject)
        if not reject:
            return json.loads(out)


def build(oracle, root, name, source, entries):
    src, sierra, cls, stock = [root / f"{name}.{x}" for x in ("cairo", "json", "class.json", "stock.json")]
    src.write_text(source)
    command(oracle, "compile", src, "-o", sierra)
    flags = []
    for kind, methods in entries.items():
        for method in methods:
            flags.extend(("--entry", f"{kind}:{name}::{name}::{method}"))
    command(oracle, "class-pack", sierra, "-o", cls, *flags)
    command(oracle, "class-casm", cls, "-o", stock)
    command(oracle, "class-inputs", cls, "-o", root / name)
    table = json.loads(stock.read_bytes())["entry_points_by_type"]
    selectors = {method: str(int(row["selector"], 0)) for kind, names in entries.items()
                 for method, row in zip(names, table[kind.upper()], strict=True)}
    return Class(cls, stock, root / name, selectors)


def context(args, root):
    probe = build(args.oracle, root, "probe", PROBE,
                  {"constructor": ["constructor"], "external": ["observed", "other"]})
    s = probe.selectors
    require(len(set(s.values())) == 3, "dispatch rows must differ")
    wide = (1 << 128) - 1
    calls = [
        dict(name="constructor", caller=11, address=77, calldata=[], expect=[s["constructor"]]),
        dict(name="observed", caller=12, address=77, calldata=[], block=57, timestamp=63,
             transaction_hash=str(wide), signature=[str(wide), 7],
             expect=[s["observed"], 12, 77, hex(wide), 57, 63]),
        dict(name="other", caller=13, address=77, calldata=[], expect=[s["other"]]),
        dict(name="other", caller=13, address=77, calldata=[str(wide), 0],
             status="panic", expect=[s["other"]]),
        dict(name="observed", caller=14, address=77, calldata=[], expect=[s["observed"], 14, 77, 0, 0, 0]),
    ]
    rows = probe.run(args.runner, calls, include_effects=True)["calls"]
    _, bundle, _ = optimize(args, probe.decoded / "input.sierra.json", probe.decoded,
                            entries=probe.decoded / "input.entries.json")
    paired = probe.run(args.runner, calls, include_effects=True, candidate=bundle / "output.ir.json")
    for call, row, pair in zip(calls, rows, paired["calls"], strict=True):
        for metric in ("steps", "memory_holes"):
            pair[metric], _ = pair[metric]
        require(pair == row, "paired execution differs from stock")
        want = dict(format="o2-execution-context/v1", contract_address="77",
                    caller_address=str(call["caller"]), entry_point_selector=s[call["name"]],
                    block_number=str(call.get("block", 0)), block_timestamp=str(call.get("timestamp", 0)),
                    transaction_hash=str(call.get("transaction_hash", 0)),
                    signature=list(map(str, call.get("signature", []))))
        require(row.pop("execution_context") == want, "wrong execution context")
        require([r[0] for r in row.pop("effects")] == ["GetExecutionInfo"], "missing context request")
    require(rows == probe.run(args.runner, calls)["calls"], "unexpected change in compact output")
    calls[3]["calldata"][0] = wide
    probe.run(args.runner, calls, reject=("calls[3].calldata[0]", "u64", "quoted decimal or hexadecimal"))


def main():
    parser = argparse.ArgumentParser()
    for tool in ("hc", "oracle", "check", "runner", "opt"):
        parser.add_argument(tool, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-scenarios-") as directory:
        context(args, Path(directory))
    print("contract scenarios passed")


if __name__ == "__main__":
    main()
