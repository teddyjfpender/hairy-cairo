"""Run the proof-gated portfolio. Optional real workloads use prepared offline packages."""

import argparse
import json
import shutil
from pathlib import Path

import campaign_cases
from campaign_bench import read, run, summary


def variants(root):
    extra_cases(root)
    for old, new in (
        ("lanes62", "dispatch"),
        ("prices", "intermediate"),
        ("prices", "qualified"),
    ):
        shutil.copytree(root / old, root / new)
        for stage in ("train", "check"):
            shutil.copy(root / f"{old}-{stage}.json", root / f"{new}-{stage}.json")
        file = root / new / "Scarb.toml"
        file.write_text(file.read_text().replace(old, new))
        file = root / new / "src/lib.cairo"
        code = file.read_text()
        if new == "dispatch":
            code = (
                code.replace(
                    "data & MASK.into()",
                    "core::traits::BitAnd::bitand(data, MASK.into())",
                )
                .replace(
                    "data / RADIX.into()", "core::traits::Div::div(data,RADIX.into())"
                )
                .replace("i < hi", "i != hi")
            )
        elif new == "qualified":
            code = code.replace(
                "(factor * price) / Q",
                "core::traits::Div::div(core::traits::Mul::mul(price,factor),Q)",
            )
        else:
            code = code.replace(
                "(factor * price) / Q", "let gross: u256 = price * factor; gross / Q"
            )
        file.write_text(code)


def extra_cases(root):
    for name, shift, expr in [
        ("split128", 128, "value / SCALE"),
        ("split160", 160, "core::traits::Div::div(value, SCALE)"),
        ("split192", 192, "return value / SCALE;"),
    ]:
        package = root / name
        shutil.copytree(root / "prices", package)
        manifest = package / "Scarb.toml"
        manifest.write_text(manifest.read_text().replace("prices", name))
        (package / "src/lib.cairo").write_text(f"""const SCALE: u256 = {1 << shift};
fn scale_down(value: u256) -> u256 {{ {expr} }}
#[starknet::contract]
mod Test {{
    #[storage]
    struct Storage {{}}
    #[external(v0)]
    fn quote(self: @ContractState, x:u256) -> u256 {{ super::scale_down(x) }}
}}
""")
        for part, xs in [
            ("train", [0, 1 << shift, 2**200 + 7]),
            ("check", [1, 2**shift - 1, 2**128 - 1, 2**128, 2**256 - 1]),
        ]:
            calls = []
            for x in xs:
                y = x >> shift
                calls.append(
                    {
                        "name": "quote",
                        "caller": 11,
                        "address": 12345,
                        "calldata": [str(x % 2**128), str(x >> 128)],
                        "expect": [str(y % 2**128), str(y >> 128)],
                    }
                )
            (root / f"{name}-{part}.json").write_text(json.dumps({"calls": calls}))


def abi(root, name):
    return [
        "--scenario",
        root / f"{name}-train.json",
        "--check",
        root / f"{name}-check.json",
    ]


def book_inputs(root):
    return [
        a
        for name in ("book", "trade", "rollback", "levels", "fifo", "mixed")
        for a in (
            "--scenario" if name in ("book", "trade") else "--check",
            root / (name + ".json"),
        )
    ]


def audit(pkg, out, inputs=()):
    r = read(out / "result.json")
    slot = "experimental_choices" if inputs else "choices"
    sha = r[slot]["fastest"]
    if sha == r["baseline"]["sha"]:
        raise ValueError("No eligible change to certify")
    cmd = ["audit", pkg, out / "frontier" / sha, *inputs]
    if inputs:
        run(*cmd, "--prove", out / "lean")
        cmd += ["--recheck", out / "lean"]
    run(*cmd, "--report", out / "audit.json")
    record = read(out / "audit.json")
    if not record["lean"] or not (inputs or record["sierra"]):
        raise ValueError("missing proof")
    return {"result": summary(out), "audit": record}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--ekubo", type=Path)
    parser.add_argument("--book", type=Path)
    parser.add_argument("--scenarios", type=Path)
    parser.add_argument("--kernels-only", action="store_true")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True)
    root = out / "fixtures"
    campaign_cases.cases(root)
    variants(root)
    records = {}
    for name in (
        "split128",
        "split160",
        "split192",
        "lanes62",
        "lanes43",
        "lanes31",
        "dispatch",
        "intermediate",
        "qualified",
        "prices",
        "loan",
    ):
        run(
            "run",
            root / name,
            "--class-name",
            name + "_Test",
            *abi(root, name),
            "--require-lean",
            "--require-sierra",
            "--trials",
            "3",
            "-o",
            out / name,
        )
        records[name] = audit(root / name, out / name)
        (out / "proofs.json").write_text(json.dumps(records, indent=2) + "\n")
    if args.kernels_only:
        return
    if args.ekubo:
        inputs = abi(root, "ekubo")
        run(
            "run",
            args.ekubo,
            "--class-name",
            "ekubo_Core",
            *inputs,
            "--storage-model",
            "--rule",
            "forward-map-read",
            "-o",
            out / "map",
        )
        records["map"] = audit(args.ekubo, out / "map", inputs)
    if args.book and args.scenarios:
        inputs = book_inputs(args.scenarios)
        run(
            "run",
            args.book,
            "--class-name",
            "clober_cairo_BookManager",
            *inputs,
            "--storage-model",
            "--rule",
            "reuse-projection",
            "--rule",
            "reuse-bitmap",
            "--weight",
            "make=2",
            "--weight",
            "claim=1",
            "--weight",
            "take=1",
            "--weight",
            "cancel=1",
            "-o",
            out / "book",
        )
        records["book"] = audit(args.book, out / "book", inputs)
    (out / "proofs.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    main()
