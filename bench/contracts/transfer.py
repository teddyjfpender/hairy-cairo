"""Replay source-level hash trials on pinned provably.fast baselines. See TRANSFER.md."""

import argparse
import hashlib
import re
import shutil
import subprocess as sp
from pathlib import Path

crates = {
    "falcon": "falcon_512",
    "falcon1024": "falcon_1024",
    "mldsa": "ml_dsa_44",
    "mldsa87": "ml_dsa_87",
}
PINS = {
    "mldsa87": "23d05d6a2412000db2e70a804f5b6cc5a063449a",
    "falcon": "bece5c07eeea5784e570c01108ec000d2d04ae40",
    "falcon1024": "bf7fd8785a189164d638e7f7c11d261c9e864d56",
    "mldsa": "78c83599f57ecb28847ba3ebc4528598318129b8",
}


def bench(d, x, out):
    n = crates[x]
    pkg = "pq_accounts" if x == "mldsa87" else "pqbench_" + n
    key = (
        "::bench_"
        if x == "mldsa87"
        else ("::bench_shake::bench_" if x == "falcon" else "::bench::bench_")
    )
    with out.open("w") as f:
        sp.run(
            ["snforge", "test", "-p", pkg, key, "--detailed-resources"],
            cwd=d,
            stdout=f,
            stderr=sp.STDOUT,
            check=True,
        )


def batch(s, width):
    start = s.index("    for rc in ROUND_CONSTANTS.span() {")
    a = s.index("\n", start)
    b = s.index("\n    }\n    let [hc0,", a)
    body = s[a:b]
    assert "let rc = *rc;" in body
    code = (
        "    let mut hc_constants = ROUND_CONSTANTS.span();\n"
        f"    while let Some(hc_chunk) = hc_constants.multi_pop_front::<{width}>() {{\n"
    )
    code += (
        "        let ["
        + ", ".join(f"hc_{i}" for i in range(width))
        + "] = (*hc_chunk).unbox();"
    )
    for i in range(width):
        code += (
            "\n        {"
            + body.replace("let rc = *rc;", f"let rc = hc_{i};")
            + "\n        };"
        )
    assert 24 % width == 0
    return s[:start] + code + s[b:]


def unroll(s):
    a = s.index("        while k != 8 {")
    b = s.index("\n        }", a)
    body = s[s.index("\n", a) : b].replace("            k += 1;", "")
    assert "DivRem::div_rem" in body
    return s[:a].replace("        let mut k = 0;\n", "") + body * 8 + s[b + 10 :]


def narrow(s):
    a = s.index("let two64:", s.index("fn keccak_f1600("))
    b = s.index("\n    s\n}", a)
    names = [f"hc{i}" for i in range(25)]
    body = s[a:b].replace(
        "let mut s = state;",
        "let ["
        + ", ".join(names)
        + "] = state;\n    let mut s: [u64; 25] = ["
        + ", ".join(i + ".try_into().unwrap()" for i in names)
        + "];",
    )
    body = re.sub(r"\(MASK64 - (b\d+)\)", r"(~\1)", body)
    body += (
        "\n    let ["
        + ", ".join(names)
        + "] = s;\n    ["
        + ", ".join(i + ".into()" for i in names)
        + "]"
    )
    s = s[:a] + body + s[b + 6 :]
    s = s.replace("const ROUND_CONSTANTS: [u128;", "const ROUND_CONSTANTS: [u64;")
    begin = s.index("fn rotl(")
    end = s.index("\n}", begin)
    impl = """fn rotl(x: u64, pow: felt252, div: NonZero<u64>) -> u64 {
    let (hi, lo) = DivRem::div_rem(x, div);
    let v: felt252 = hi.into() + lo.into() * pow;
    v.try_into().unwrap()"""
    s = re.sub(
        r"(0x[0-9a-f]+), two64\)",
        lambda m: m[1] + ", " + hex(2**64 // int(m[1], 16)) + ")",
        s,
    )
    return s[:begin] + impl + s[end:]


def generate(x, src, d, short):
    n = crates[x]
    p = Path("crates") / n / "src"
    f = p / ("hashing/shake256.cairo" if x == "falcon" else "keccak.cairo")
    shutil.copytree(
        src, d, ignore=shutil.ignore_patterns(".git", "target", "snfoundry_trace")
    )
    s = (src / f).read_text()
    if x == "mldsa":
        if (
            not short
            or hashlib.sha256(short.read_bytes()).hexdigest()
            != "aa2766e811e499d30c944ecc8ef1b0df64853f4bec4b88183d1de209468a1d54"
        ):
            raise ValueError(
                "provide the pinned hash_workload.py candidate via --short"
            )
        shutil.copyfile(short, d / p / "short.cairo")
        (d / p / "lib.cairo").write_text(
            (src / p / "lib.cairo").read_text() + "\nmod short;\n"
        )
        verify = (src / p / "verify.cairo").read_text()
        call = "shake256(h_input.span(), C_TILDE_BYTES)"
        if verify.count(call) != 1:
            raise ValueError("unexpected challenge call")
        (d / p / "verify.cairo").write_text(
            verify.replace(call, "crate::short::" + call)
        )
    if x.startswith("ml"):
        s = unroll(s)
    s = narrow(s).replace(
        "    let two64: NonZero<u128> = 0x10000000000000000_u128.try_into().unwrap();\n",
        "",
    )
    (d / f).write_text(batch(s, 4))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=PINS)
    parser.add_argument("source", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--short", type=Path)
    args = parser.parse_args()
    x = args.family
    src = args.source.resolve()
    work = args.work.resolve()

    def git(*args):
        return sp.check_output(["git", *args], cwd=src, text=True).strip()

    if (
        work.is_relative_to(src)
        or git("rev-parse", "HEAD") != PINS[x]
        or git("status", "--porcelain")
        or Path(git("rev-parse", "--show-toplevel")) != src
    ):
        parser.error("use a clean pinned checkout and a fresh external work directory")
    work.mkdir()
    original = work / "original"
    candidate = work / "candidate"
    shutil.copytree(
        src,
        original,
        ignore=shutil.ignore_patterns(".git", "target", "snfoundry_trace"),
    )
    generate(x, original, candidate, args.short)
    for d in (original, candidate):
        log = work / (d.name + ".bench")
        bench(d, x, log)
        values = {}
        for line in log.read_text().splitlines():
            hit = re.search(
                r"::bench_(baseline|validate|verify)_([a-z0-9_]+) .*l2_gas: ~([0-9]+)",
                line,
            )
            if hit and not hit[2].endswith("_direct"):
                if hit[1] in values:
                    raise ValueError("ambiguous fixture")
                values[hit[1]] = int(hit[3])
        print(
            d.name,
            values["validate" if x == "mldsa87" else "verify"] - values["baseline"],
        )
    sp.run(["scarb", "build", "-p", "pq_accounts"], cwd=candidate, check=True)
    sp.run(["snforge", "test", "-p", "pqbench_" + crates[x]], cwd=candidate, check=True)
    if x == "mldsa87":
        sp.run(["snforge", "test", "-p", "pq_accounts"], cwd=candidate, check=True)


if __name__ == "__main__":
    main()
