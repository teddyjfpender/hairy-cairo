"""Close and audit the original Payment class proof on its literal image.

The class and CASM must match the pinned original pair. Use --keep NEW_DIR
for an importable proof and generated modules. See MeteredPaymentKernel.md.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import metered_payment_kernel as generate  # noqa: E402
import test_metered_payment as payment  # noqa: E402
import test_metered_payment_class as profile  # noqa: E402
from check_class_binding import require  # noqa: E402

THEOREM = "MeteredPayment.Original.closed"
STATIC = "MeteredPayment.Original.static_checks"
FLAGS = (*payment.FLAGS, "-DElab.async=false")


def _audit(source, output):
    """Require an audit for each public theorem, including generated subgoals."""
    pattern = (r"'([.\w]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
               r"does not depend on any axioms)")
    observed = {}
    for name, items in re.findall(pattern, output.decode()):
        used = {item.strip() for item in items.split(",") if item.strip()}
        require(used <= payment.AXIOMS, f"unexpected transitive assumptions of {name}")
        observed[name] = sorted(used)
    for name in re.findall(r"^theorem ([.\w]+)", source, flags=re.M):
        require(any(key.endswith("." + name) for key in observed), f"missing proof audit for {name}")
    return observed


def verify_kernel(lean, env, work):
    """After verify_class, close its static premise using the same private Lean path.

    This proves a theorem about the literal Original.contract. The caller still
    owns the file pins and comparison to the authenticated compiler projection.
    """
    work = work.resolve()
    require(Path(env["LEAN_PATH"].split(os.pathsep)[0]).resolve() == work,
            "expected a private build directory first on the Lean path")
    env = dict(env, LEAN_NUM_THREADS="1")
    observed = {}

    def build(suffix, generated=None):
        name = generate.PREFIX + suffix
        directory = TOOLS if generated is None else work
        file = directory / f"{name}.lean"
        if generated is not None:
            file.write_text(generated, encoding="utf-8")
        output = payment.lean_run([lean, *FLAGS, "-o", work / f"{name}.olean", file.name], env, directory)
        observed.update(_audit(file.read_text(encoding="utf-8"), output))

    def extract(suffix):
        return payment.lean_run([lean, *FLAGS, "--run", generate.PREFIX + suffix + ".lean"], env, TOOLS)

    for suffix in ("Bounds", "Index", "State", "Return", "Branch", "Equation", "Tick"):
        build(suffix)
    words, lengths = generate.numbers(extract("Data"))
    build("Image", generate.image(words))
    for suffix in ("CPU", "Traverse", "Exit"):
        build(suffix)
    for name, source in generate.paths(lengths):
        build(name, source)
    for entry, line in zip(generate.GOALS, extract("Explore").splitlines(), strict=True):
        for name, source in generate.flow(*entry, generate.numbers(line)):
            build(name, source)
    build("")
    build("Client")
    expected = {THEOREM, STATIC, generate.PREFIX + ".constructed"}
    expected.update(generate.PREFIX + "." + label + ".good" for label, _, _ in generate.GOALS)
    expected.update("PaymentKernelClient." + name for name in
                    ("settled", "denied", "final_word", "omitted", "bad_step"))
    require(expected <= observed.keys(), f"missing proof audits: {sorted(expected - observed.keys())}")
    return {
        "format": "hc-metered-payment-kernel/v1", "status": "proved",
        "theorem": THEOREM, "type": "MeteredPayment.Original.Verified",
        "static_theorem": STATIC, "conditional_on_static_checks": False,
        "axioms": {name: observed[name] for name in (THEOREM, STATIC)},
        "route_count": len(generate.ROUTES), "flow_entries": len(generate.GOALS),
        "scope": "original_payment_cairoTesting222",
    }


@contextmanager
def _workspace(keep):
    if keep is None:
        with tempfile.TemporaryDirectory() as folder:
            yield Path(folder).resolve()
    else:
        keep.mkdir(mode=0o700)
        yield keep.resolve()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for flag in ("casm", "vm-root", "oracle"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--keep", type=Path, metavar="NEW_DIR", help="retain proof modules privately")
    args = parser.parse_args()
    try:
        payment.frozen(args.source, args.casm)
        with _workspace(args.keep) as work:
            lean, env = payment.prepare(args.vm_root.resolve(), work, payment.ROOTS, payment.VM_PIN)
            payment.build_abi(lean, env, work)
            payment.build_payment(lean, env, work)
            prior = profile.verify_pair(args, lean, env, work)
            report = dict(verify_kernel(lean, env, work), profile=prior)
            if args.keep:
                (work / "lean-path.txt").write_text(env["LEAN_PATH"] + "\n", encoding="utf-8")
                (work / "toolchain.txt").write_text(env["ELAN_TOOLCHAIN"] + "\n", encoding="utf-8")
    except (ValueError, KeyError, IndexError, OSError, subprocess.SubprocessError) as exc:
        print("[OBL-PAYMENT-KERNEL]", " ".join(str(exc).split()), file=sys.stderr)
        return 1
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
