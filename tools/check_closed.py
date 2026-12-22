"""End-to-end nominal equality, version policy and publication regressions.

This suite runs actual compilers. It never derives the candidate's expected
answer from the reference compiler. For a known divergence it reuses the
wrong Sierra as input to both native backends, checks the complete receipts
and the VM executions, then requires both source verdicts to reject it.

The release gate runs the Cairo 2.22.0 profile. --legacy ORACLE_219 also runs
the legacy 2.19.6 profile and its known divergences (make legacy-2.19.6).
"""

from __future__ import annotations

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "conformance" / "probes" / "equality"
sys.path.insert(0, str(ROOT / "tools"))
import ocaml_execution  # noqa: E402

LEGACY = "2.19.6"
CURRENT = "2.22.0"
ALLOW = "--allow=snapshot-constant-2.19.6"
SIERRA, CASM, CERT, RUN = "program.sierra.json", "program.casm.json", "program.cert.json", "execution.json"
LIR, PROOF, RECEIPT = "program.lir.json", "program.lir-cert.json", "source-receipt.json"
LOG = {"accepted": 0, "rejected": 0, "shared": 0, "ocaml": 0}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def data(path):
    return json.loads(path.read_bytes())


def save(path, doc):
    path.write_text(json.dumps(doc, separators=(",", ":")) + "\n", encoding="utf-8")
    return path


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def observations(values):
    return {"status": "success", "values": [str(int(b)) for b in values]}


def projected(width, inverted):
    """Build the truth table without using a compiler to choose the answers."""
    maximum = (1 << width) - 1
    left = f"Point {{ tail: {maximum}, head: 0, payload: 1 }}"
    right = f"Point {{ payload: 2, head: {maximum}, tail: 0 }}"
    op = "!=" if inverted else "=="
    # Cross-field projections make identical records compare unequal and
    # distinct records compare equal before the optional method negation.
    expressions = ["VIA_IMPL", "VIA_TRAIT", "VIA_OPERATOR", f"{left} == {left}",
                   f"{left} != {right}", f"{left} != {left}", f"@{left} == @{right}",
                   f"@{left} != @{right}", f"@{left} == @{left}", f"@{left} != @{left}"]
    same, different = not inverted, inverted
    expected = [same, different, same, different, different, same, same, different, different, same]
    source = f"""#[derive(Copy, Drop)]
struct Point {{ head: u{width}, payload: u{width}, tail: u{width} }}
impl ComparePoint of PartialEq<Point> {{
    const fn eq(lhs: @Point, rhs: @Point) -> bool {{ lhs.tail {op} rhs.head }}
}}
const VIA_IMPL: bool = ComparePoint::eq(@{left}, @{right});
const VIA_TRAIT: bool = PartialEq::eq(@{left}, @{left});
const VIA_OPERATOR: bool = {left} == {right};
fn main() -> ({", ".join(["bool"] * len(expressions))}) {{
    ({", ".join(expressions)})
}}
"""
    return source, expected


class Suite:
    def __init__(self, args, version, oracle, folder, lean_vm=None):
        self.hc, self.check, self.vm = args.rust, args.checker, args.ocaml
        self.lean_vm = lean_vm
        self.oracle, self.version = oracle, version
        self.where = folder / version
        self.where.mkdir()
        self.env = {k: v for k, v in os.environ.items()
                    if k not in {"HC_CORELIB", "HC_SCARB_METADATA", "HC_ORACLE"}}
        self.env.update(HC_CHECK=str(args.checker), HC_HS=str(args.hs))
        require(self.run(oracle, "version").strip() == f"cairo-lang {version}", "wrong oracle pin")

    def run(self, *args, error=None, replay=False, reference=False):
        env = dict(self.env, HC_ORACLE=str(self.oracle) if reference else "/nonexistent/oracle")
        if replay:
            env["HC_HS"] = "/nonexistent/frontend"
        result = subprocess.run(args, text=True, capture_output=True, env=env, timeout=90)
        message = f"{args} returned {result.returncode}: {result.stderr} {result.stdout}"
        if error is None:
            require(result.returncode == 0, message)
        else:
            require(result.returncode == 1 and error in result.stderr, message)
            require(not result.stdout, f"rejection emitted evidence for {args}")
            LOG["rejected"] += 1
        return result.stdout

    def compare(self, src, mode, first, second, verdict, reason, *options):
        a = save(self.where / "candidate.json", first)
        b = save(self.where / "reference.json", second)
        cmd = [self.check, "source-compare", self.version, mode, src, a, b, *options]
        r = subprocess.run(cmd, text=True, capture_output=True, timeout=15)
        require(r.returncode == int(not verdict), f"{cmd}: {r.stderr} {r.stdout}")
        report = json.loads(r.stdout)
        require(report["accepted"] is verdict and report["reason"] == reason
                and report["production"] is False and report["source_sha256"] == digest(src)
                and report["scope"] == "observations-only", f"wrong verdict: {report}")
        return report

    def validate(self, src, folder, *, execution=None, error=None):
        extra = ["--lir", folder / LIR, folder / PROOF] if (folder / LIR).exists() else []
        out = self.run(self.check, "source-check", self.version, src, folder / SIERRA,
                       folder / CASM, folder / CERT, execution or folder / RUN,
                       *extra, "--no-gas", "--json", error=error, replay=True)
        return json.loads(out) if error is None else None

    def build(self, src, pipeline, *, error=None):
        bundle = self.where / f"{src.stem}-{pipeline}"
        self.run(self.hc, "compile-closed", src, "--target-cairo", self.version,
                 "--pipeline", pipeline, "-o", bundle, error=error, reference=pipeline == "upstream")
        if error:
            require(not bundle.exists(), f"{src}: published a rejected bundle")
            return None
        self.run(self.hc, "verify-closed", bundle, "--against", src, "--pipeline", pipeline,
                 "--target-cairo", self.version, replay=True)
        report = data(bundle / RECEIPT)
        require(report["production"] is False and report["format"] == "hc-check/source-closed/v1"
                and report["compatibility"] == "not-assessed" and report["producer_provenance"] == "not-attested"
                and ("lir_sha256" in report) == (pipeline == "native"), "incorrect evidence level")
        require(report["source_sha256"] == digest(src) and report["upstream"] == f"cairo-lang-{self.version}",
                "source binding failure")
        for name, key in [(SIERRA, "sierra"), (CASM, "casm"), (CERT, "certificate")]:
            require(report["backend"][f"{key}_sha256"] == digest(bundle / name), f"bad binding: {key}")
        LOG["accepted"] += 1
        return bundle

    def run_vm(self, src, folder, width, *, error=None):
        answer = json.loads(self.run(self.oracle, "run", folder / SIERRA, "--no-gas"))
        require(answer["status"] == "success" and len(answer["values"]) == width, "invalid VM outcome")
        image = data(folder / RUN)
        require(image["steps"] + 1 == answer["resources"]["steps"], f"VM step count changed for {src}")
        blob = (folder / CASM).read_bytes()
        replays = {}
        if self.vm:
            replays["ocaml"] = ocaml_execution.execute(self.vm, blob)
        if self.lean_vm:
            replays["cairo-vm-lean"] = self.lean_vm.closed(blob)
        for engine, observed in replays.items():
            require(observed.observation(width)["values"] == answer["values"], f"{engine} output disagreement")
            require(observed.witness == image, f"{engine} relocated memory or step count differs")
            witness = self.where / f"{engine}.json"
            witness.write_bytes(observed.to_bytes())
            require(witness.read_bytes() == (folder / RUN).read_bytes(), f"{engine} witness bytes differ")
            verdict = self.validate(src, folder, execution=witness, error=error)
            if error is None:
                require(verdict == data(folder / RECEIPT), f"{engine} changed the source receipt")
            LOG[engine] = LOG.get(engine, 0) + 1
        if len(replays) == 2:
            require(replays["ocaml"].registers == replays["cairo-vm-lean"].registers,
                    f"{src}: register traces differ")
        return answer

    def wrong_translation(self, src, width):
        # Two real CASM producers, the same wrong Sierra. The typed backend
        # result and execution must succeed before the source judgement fails.
        a, b = (self.where / f"{src.stem}-{s}-wrong" for s in ["reference", "candidate"])
        a.mkdir()
        b.mkdir()
        self.run(self.oracle, "compile", src, "--no-gas", "-o", a / SIERRA)
        self.run(self.oracle, "casm", a / SIERRA, "--no-gas", "-o", a / CASM)
        self.run(self.oracle, "cert", a / SIERRA, "--claims", "registry", "-o", a / CERT)
        shutil.copyfile(a / SIERRA, b / SIERRA)
        self.run(self.hc, "compile", b / SIERRA, "--target-cairo", self.version, "--no-gas",
                 "--require-complete", "--require-typed", "--receipt", b / "typed.json",
                 "--cert-v1", b / CERT, "-o", b / CASM)
        require(data(b / "typed.json")["production"] is False, "typed receipt promoted")
        require(data(a / CASM)["bytecode"] == data(b / CASM)["bytecode"], "expected identical words")
        results = []
        for folder in (a, b):
            self.run(self.hc, "closed-witness", folder / CASM, "-o", folder / RUN)
            result = json.loads(self.run(self.check, "sierra-casm-run", folder / SIERRA, folder / CASM,
                                          folder / CERT, folder / RUN, "--no-gas", "--json"))
            require(result["scope"] == "closed-backend" and result["production"] is False, "bad replay")
            vm = self.run_vm(src, folder, width, error="OBL-SRC-VALUE")
            require(result["values"] == vm["values"], "wrong translation must really execute")
            self.validate(src, folder, error="OBL-SRC-VALUE")
            results.append(vm)
        for mode, options in [("strict-compatible", []), ("corrected", [ALLOW])]:
            verdict = self.compare(src, mode, *results, False, "OBL-SRC-VALUE", *options)
            require(verdict["agree"] and not verdict["candidate_correct"]
                    and not verdict["reference_correct"], "common wrong answer misclassified")
        LOG["shared"] += 1
        return results[0]

    def case(self, src, expected, divergent=False):
        evaluation = json.loads(self.run(self.check, "source-eval", self.version, src))
        require(evaluation["expected"] == expected and not evaluation["production"], f"wrong math: {src}")
        native = self.build(src, "native")
        require(data(native / RECEIPT)["result"] == expected, f"wrong native result: {src}")
        first = self.run_vm(src, native, len(expected))
        if divergent:
            self.build(src, "upstream", error="OBL-SRC-VALUE")
            second = self.wrong_translation(src, len(expected))
            self.compare(src, "strict-compatible", first, second, False, "OBL-SRC-COMPAT")
            report = self.compare(src, "corrected", first, second, True, ALLOW.split("=")[1], ALLOW)
            require(report["candidate_correct"] and not report["reference_correct"], "bad exception scope")
        else:
            reference = self.build(src, "upstream")
            second = self.run_vm(src, reference, len(expected))
            self.compare(src, "strict-compatible", first, second, True, "match")
        return native

    def static(self, src):
        self.run(self.check, "source-eval", self.version, src, error="OBL-SRC-STATIC: E2127")
        for side in ("native", "upstream"):
            self.build(src, side, error="OBL-SRC-STATIC: E2127")

    def declarations(self):
        text = (CASES / "runtime.cairo").read_text()
        src = self.where / "names.cairo"
        cases = ["const macro: bool = 2_u8 != 3_u8; fn main() -> bool { macro }"]
        for generated in ("BookCopy", "BookDrop"):
            cases += [text.replace("BookEquality", generated),
                      text.replace("fn main", f"const {generated}: bool = 1_u8 == 1_u8;\nfn main")]
        for source in cases:
            src.write_text(source)
            self.run(self.check, "source-eval", self.version, src, error="OBL-SRC-FRAGMENT")
            self.run(self.oracle, "compile", src, "--no-gas", "-o", self.where / "names.sierra.json",
                     error="E1013" if "macro" in source else "E2118")

    def typed_driver(self):
        path = self.where / "typed"
        path.mkdir()
        src, s, c, cert, receipt = (path / name for name in ("literal.cairo", SIERRA, CASM, CERT, "typed.json"))
        src.write_text("fn main() -> u8 { 42 }\n")
        typed = ["--target-cairo", self.version, "--require-complete", "--require-typed", "--receipt", receipt]
        self.run(self.hc, "compile-cairo", src, "-o", s, "--casm", c, "--no-gas", "--cert-v1", cert, *typed)
        checked = self.run(self.check, "sierra-casm-typed", s, c, cert, "--no-gas", "--json")
        require(checked.encode() == receipt.read_bytes(), "typed certificate not independently replayable")
        # Every rejection below must keep the last verified release intact.
        originals = {p: p.read_bytes() for p in (s, c, cert, receipt)}
        self.run(self.hc, "compile", s, "-o", c, "--no-gas", *typed, error="requires --cert-v1")
        self.run(self.hc, "compile", s, "-o", c, "--cert-v1", cert, *typed, error="requires --gas-meta")
        altered = self.where / "altered.sierra.json"
        for number, reason in [([1, [256]], "integer constant outside type range"),
                               ([0, [42]], "noncanonical BigInt sign")]:
            doc = data(s)
            arg, = [a for d in doc["type_declarations"] for a in d["long_id"]["generic_args"] if "Value" in a]
            arg["Value"] = number
            save(altered, doc)
            self.run(self.hc, "compile", altered, "-o", c, "--no-gas", "--cert-v1", cert,
                     *typed, error=reason)
            self.run(self.env["HC_HS"], "compile", altered, "-o", self.where / "unpublished.json",
                     "--no-gas", "--target-cairo", self.version, error=reason)
        # The literal guard now runs before Lean. Separately require a real
        # conditional proof that cannot be promoted to an all-functions proof.
        # main takes the returning arm, but expect_nonzero also accepts zero.
        conditional = ROOT / "conformance" / "corpus" / "unreachable_branch" / SIERRA
        self.run(self.hc, "compile", conditional, "-o", path / "conditional.casm.json", "--no-gas",
                 "--cert-v1", path / "conditional.cert.json", "--target-cairo", self.version,
                 "--require-complete", "--receipt", path / "conditional.receipt.json")
        self.run(self.hc, "compile", conditional, "-o", c, "--no-gas", "--cert-v1", cert, *typed,
                 error="OBL-AUTO-TYPE: statement 3: no typing rule for unsafe_panic")
        # Even an otherwise valid ordinary backend receipt is the wrong scope.
        proxy = self.where / "weaker-check"
        proxy.write_text('#!/bin/sh\nshift\nexec "$TEST_REAL_CHECK" sierra-casm-complete "$@"\n')
        proxy.chmod(0o700)
        self.env.update(HC_CHECK=str(proxy), TEST_REAL_CHECK=str(self.check))
        try:
            self.run(self.hc, "compile", s, "-o", c, "--no-gas", "--cert-v1", cert,
                     *typed, error="typed receipt does not match")
        finally:
            self.env["HC_CHECK"] = self.env.pop("TEST_REAL_CHECK")
        require(all(p.read_bytes() == original for p, original in originals.items())
                and not (self.where / "unpublished.json").exists(), "rejected driver changed outputs")

    def mutated(self, src, native):
        bad = self.where / "altered"
        shutil.copytree(native, bad)
        fresh = (bad / RECEIPT).read_bytes()
        for field, value in (("production", True), ("compatibility", "strict-compatible"),
                             ("producer_provenance", "attested")):
            save(bad / RECEIPT, {**data(native / RECEIPT), field: value})
            self.run(self.hc, "verify-closed", bad, "--against", src, "--target-cairo", self.version,
                     error="missing or different", replay=True)
        (bad / RECEIPT).write_bytes(fresh)
        for name in (SIERRA, CASM, LIR, PROOF, CERT, RUN, RECEIPT):
            path = bad / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            # Byte changes even with unchanged JSON require fresh evidence.
            result = subprocess.run(
                [self.hc, "verify-closed", bad, "--against", src, "--target-cairo", self.version],
                capture_output=True, timeout=20, text=True, env=self.env)
            require(result.returncode == 1 and not result.stdout and any(
                key in result.stderr for key in ["missing or different", "OBL-AUTO-RUN", "LIR:"]),
                f"accepted or unrelated failure for {name}: {result.stderr}")
            LOG["rejected"] += 1
            path.write_bytes(original)
        # Wrong nominal type with an unchanged debug name and wire size.
        doc = data(bad / SIERRA)
        enum = next(x["long_id"] for x in doc["type_declarations"] if x["long_id"]["generic_id"] == "Enum")
        enum["generic_args"][0]["UserType"]["id"][0] += 1
        save(bad / SIERRA, doc)
        (bad / LIR).unlink()
        self.validate(src, bad, error="OBL-SRC-ABI")
        # A no-LIR source verdict must also check declared Sierra properties.
        doc = data(native / SIERRA)
        enum = next(x for x in doc["type_declarations"] if x["long_id"]["generic_id"] == "Enum")
        enum["declared_type_info"]["zero_sized"] = True
        save(bad / SIERRA, doc)
        self.validate(src, bad, error="OBL-AUTO-TYPE: inconsistent or unsupported properties for Enum")
        shutil.copyfile(native / SIERRA, bad / SIERRA)
        image = data(bad / RUN)
        for mutation in ("steps", "saved", "stack", "word", "noncanonical"):
            doc = deepcopy(image)
            if mutation == "steps":
                doc["steps"] -= 1
            else:
                idx = {"saved": len(data(bad / CASM)["bytecode"]) + 1,
                       "stack": -1, "word": 1, "noncanonical": 0}[mutation]
                doc["memory"][idx] = "00" if mutation == "noncanonical" else str(int(doc["memory"][idx]) + 1)
            self.validate(src, bad, execution=save(self.where / "bad-memory.json", doc), error="OBL-AUTO-RUN")
        self.run(self.hc, "verify-closed", native, "--against", src, "--target-cairo", CURRENT,
                 error="OBL-SRC-STATIC", replay=True)
        # Preserve the ABI, types and all target evidence. Only the source projection changes.
        altered = self.where / "change.cairo"
        altered.write_text(src.read_text().replace("lhs.id == rhs.id", "lhs.edition == rhs.edition"))
        self.validate(altered, native, error="OBL-SRC-VALUE")
        right = observations([True, True])
        ignored = observations([True, False])
        self.compare(src, "corrected", right, ignored, False, "OBL-SRC-COMPAT", ALLOW)
        self.compare(src, "optimised-repriced", right, right, False, "OBL-SRC-RESOURCES")
        self.run(self.check, "source-compare", LEGACY, "corrected", src, self.where / "candidate.json",
                 self.where / "reference.json", error="OBL-SRC-POLICY")
        for doc, tag in [({"status": "panic", "values": []}, "OBL-SRC-RETURN"),
                         ({"status": "success", "values": ["01", "1"]}, "OBL-SRC-ABI")]:
            self.run(self.check, "source-compare", LEGACY, "strict-compatible", src,
                     save(self.where / "input.json", doc), self.where / "reference.json", error=tag)
        # Fingerprint-free negative cases using new syntax, names and widths.
        raw = src.read_bytes()
        for blob in [raw + b" stray", b"\xff", raw.replace(b"lhs.id", b"lhs.missing"),
                     raw.replace(b"7,", b"256,"), raw.replace(b"edition:", b"id:"),
                     raw.replace(b"bool, bool", b"bool"), raw.replace(b"@Book", b"@Wrong")]:
            altered.write_bytes(blob)
            self.run(self.check, "source-eval", LEGACY, altered, error="OBL-SRC-FRAGMENT")

    def full_regression(self):
        # The oracle turns the file stem into a Cairo module name. Preserve
        # every source byte while using a valid identifier on both profiles.
        original = ROOT / "conformance/regressions/cairo-10394.cairo"
        src = self.where / "issue_10394.cairo"
        shutil.copyfile(original, src)
        require(digest(src) == digest(original), "changed #10394 input")
        if self.version == CURRENT:
            self.static(src)
            out = self.where / "forbidden.sierra.json"
            self.run(self.oracle, "compile", src, "--no-gas", "-o", out, error="E2127")
            require(not out.exists(), "reference published a rejected program")
            return
        expected = [True, True, True, True, False, False]
        spec = json.loads(self.run(self.check, "source-eval", self.version, src))
        require(spec["expected"] == expected and spec["production"] is False, "wrong #10394 dispatch")
        native = self.build(src, "native")
        require(data(native / RECEIPT)["result"] == expected, "incorrect native #10394 return")
        correct = self.run_vm(src, native, len(expected))
        require(correct["values"] == observations(expected)["values"], "wrong native #10394 execution")
        self.build(src, "upstream", error="OBL-SRC-VALUE")
        result = self.wrong_translation(src, len(expected))
        require(result["values"] == ["0", "1", "0", "1", "1", "0"], "changed #10394 regression")
        # The legacy override for a single snapshot cannot authorize tuple
        # or Option divergence, even with a mathematically correct candidate.
        self.compare(src, "strict-compatible", correct, result, False, "OBL-SRC-COMPAT")
        self.compare(src, "corrected", correct, result, False, "OBL-SRC-COMPAT", ALLOW)

    def exercise(self):
        self.full_regression()
        self.declarations()
        self.typed_driver()
        self.case(CASES / "builtin.cairo", [True, False, True, False])
        self.case(CASES / "runtime.cairo", [True, False])
        self.case(CASES / "declared.cairo", [True, False])
        for name in ("direct", "default_ne"):
            self.static(CASES / f"{name}.cairo")
        src = CASES / "constant.cairo"
        variants = [src, CASES / "projection.cairo"]
        alt = self.where / "other.cairo"
        alt.write_text(src.read_text().replace("Book", "Parcel").replace("edition", "code")
                       .replace("7,", "65535,").replace("u8", "u16").replace("== @", "!= @"))
        variants.append(alt)
        if self.version == LEGACY:
            for variant in variants:
                folder = self.case(variant, [variant != alt] * 2, divergent=True)
                if variant == src:
                    self.mutated(src, folder)
        else:
            for variant in variants:
                self.static(variant)
            for variant in [src.read_text().replace("fn eq", "const fn eq"),
                            src.read_text().replace("(SAME_BOOK,", "(3_u8 == 3_u8,")]:
                unused = self.where / "unused.cairo"
                unused.write_text(variant)
                self.static(unused)
        for width in (8, 16, 32, 64, 128):
            limit = 2**width - 1
            scalar = self.where / f"scalar_{width}.cairo"
            scalar.write_text(f"fn main() -> bool {{ {limit}_u{width} != {limit-1}_u{width} }}")
            self.case(scalar, [True])
            for inverted in (False, True):
                sample = self.where / f"projected_{width}_{int(inverted)}.cairo"
                source, expected = projected(width, inverted)
                sample.write_text(source)
                native = self.case(sample, expected)
                # Change only a selected field, keeping the same valid ABI and
                # method shape. The original translations must both be refused.
                changed = self.where / "wrong_projection.cairo"
                changed.write_text(source.replace("lhs.tail", "lhs.head"))
                for folder in (native, self.where / f"{sample.stem}-upstream"):
                    self.validate(changed, folder, error="OBL-SRC-VALUE")


def parse_tools(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("checker", "rust", "hs", "legacy", "current", "ocaml"):
        parser.add_argument("--" + name, type=Path, required=name not in ("ocaml", "legacy"))
    args = parser.parse_args(argv)
    for key, value in vars(args).items():
        if value is not None:
            setattr(args, key, value.resolve(strict=True))
    return args


def main(argv=None, *, lean_vm=None):
    args = parse_tools(argv)
    LOG.update(accepted=0, rejected=0, shared=0, ocaml=0)
    LOG.pop("cairo-vm-lean", None)
    manifest = data(CASES / "obligations.json")
    require(manifest["specification"] == "hc-check/source-closed/v1", "unknown source specification")
    required = {"snapshot-constant", "projection-identity", "snapshot-permission",
                "direct-nonconstant", "default-inequality"}
    require({row["name"] for row in manifest["cases"]} == required and len(manifest["cases"]) == len(required),
            "changed obligation inventory")
    for row in manifest["cases"]:
        require((CASES / row["source"]).is_file() and row["compiler_profiles"]
                and row["property"] and row["theorem"] and row["obligation"] and row["stage"], "incomplete case")
    with tempfile.TemporaryDirectory(prefix="hc-closed-") as tmp:
        # Each profile has 18 ordinary sources and two producers. Legacy
        # also has four corrected images and four pairs of wrong lowerings.
        profiles = [(CURRENT, args.current, 36, 0, 36)]
        if args.legacy:
            profiles.insert(0, (LEGACY, args.legacy, 40, 4, 48))
        for version, oracle, accepted, shared, runs in profiles:
            before = LOG.copy()
            Suite(args, version, oracle, Path(tmp), lean_vm).exercise()
            counts = {"accepted": accepted, "shared": shared, "ocaml": runs if args.ocaml else 0,
                      "cairo-vm-lean": runs if lean_vm else 0}
            for key, expected in counts.items():
                actual = LOG.get(key, 0) - before.get(key, 0)
                require(actual == expected, f"{version} {key}: expected {expected}, observed {actual}")
    print("Closed comparison gates passed", LOG)


if __name__ == "__main__":
    main()
