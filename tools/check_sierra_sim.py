"""Compare a bounded Lean Sierra interpreter, upstream simulation and the CASM VM.

Run python3 -I tools/check_sierra_sim.py ORACLE LEGACY_ORACLE RUST HASKELL CHECKER
[--report PATH] after building HairyCairoChecker.SierraCasm.Simulation. The
default is both releases and both pinned corpora, plus the seeded D-GEN suite.
--case NAME, --skip-corpus and --target-cairo VERSION are diagnostic subsets.

The mandatory generated suite requires *all* three participants and independent
Haskell model answers. The separate supplements require an exact upstream
refusal for each documented simulator gap plus matching VM and Lean answers.
Memory controls additionally distinguish the two pinned simulators' bitwise
output permutation and their incompatible consuming-pop result arity. Neither
control contributes to three-way evidence.
Any unexplained refusal or disagreement fails. On pinned
programs the report records every missing upstream operation and adapter
limitation. REQ-FID-3 remains open for every missing participant. The VM
recompiles pinned Sierra, so both backend artifacts are first required to
equal upstream's (producer tag excepted). The scalar gas matrix compares
charged entry gas and both explicit and implicit final gas at withdrawal
and refund boundaries. Every accepted proof is priced separately. Host
responses and wallets with priced builtin tokens remain outside this test.
--trace also compares upstream branch replay with Lean and projects VM PCs
onto nonempty certified statement intervals.
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from release_corpus import CORPUS, HISTORICAL, PROFILE  # noqa: E402
from sierra_catalogue import (  # noqa: E402
    Catalogue, Specializations, relation_index, require, unsupported_origin,
)

GENERATOR = REPO / "hs/GenerateSierra.hs"
LEAN = REPO / "tools/simulate_sierra.lean"
DECLARATIONS = REPO / "tools/sierra_catalogue.lean"
GENERATED = "generated"
PINNED = "pinned"
OUTSIDE = "deferred_control"
SUPPLEMENT = "supplement"
DISCREPANCY = "simulator_discrepancy"
ORDER_GAP = "bitwise:upstream-result-order"
SCALAR_GAS = {"gas_withdrawal": "withdraw_gas", "gas_redeposit": "redeposit_gas"}
# Withholding an exact claim is part of the test. Broadening the accepted
# domain requires a replacement counterexample and review of the new proof.
DEFERRED = {"token_nested": [0], "token_return": [7], "token_join": [0]}


def read(path):
    return json.loads(path.read_bytes())


def execute(*args, cwd=REPO, status=0, reason=""):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=120)
    require(p.returncode == status and (not status or not p.stdout) and reason in p.stderr
            and "panicked at" not in p.stderr,
            f"{' '.join(map(str, args))}: expected exit {status} {reason!r}, "
            f"got {p.returncode} stdout={p.stdout[:400]} stderr={p.stderr[:1000]}")
    return p.stdout


def parsed(*args, **kwargs):
    output = execute(*args, **kwargs)
    try:
        return json.loads(output)
    except json.JSONDecodeError as e:
        raise ValueError(f"non-JSON output from {args}: {output[:500]}") from e


def casm(path):
    data = read(path)
    del data["producer"]
    return data


def generated(options, version):
    rows = parsed(options.runghc, GENERATOR, version, str(options.seed), str(options.extra))
    names = {"field_basis", "helper_join", "local_pair", "field_division", "boolean_match",
             "panic_result", "split_high", "split_low", "product_hi", "product_lo",
             "divmod_q", "divmod_rem", "constant_edges", "snapshot_pair", "truth_table",
             "enum_snapshot", "ap_state"}
    if version == UPSTREAM_VERSION:
        names.add("legacy_match")
    names.update(f"u{bits}_{op}" for bits in (8, 16, 32, 64, 128)
                 for op in ("eq", "overflowing_add", "overflowing_sub", "sqrt"))
    names.update(f"u{bits}_{op}" for bits in (8, 16, 32, 64)
                 for op in ("wide_mul", "try_from_felt252"))
    names.update(f"field_generated_{i}" for i in range(options.extra))
    require(len(rows) == len(names) and {r["case"] for r in rows} == names,
            "generator changed the mandatory case matrix")
    require(set(options.case) <= names, "unknown case selection")
    for row in rows:
        if options.case and row["case"] not in options.case:
            continue
        require(row["samples"] and row["source"], "empty generator case")
        yield row


def gas_examples(options, amount):
    rows = parsed(options.runghc, GENERATOR, "gas", str(amount))
    require(len(rows) == len(SCALAR_GAS) and {r["case"] for r in rows} == SCALAR_GAS.keys(),
            "generator changed the scalar gas suite")
    return {r["case"]: r for r in rows}


def memory(options, version):
    names = {"array_get", "array_slice", "array_pop_front", "array_pop_front_consume",
             "into_box", "local_into_box", "struct_boxed_deconstruct", "enum_boxed_match",
             "box_forward_snapshot", "span_from_tuple", "felt252_div_const",
             "ec_point_try_new_nz", "bitwise"}
    if version == UPSTREAM_VERSION:
        names.add("enum_match_v2_boxed")
    rows = parsed(options.runghc, GENERATOR, "memory", version, str(options.seed))
    require(len(rows) == len(names) and {r["case"] for r in rows} == names,
            "generator changed the memory matrix")
    require(set(options.case) <= names, "unknown memory case selection")
    for row in rows:
        if options.case and row["case"] not in options.case:
            continue
        require(row["source"] and row["samples"], "empty memory case")
        yield row


def supplements(options):
    """Require the reviewed refusal set for each supplementary program."""
    names = {}
    for n in (8, 16, 32, 64, 128):
        ty = f"i{n}"
        for op in ("eq", "diff", "overflowing_add_impl", "overflowing_sub_impl", "try_from_felt252"):
            name = f"{ty}_{op}"
            names[name] = {name}
            if op not in ("eq", "diff"):
                names[name].add(ty + "_to_felt252")
        if n < 128:
            names[ty + "_wide_mul"] = {ty + "_wide_mul", f"i{2*n}_to_felt252"}
            names[f"u{n}_division"] = {f"u{n}_is_zero", f"u{n}_safe_divmod"}
    names["bytes31_try_from_felt252"] = {"bytes31_try_from_felt252", "bytes31_to_felt252"}
    names["cast_u128_u8"] = names["cast_i8_u8"] = {"downcast"}
    names["cast_i128_i8"] = {"downcast", "i8_to_felt252"}
    for kind in ("zero", "negative", "cross", "high", "limit"):
        names["cast_" + kind] = {"upcast", "downcast"}
    rows = parsed(options.runghc, GENERATOR, "supplements", str(options.seed))
    for name in ("array_snapshot_pop_front", "array_snapshot_pop_back",
                 "array_snapshot_multi_pop_front", "array_snapshot_multi_pop_back", "tuple_from_span",
                 "u8_bitwise", "u16_bitwise", "u32_bitwise", "u64_bitwise"):
        names[name] = {name}
    for op in ("i8", "i16", "i32", "i64", "i128", "bytes31", "class_hash", "contract_address"):
        names[op + "_const"] = {op + "_const", op + "_to_felt252"}
    for op in ("class_hash", "contract_address", "storage_address"):
        names[op + "_try_from_felt252"] = {op + "_try_from_felt252", op + "_to_felt252"}
    names["constant_box"] = {"const_as_box", "const_as_immediate"}
    names["nullable_snapshot"] = {"null", "nullable_from_box", "nullable_forward_snapshot",
                                  "match_nullable"}
    names["ec_orientation"] = {"ec_point_zero", "ec_point_is_zero", "ec_neg", "ec_neg_nz"}
    names["storage_base"] = {"storage_base_address_from_felt252", "storage_address_from_base",
                             "storage_address_to_felt252"}
    names["storage_offset"] = {"storage_base_address_const", "storage_address_from_base_and_offset",
                               "storage_address_to_felt252"}
    rows += parsed(options.runghc, GENERATOR, "additional", str(options.seed))
    require(len(rows) == len(names) and {r["case"] for r in rows} == names.keys(),
            "generator changed the supplemental matrix")
    require(set(options.case) <= names.keys(), "unknown supplemental case selection")
    for row in rows:
        if not options.case or row["case"] in options.case:
            require(row["samples"] and row["source"], "empty supplement")
            yield row, names[row["case"]]


def shapes(options, version):
    """Diverse aggregate widths and a shared callee on both sides of the callers."""
    names = {"shape_array", "shape_calls", "shape_plain", "shape_view", "shape_boxed"}
    if version == UPSTREAM_VERSION:
        names |= {"shape_plain_v2", "shape_boxed_v2"}
    rows = parsed(options.runghc, GENERATOR, "shapes", version)
    require(len(rows) == len(names) and {r["case"] for r in rows} == names,
            "generator changed the shape matrix")
    require(set(options.case) <= names, "unknown aggregate case selection")
    for row in rows:
        if not options.case or row["case"] in options.case:
            require(row["samples"] and row["source"], "empty aggregate case")
            yield row


def words(options):
    """Operations with no working upstream simulator on either release."""
    names = {name: {name, "upcast"} for name in (
        "bounded_int_add", "bounded_int_sub", "bounded_int_mul", "bounded_int_trim_max",
        "bounded_int_trim_min", "bounded_int_constrain", "bounded_int_div_rem")}
    names["bounded_int_trim_min"].add("bounded_int_wrap_non_zero")
    names["bounded_int_div_rem"].add("bounded_int_is_zero")
    names["int_range"] = {"int_range_try_new", "int_range_pop_front"}
    names["index_enum_2"] = names["index_enum_5"] = {"downcast", "enum_from_bounded_int"}
    names["u128_to_u32_guarantees"] = {"u128_to_u32_guarantees", "bounded_int_guarantee_verify"}
    for op in ("u128_byte_reverse", "u256_is_zero", "u256_sqrt"):
        names[op] = {op}
    rows = parsed(options.runghc, GENERATOR, "words", str(options.seed))
    require(len(rows) == len(names) and {r["case"] for r in rows} == names.keys(),
            "generator changed the bounded and wide matrix")
    require(set(options.case) <= names.keys(), "unknown bounded or wide case selection")
    for row in rows:
        if not options.case or row["case"] in options.case:
            require(row["samples"] and row["source"], "empty bounded or wide case")
            yield row, names[row["case"]]


def pinned(version):
    root, profile = ((CORPUS, PROFILE) if version == UPSTREAM_VERSION else (HISTORICAL, HISTORICAL))
    manifest = (profile / "MANIFEST.sha256").read_text()
    pins = {k: h for h, k in (line.split("  ", 1) for line in manifest.splitlines())}
    names = {p.parent.name for p in root.glob("*/program.sierra.json")}
    require(names and names == {k.split("/")[0] for k in pins}, "pinned program inventory mismatch")
    for name in sorted(names):
        for file in ("program.sierra.json", "program.casm.json", "run.json"):
            path = root / name / file
            require(sha256_file(path) == pins[f"{name}/{file}"], f"pin mismatch {path}")
        yield root / name


def entry(program):
    roots = [f for f in program["funcs"] if (f["id"].get("debug_name") or "").endswith("::main")]
    require(len(roots) == 1, "ambiguous main")
    return roots[0]["id"]


def observe(answer):
    return answer["status"], answer["values"]


def arguments(args):
    return [item for value in args for item in ("--arg", value)]


def independent_cases(trials):
    """Index generated substitute witnesses from this target and this run.

    A matching generic ID permits a second, independent comparison on the
    original pinned input. Specializations and visits are counted separately.
    The generated cases must still pass full Lean, VM and path checks.
    """
    cases = {}
    for trial in trials:
        if trial.origin in (SUPPLEMENT, DISCREPANCY):
            for name in trial.gap:
                cases.setdefault(name, []).append(trial.name)
    return {name: sorted(tests) for name, tests in sorted(cases.items())}


def probe(oracle, source, inventory):
    """Only a specific upstream refusal is a gap. Unexpected failures are fatal."""
    p = subprocess.run([oracle, "simulate", source], capture_output=True, text=True, timeout=60)
    if p.returncode == 0:
        require(not inventory.unsupported, "simulator executed operations outside declared domain")
        return json.loads(p.stdout)
    match = re.fullmatch(r"Error: SIERRA-SIM-UNSUPPORTED: (.+)", p.stderr.strip())
    require(p.returncode == 1 and not p.stdout and match, f"{source}: simulation failed: {p.stderr}")
    detail = match[1]
    if detail.startswith("{") and detail.endswith("}"):
        missing = set(json.loads("[" + detail[1:-1] + "]"))
        ids = missing - {"<recursive call>", "<backward branch>", "<simulation budget>",
                         "<cross-function branch>", "<non-forward call>"}
        require(missing and ids == inventory.unsupported,
                f"{source}: refusal and specialization inventory differ")
        return {"missing": sorted(missing)}
    require(not inventory.unsupported and detail.startswith(
        ("parameter ", "result type ", "non-panic enum result", "multiple explicit outputs",
         "non-scalar simulation result", "panic payload")), f"unclassified refusal: {detail}")
    return {"missing": [detail]}


class TraceLayout:
    """Project the replay PCs onto nonempty certified source intervals.

    The runner counts a helper's return at or beyond code_size. Accept
    only a genuine call to that exact address, followed by a return to the
    next instruction. New owners must be entered at the start of their
    interval. Zero-word aliases cannot be observed by a PC trace.
    """

    CALL_REL = 1226245742482522112
    RET = 2345108766317314046

    def __init__(self, cert, reference):
        self.rows = cert["statements"]
        self.offsets = [row["pc"] for row in self.rows] + [cert["code_size"]]
        self.words = list(map(int, reference["bytecode"]))
        self.starts = {i["pc"] for i in reference["instructions"]}
        require(self.offsets[0] == 0 and self.offsets[-1] <= len(self.words)
                and self.offsets == sorted(self.offsets), "invalid trace intervals")

    def helper(self, pcs, j):
        target = pcs[j]
        require(0 < j < len(pcs)-1, "helper without caller and return")
        call = pcs[j-1]
        require(call in self.starts and call + 1 < self.offsets[-1]
                and self.words[call] == self.CALL_REL
                and call + self.words[call + 1] == target and pcs[j+1] == call + 2,
                f"unexpected helper excursion {pcs[j-1:j+2]}")
        require(target == len(self.words) or
                (target < len(self.words) and self.words[target] == self.RET),
                f"helper at {target} is not a return site")

    def compare(self, trace, sample):
        selected = [[event["index"], event["branch"]] for event in trace]
        if "upstream_trace" in sample:
            require(selected == sample["upstream_trace"],
                    f"upstream statement and branch order differs: {sample['upstream_trace']} vs {selected}")
        expected = [i for i, _ in selected if self.offsets[i] < self.offsets[i+1]]
        pcs = sample["vm_pcs"]
        require(len(pcs) == sample["vm"]["steps"] and pcs, "VM trace step count mismatch")
        actual = []
        helpers = []
        for j, pc in enumerate(pcs):
            require(type(pc) is int and pc >= 0, f"invalid VM pc {pc}")
            if pc >= self.offsets[-1]:
                self.helper(pcs, j)
                helpers.append([pcs[j-1], pc])
                continue
            require(pc in self.starts, f"VM step at non-instruction pc {pc}")
            owner = bisect_right(self.offsets, pc) - 1
            if not actual or actual[-1] != owner:
                require(pc == self.offsets[owner], f"entry into middle of statement {owner} at pc {pc}")
                actual.append(owner)
        require(actual == expected, f"VM statement order differs: {actual} vs {expected}")
        sample.update(vm_statements=actual, helper_returns=helpers,
                      zero_word_statements=len(selected) - len(expected))


class Trial:
    """One original source. Every reported proof and sample shares these bytes."""

    def __init__(self, options, oracle, version, work, row=None, corpus=None, gaps=None, cases=None):
        self.oracle, self.version = oracle, version
        self.name = row["case"] if row else corpus.name
        self.withheld = DEFERRED.get(self.name, []) if row else []
        self.origin = (OUTSIDE if self.withheld else GENERATED) if row else PINNED
        if gaps:
            self.origin = SUPPLEMENT
        if row and self.name in ("bitwise", "array_pop_front_consume"):
            self.origin = DISCREPANCY
        self.directory = work / self.origin / self.name
        self.directory.mkdir(parents=True)
        self.samples = []
        self.billing = None
        self.gap = []
        self.substitutes = {}
        self.source = (self.directory if row else corpus) / "program.sierra.json"
        reference = self.source.with_name("program.casm.json")
        if row:
            path = self.directory / "program.sierra"
            path.write_text(row["source"])
            execute(oracle, "assemble", path, "-o", self.source)
            execute(oracle, "casm", self.source, "-o", reference)
        self.program = read(self.source)
        self.entry = entry(self.program)
        self.receipt, cert = self.proofs(options, reference)
        self.layout = TraceLayout(cert, read(reference)) if options.trace else None
        signatures = parsed(oracle, "signatures", self.source)
        sizes = parsed(options.checker, "type-sizes", self.source)
        use_gas = bool(row and self.name in SCALAR_GAS)
        self.inventory = Specializations(version, self.program, cert, signatures, sizes, self.withheld,
                                         scalar_gas=use_gas)
        if row:
            if use_gas:
                row = self.priced_samples(options, row)
            if self.origin == DISCREPANCY and self.name == "bitwise":
                require(not self.inventory.unsupported, "bitwise probe unexpectedly unsupported")
                self.gap = [ORDER_GAP]
            elif self.origin == DISCREPANCY:
                # Both upstream implementations supply [front] vs [array, front]
                # and [array] vs [] on the respective edges. The adapter refuses
                # the incompatible operation before the run can lose a binding.
                checked = probe(oracle, self.source, self.inventory)
                require(checked == {"missing": [self.name]}
                        and unsupported_origin(self.name) == "upstream-result-arity",
                        f"unreviewed consuming-pop refusal {checked}")
                arities = [row.get("arity_probe") for row in self.inventory.rows.values()
                           if row["generic"] == self.name]
                require(arities == [[
                    {"length": 0, "branch": 1, "expected": 0, "observed": 1},
                    {"length": 1, "branch": 0, "expected": 2, "observed": 1},
                ]], f"consuming-pop discrepancy changed; review simulator and registry: {arities}")
                self.gap = checked["missing"]
            elif gaps:
                observed = probe(oracle, self.source, self.inventory)
                require(observed == {"missing": sorted(gaps)}
                        and all(unsupported_origin(g) == "upstream-unimplemented" for g in gaps),
                        f"unreviewed or changed simulator gaps {observed} expected {sorted(gaps)}")
                self.gap = observed["missing"]
            else:
                require(not self.inventory.unsupported,
                        f"generated unsupported operations {self.inventory.unsupported}")
            for sample in row["samples"]:
                self.sample(sample, (sample["status"], sample["expected"]))
        else:
            checked = probe(oracle, self.source, self.inventory)
            if "missing" in checked:
                self.gap = checked["missing"]
                self.substitutes = {name: cases.get(name, []) for name in self.gap}
                if all(self.substitutes.values()):
                    expected = read(corpus / "run.json")
                    self.sample({"args": []}, observe(expected), pinned_vm=expected)
            else:
                expected = read(corpus / "run.json")
                self.sample({"args": []}, observe(expected), checked, expected)

    def priced_samples(self, options, template):
        # Entry charge from the upstream wallet, independently recomputed by
        # the VM runner. The statement amount has an additional check: both
        # producers agree and the metered checker solves its price equations.
        draft = self.directory / "draft.json"
        execute(self.oracle, "cert", self.source, "--draft", "-o", draft)
        functions = read(draft)["functions"]
        require(len(functions) == 1 and functions[0]["id"] == self.entry["debug_name"],
                "expected one metered function")
        costs = functions[0]["gas"]
        fee = costs["const"]
        require(type(fee) is int and fee > 0 and all(k == "const" or v == 0 for k, v in costs.items()),
                f"not a scalar entry charge: {costs}")
        metadata = read(self.directory / "meta.json")
        charges = metadata["gas"]
        require(not metadata.get("token_usages") and len(charges) == 1,
                f"expected one scalar gas charge: {metadata}")
        i, price = charges[0]["statement"], charges[0]["amount"]
        op = self.program["statements"][i]["Invocation"]["libfunc_id"]["id"]
        require(type(price) is int and price > 0
                and self.inventory.rows[op]["generic"] == SCALAR_GAS[self.name],
                f"missing positive scalar amount at {self.name}: {charges}")
        model = gas_examples(options, price)[self.name]
        require(model["source"] == template["source"] and model["samples"],
                "prices must not change the generated source")
        for trial in model["samples"]:
            start, *args = trial["args"]
            trial.update(args=args, entry_gas=int(start), available_gas=fee + int(start))
        starts = {trial["entry_gas"] for trial in model["samples"]}
        require({0, price-1, price, price+1} <= starts, "missing exact scalar gas boundaries")
        self.billing = {"entry_charge": fee, "charges": charges,
                        "upstream_wallet_sha256": sha256_file(draft)}
        return model

    def proofs(self, options, reference):
        paths = {"sierra": self.source, "casm": reference}
        for key, command in (("certificate", "cert"), ("costs", "gas-costs"), ("meta", "gas-meta")):
            paths[key] = out = self.directory / (key + ".json")
            extra = ["--claims", "registry"] if key == "certificate" else []
            execute(self.oracle, command, self.source, *extra, "-o", out)
            require(read(out)["upstream"] == "cairo-lang-" + self.version, "wrong profile")
        require(read(reference)["producer"] == "cairo-lang " + self.version, "wrong CASM release")
        for label, tool in (("rust", options.rust), ("haskell", options.haskell)):
            outs = {k: self.directory / f"{label}.{k}.json" for k in ("casm", "certificate", "meta")}
            execute(tool, "compile", self.source, "-o", outs["casm"], "--target-cairo", self.version,
                    "--claims", "registry", "--cert-v1", outs["certificate"], "--gas-meta", outs["meta"])
            require(casm(reference) == casm(outs["casm"]), f"{label}: CASM mismatch")
            for key in ("certificate", "meta"):
                require(outs[key].read_bytes() == paths[key].read_bytes(), f"{label}: {key} mismatch")
        if self.withheld:
            cert = read(paths["certificate"])
            self.refusals(options.checker, paths, cert)
            return None, cert
        receipt = parsed(options.checker, "sierra-casm-complete", self.source, reference,
                         paths["certificate"], "--meta", paths["meta"], "--costs", paths["costs"],
                         "--json")
        require(receipt["format"] == "hc-check/sierra-casm/v1" and receipt["mode"] == "metered"
                and receipt["kernel"] is True and receipt["scope"] == "complete"
                and all(receipt[k + "_sha256"] == sha256_file(p) for k, p in paths.items()),
                "expected a complete metered receipt for the supplied bytes")
        if self.name == "product_join":
            require(receipt["proof_scopes"].get("deferred") == 2,
                    "both arms must certify the out-of-line guarantee")
        return receipt, read(paths["certificate"])

    def refusals(self, checker, paths, cert):
        """Require correct local refusals on valid Sierra and on forced full claims."""
        withheld = [i for i, s in enumerate(cert["statements"]) if s["impl"] == "uncertified"]
        require(cert["scope"] == "partial" and withheld == self.withheld,
                f"expected exactly {self.withheld} deferred producer gaps, got {withheld}")
        args = [self.source, paths["casm"]]
        wallet = ["--meta", paths["meta"], "--costs", paths["costs"]]
        free = execute(checker, "sierra-casm", *args, paths["certificate"], *wallet)
        require("(partial)" in free and "check_sound applies" not in free,
                f"missing partial diagnostic: {free}")
        execute(checker, "sierra-casm-complete", *args, paths["certificate"], *wallet, "--json",
                status=1, reason="OBL-COMPLETE")
        promoted = deepcopy(cert)
        promoted["scope"] = "complete"
        for pc in withheld:
            row = promoted["statements"][pc]
            inv = self.program["statements"][pc]["Invocation"]
            key = inv["libfunc_id"]["id"]
            decl = next(d for d in self.program["libfunc_declarations"] if d["id"]["id"] == key)
            require(decl["long_id"]["generic_id"] == "u128_guarantee_mul" and not row["hints"],
                    "wrong unproved site or unexpected hint evidence")
            row.update(impl="u128_guarantee_mul", hints=[{"pc": row["pc"], "constrained_by": {
                "lemma": "HairyCairoSpec.Refine.mulWitnessImpl_sound"}}])
        forged = self.directory / "forced-claim.json"
        forged.write_text(json.dumps(promoted, separators=(",", ":"), sort_keys=True) + "\n")
        reason = f"OBL-GLUE-HINT: statement {withheld[0]} requires its exact sequence of guarantee checks"
        execute(checker, "sierra-casm-complete", *args, forged, *wallet, "--json", status=1, reason=reason)
        self.refused = {"withheld": withheld, "ordinary": "partial", "strict": "OBL-COMPLETE",
                        "forced_claim": reason, "artifacts": {k: sha256_file(p) for k, p in paths.items()}}

    def sample(self, sample, expected, simulated=None, pinned_vm=None):
        args = arguments(sample["args"])
        if self.billing:
            args += ["--available-gas", str(sample["available_gas"])]
        if self.layout:
            args.append("--trace")
        upstream_trace = None
        if (simulated is None or self.layout) and (not self.gap or self.gap == [ORDER_GAP]):
            replay = parsed(self.oracle, "simulate", self.source, *args)
            if self.layout:
                upstream_trace = replay.pop("trace")
                require(upstream_trace, "missing upstream replay")
            require(simulated is None or replay == simulated, "upstream replay changed observation")
            simulated = replay
        vm = parsed(self.oracle, "run", self.source, *args)
        if self.layout:
            pcs = vm.pop("pcs")
        require(pinned_vm is None or vm == pinned_vm, "pinned VM observation changed")
        require(vm["entry"] == self.entry["debug_name"] and observe(vm) == expected,
                f"{sample}: VM mismatch {vm} vs {expected}")
        if simulated is None:
            require(self.gap and (self.origin in (SUPPLEMENT, DISCREPANCY)
                    or self.origin == PINNED and self.substitutes and all(self.substitutes.values())),
                    "unapproved two-way comparison")
        elif self.gap == [ORDER_GAP]:
            x, y = map(int, sample["args"])
            standard = ("success", list(map(str, (x & y, x ^ y, x | y))))
            upstream = ("success", list(map(str, (x & y, x | y, x ^ y))))
            require(expected == standard and simulated["entry"] == vm["entry"]
                    and simulated["upstream"] == self.version and observe(simulated) == upstream,
                    f"bitwise discrepancy changed; review simulator and registry: {simulated}")
        else:
            require(simulated["upstream"] == self.version and simulated["entry"] == vm["entry"]
                    and observe(simulated) == expected, f"{sample}: simulator mismatch {simulated}")
        self.samples.append({"args": sample["args"], "status": expected[0], "values": expected[1],
                             "model_path": sample.get("path"), "vm": vm["resources"]})
        if self.layout:
            self.samples[-1]["vm_pcs"] = pcs
            if upstream_trace is not None:
                self.samples[-1]["upstream_trace"] = upstream_trace
        if self.gap == [ORDER_GAP]:
            self.samples[-1]["upstream_values"] = observe(simulated)[1]
        if self.billing:
            require(vm["entry_gas"] == simulated["entry_gas"] == str(sample["entry_gas"])
                    and vm["gas"] == simulated["gas"] == expected[1][0],
                    f"{self.name}: implicit gas mismatch {sample} vs {vm} vs {simulated}")
            self.samples[-1].update(available_gas=sample["available_gas"], entry_gas=sample["entry_gas"],
                                    gas=vm["gas"])

    def request(self):
        if self.billing:
            return {"program": self.program, "entry": self.entry["id"], "budget": 100000,
                    "scalar_charges": self.billing["charges"],
                    "samples": [{"args": s["args"], "entry_gas": s["entry_gas"]} for s in self.samples]}
        return {"program": self.program, "entry": self.entry["id"], "budget": 100000,
                "samples": [s["args"] for s in self.samples]}

    def finish(self, catalogue, results):
        for sample, observed in zip(self.samples, results, strict=True):
            require("error" not in observed and observe(sample) == observe(observed)
                    and observed.get("gas") == sample.get("gas"),
                    f"{self.name}: Lean mismatch or refusal {sample} vs {observed}")
            path = self.inventory.inspect(self.entry["id"], observed["trace"])
            if self.layout:
                self.layout.compare(observed["trace"], sample)
            require(sample["model_path"] is None or path == sample["model_path"],
                    f"{self.name}: model branch path {sample['model_path']} vs Lean path {path}")
            rc = observed["range_checks"]
            bitwise = observed["bitwise"]
            builtins = sample["vm"]["builtins"]
            require(rc == builtins.get("range_check_builtin", 0)
                    and bitwise == builtins.get("bitwise_builtin", 0)
                    and set(builtins) <= {"range_check_builtin", "bitwise_builtin"},
                    f"{self.name}: Lean used {rc} range checks and {bitwise} bitwise vs VM {builtins}")
            sample.update(range_checks=rc, bitwise=bitwise, trace=observed["trace"])
        if self.gap == [ORDER_GAP]:
            matches = {s["upstream_values"] == s["values"] for s in self.samples}
            require(matches == {True, False}, "bitwise difference lacks a witness or agreeing control")
        require(self.samples or self.gap, f"{self.name}: missing outcome")
        if self.origin != PINNED:
            remaining = self.inventory.edges - self.inventory.visited.keys()
            require(not remaining, f"{self.name}: unexecuted generated edges {remaining}")
        result = {"case": self.name, "origin": self.origin, "entry": self.entry, "receipt": self.receipt,
                  "three_way": not self.gap, "missing": self.gap, "samples": self.samples,
                  "lean_vm_only": bool(self.gap and self.samples),
                  **self.inventory.export(catalogue, self.origin, not self.gap)}
        if self.origin != PINNED:
            result["assembly_sha256"] = sha256_file(self.directory / "program.sierra")
        if self.billing:
            result["scalar_gas"] = self.billing
        if self.substitutes:
            result["independent_cases_by_missing_operation"] = self.substitutes
        if self.withheld:
            result["proof_refusal"] = self.refused
        return result


def trace_controls(trials):
    """Corrupt an observed replay or interval projection, one change at a time."""
    rejected = {}
    kinds = {"upstream-branch", "vm-steps", "vm-entry", "vm-interior", "vm-helper"}
    for trial in trials:
        for ordinal, original in enumerate(trial.samples):
            layout = trial.layout
            pcs = original["vm_pcs"]

            def reject(kind, reason, **change):
                altered = {**original, **change}
                try:
                    layout.compare(original["trace"], altered)
                except ValueError as exc:
                    require(str(exc).startswith(reason), f"wrong {kind} diagnostic: {exc}")
                    rejected[kind] = {"case": trial.name, "sample": ordinal, "reason": reason}
                    return
                raise ValueError(f"trace comparison missed {kind} mutation at {trial.name}")

            if "vm-steps" not in rejected:
                reject("vm-steps", "VM trace step count mismatch", vm_pcs=pcs[:-1])
            if "vm-entry" not in rejected:
                reject("vm-entry", "helper without caller and return",
                       vm_pcs=[layout.offsets[-1], *pcs[1:]])
            if "upstream-branch" not in rejected and "upstream_trace" in original:
                for j, (pc, edge) in enumerate(original["upstream_trace"]):
                    row = trial.program["statements"][pc]
                    size = len(row.get("Invocation", {}).get("branches", []))
                    if size > 1:
                        changed = list(original["upstream_trace"])
                        changed[j] = [pc, (edge+1) % size]
                        reject("upstream-branch", "upstream statement and branch order differs",
                               upstream_trace=changed)
                        break
            if "vm-interior" not in rejected:
                for pc in pcs:
                    if pc < layout.offsets[-1] and pc != layout.offsets[bisect_right(layout.offsets, pc)-1]:
                        reject("vm-interior", "entry into middle of statement", vm_pcs=[pc, *pcs[1:]])
                        break
            if "vm-helper" not in rejected and original["helper_returns"]:
                j = next(i for i, pc in enumerate(pcs) if pc >= layout.offsets[-1])
                changed = list(pcs)
                changed[j] += 1
                reject("vm-helper", "unexpected helper excursion", vm_pcs=changed)
            if len(rejected) == len(kinds):
                break
    return {"rejected": rejected, "unobserved": sorted(kinds - rejected.keys())}


def negatives(trials):
    """Distinguish entry, liveness, exhausted budget and width rejections."""
    selected = {t.name: t for t in trials if t.origin == GENERATED}
    controls = []
    for trial in trials:
        if not trial.billing:
            continue
        bad = ["--available-gas", str(trial.billing["entry_charge"] - 1)]
        args = arguments(trial.samples[0]["args"])
        execute(trial.oracle, "simulate", trial.source, *args, *bad, status=1,
                reason="insufficient gas for entry")
        execute(trial.oracle, "run", trial.source, *args, *bad, status=1,
                reason="Not enough gas to call function")
        req = trial.request()
        ex = req["samples"][0]
        bad_sample = dict(ex, entry_gas=2**63)
        controls.append((dict(req, samples=[bad_sample]), "input beyond scalar gas domain",
                         "upstream+vm entry budget and Lean scalar bound"))
        pc = trial.billing["charges"][0]["statement"]
        controls.append((dict(req, samples=[ex], scalar_charges=[]),
                         f"unsupported specialization at {pc}: {SCALAR_GAS[trial.name]}",
                         "lean missing scalar charge"))
    trial = selected.get("u8_eq")
    if trial:
        for args, cause, upstream in [
            (["256", "0"], "outside u8", "number too large"),
            (["1"], "missing argument", "missing argument"),
            (["1", "2", "3"], "extra arguments", "extra arguments"),
            (["01", "2"], "noncanonical scalar", "noncanonical scalar"),
        ]:
            execute(trial.oracle, "simulate", trial.source, *arguments(args), status=1, reason=upstream)
            controls.append((dict(trial.request(), samples=[args]), cause, "upstream+lean"))
        req = dict(trial.request(), samples=[["0", "1"]])
        controls.append((dict(req, budget=0), "statement budget exhausted", "lean"))
        controls.append((dict(req, entry=max(trial.inventory.funcs) + 1), "unknown entry", "lean"))
        bad = deepcopy(req)
        args = bad["program"]["statements"][0]["Invocation"]["args"]
        args[1] = args[0]
        controls.append((bad, f"variable {args[0]['id']} not live", "lean"))
    trial = selected.get("helper_join")
    if trial:
        # The callee must consume the caller's remaining fuel.
        controls.append((dict(trial.request(), samples=[["7"]], budget=3),
                         "statement budget exhausted", "lean across call"))
    for trial in trials:
        if trial.origin != SUPPLEMENT or not trial.name.endswith("_eq"):
            continue
        ty = trial.name.split("_")[0]
        half = 2 ** (int(ty[1:]) - 1)
        prime = 2**251 + 17 * 2**192 + 1
        for n in (half, prime - half - 1, prime):
            controls.append((dict(trial.request(), samples=[[str(n), "0"]]),
                             f"outside {ty}", "lean signed interval"))
    return controls


def bind_relations(trials, work):
    requests = [{"source": str(t.source), "meta": str(t.directory / "meta.json")} for t in trials]
    file = work / "relations.json"
    file.write_text(json.dumps(requests))
    lines = execute("lake", "env", "lean", "-DwarningAsError=true", "--run", DECLARATIONS, file,
                    cwd=REPO / "checker").splitlines()
    clauses = relation_index()["by_constructor"]
    for t, output in zip(trials, lines, strict=True):
        try:
            t.inventory.bind_relations(clauses, json.loads(output),
                                       read(t.source.with_name("program.casm.json")), t.receipt)
        except (KeyError, ValueError) as error:
            raise ValueError(f"{t.name}: {error}") from error


def compare(trials, work, catalogue):
    controls = negatives(trials)
    batch = [t.request() for t in trials if t.samples]
    n = len(batch)
    file = work / "batch.json"
    file.write_text(json.dumps(batch + [row for row, _, _ in controls]))
    results = parsed("lake", "env", "lean", "-DwarningAsError=true", "--run", LEAN, file,
                     cwd=REPO / "checker")
    require(len(results) == n + len(controls), "incomplete Lean batch")
    negatives_ok = []
    for (_, expected, layer), output in zip(controls, results[n:], strict=True):
        require(output == [{"error": expected}], f"expected {expected!r} instead of {output}")
        negatives_ok.append({"layer": layer, "rejection": expected})
    it = iter(results[:n])
    rows = [t.finish(catalogue, next(it) if t.samples else []) for t in trials]
    return rows, negatives_ok


def negative_specializations(options, trials):
    """One isolated semantic alteration per observed generic/implementation.

    Select the shortest fully certified source so the checker can recompute
    the prices each time. All original certificates have a positive receipt.
    """
    representatives = {}
    for trial in sorted(trials, key=lambda t: len(t.program["statements"])):
        if not trial.receipt:
            continue
        for row in trial.inventory.rows.values():
            for site in row["sites"]:
                key = (row["generic"], site["impl"])
                representatives.setdefault(key, (trial, site["statement"]))
    evidence = []
    for (generic, impl), (trial, i) in sorted(representatives.items()):
        root = trial.directory
        cert = read(root / "certificate.json")
        claim = cert["statements"][i]
        if generic in {"function_call", "coupon_call", "dummy_function_call"}:
            # Even a zero-cell group changes the function's result split.
            claim["branches"][0]["refs_out"].append([])
            reason = f"OBL-GLUE-STACK: statement {i}: results are not split by the return sizes"
            edit = "extra zero-width result"
        elif not claim["branches"]:
            # A terminal implementation has no AP or output to perturb.
            claim["impl"] = "store_temp"
            reason = f"statement {i}: impl `store_temp`, expected `{impl}`"
            edit = "wrong terminal implementation"
        else:
            b = claim["branches"][0]
            old = b["ap_change"]
            b["ap_change"] = 0 if old == "unknown" else old + 1
            edit = f"branch 0 AP {old} to {b['ap_change']}"
            reason = f"statement {i}: certificate branch disagrees with the implementation"
        negative = root / "negative.json"
        negative.write_text(json.dumps(cert, separators=(",", ":"), sort_keys=True) + "\n")
        execute(options.checker, "sierra-casm-complete", trial.source,
                trial.source.with_name("program.casm.json"), negative,
                "--meta", root / "meta.json", "--costs", root / "costs.json", "--json",
                status=1, reason=reason)
        evidence.append({"case": trial.name, "origin": trial.origin, "statement": i, "generic": generic,
                         "implementation": impl, "edit": edit, "expected_rejection": reason,
                         "modified_certificate_sha256": sha256_file(negative)})
    require(evidence, "empty specialization refusal matrix")
    return evidence


def profile(options, version, oracle, work):
    require(execute(oracle, "version").strip() == "cairo-lang " + version, "wrong oracle version")
    work.mkdir(parents=True)
    catalogue = Catalogue(parsed(oracle, "libfuncs"))
    trials, failures = [], []

    def add(name, **kwargs):
        try:
            trials.append(Trial(options, oracle, version, work, **kwargs))
        except (ValueError, KeyError, subprocess.SubprocessError) as err:
            msg = f"{version}/{name}: {err}"
            if not options.keep_going:
                raise ValueError(msg) from err
            failures.append(msg)
            print(msg, file=sys.stderr, flush=True)

    standard = not options.isolated
    if standard:
        for case in generated(options, version):
            add(case["case"], row=case)
    if not options.case and standard:
        domains = parsed(options.runghc, GENERATOR, "products", str(options.seed))
        require(len(domains) == 4 and {d["case"] for d in domains} == {"product_join", *DEFERRED},
                "missing product transport controls")
        for case in domains:
            add(case["case"], row=case)
    if options.supplements_only or (standard and not options.case and
                                   (options.supplements or not options.skip_corpus)):
        for case, gaps in supplements(options):
            add(case["case"], row=case, gaps=gaps)
    if options.words_only or (standard and not options.case and
                              (options.words or not options.skip_corpus)):
        for case, gaps in words(options):
            add(case["case"], row=case, gaps=gaps)
    if options.shapes_only or (standard and not options.case and
                               (options.shapes or not options.skip_corpus)):
        for case in shapes(options, version):
            add(case["case"], row=case)
    if options.memory_only or (standard and not options.case and
                               (options.memory or not options.skip_corpus)):
        for case in memory(options, version):
            add(case["case"], row=case)
    if options.gas_only or (standard and not options.case and
                            (options.gas or not options.skip_corpus)):
        require(set(options.case) <= SCALAR_GAS.keys(), "unknown scalar gas selection")
        for name, template in gas_examples(options, 1).items():
            if not options.case or name in options.case:
                add(name, row=template)
    print(f"{version}: {len(trials)} generated programs reached the Lean comparison", flush=True)
    substitutes = independent_cases(trials)
    if not options.skip_corpus and not options.case and standard:
        for directory in pinned(version):
            add(directory.name, corpus=directory, cases=substitutes)
    if options.report or options.require_all:
        bind_relations(trials, work)
    rows, negative = compare(trials, work, catalogue)
    if failures:
        raise ValueError(f"{len(failures)} comparison failures, see above")
    replay = trace_controls(trials) if options.trace else None
    controls = (negative_specializations(options, trials)
                if options.negative_specializations or options.require_all else [])
    proof = catalogue.summary()
    counts = Counter()
    gaps = Counter()
    for row in rows:
        name = row["origin"]
        counts[name] += 1
        counts[name + "_compared"] += int(row["three_way"])
        counts[name + "_gaps"] += int(not row["three_way"])
        if row["three_way"]:
            counts["samples"] += len(row["samples"])
            counts["panics"] += sum(s["status"] == "panic" for s in row["samples"])
        else:
            gaps.update(row["missing"])
            counts["lean_vm_only_samples"] += len(row["samples"])
    if standard or options.gas_only or counts[GENERATED]:
        require(counts["generated"] > 0 and counts["generated"] == counts["generated_compared"],
                "generated programs missing a participant")
    if options.supplements_only or options.words_only:
        require(counts[SUPPLEMENT] > 0, "missing supplemental comparisons")
    if options.memory_only:
        require(counts[GENERATED] + counts[DISCREPANCY] > 0, "empty memory comparison")
    if not options.case and standard:
        require(counts["panics"] > 0 and len(negative) >= 8, "missing panic or refusal controls")
        require(counts[OUTSIDE + "_compared"] == len(DEFERRED), "missing product transport refusals")
    print(f"{version}: {counts['generated_compared']}/{counts['generated']} generated and "
          f"{counts['pinned_compared']}/{counts['pinned']} pinned programs compared, "
          f"{counts['samples']} trials, {counts['panics']} panics, {len(negative)} refusal controls, "
          f"{proof['totals']['executed_ids']}/{proof['totals']['supported_ids']} generic IDs and "
          f"{proof['totals']['three_way_specializations']}/{proof['totals']['invoked_specializations']} "
          f"invoked source specializations compared three ways. "
          f"{proof['totals']['lean_vm_only_ids']} additional IDs exercised by Lean and VM. "
          f"{len(controls)} specialization rejections, "
          f"{counts[OUTSIDE]} explicit deferred-domain refusals, "
          f"{counts[DISCREPANCY]} calibrated simulator discrepancies, "
          f"{counts['pinned_gaps']} pinned and {counts[SUPPLEMENT]} supplemental simulator gaps, "
          f"{counts['lean_vm_only_samples']} additional Lean/VM comparisons.", flush=True)
    return {"version": version, "counts": dict(counts), "controls": negative,
            "trace_controls": replay,
            "specialization_rejections": controls,
            "open_participant_gaps": dict(gaps),
            "independent_generated_cases": substitutes,
            "gaps_without_independent_case": sorted(gaps.keys() - substitutes.keys()),
            "programs": rows, **proof}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "legacy_oracle", "rust", "haskell", "checker"):
        parser.add_argument(name, type=lambda p: Path(p).resolve())
    parser.add_argument("--target-cairo", choices=("both", LEGACY_VERSION, UPSTREAM_VERSION),
                        default="both")
    parser.add_argument("--seed", type=int, default=21906)
    parser.add_argument("--extra", type=int, default=12)
    parser.add_argument("--case", action="append", default=[], help="generated case, repeatable")
    parser.add_argument("--skip-corpus", action="store_true")
    parser.add_argument("--trace", action="store_true",
                        help="require upstream branch replay and VM statement projection")
    parser.add_argument("--gas-only", action="store_true",
                        help="only the metered scalar gas boundary comparisons")
    parser.add_argument("--gas", action="store_true",
                        help="also run scalar gas comparisons with --skip-corpus")
    parser.add_argument("--words-only", action="store_true",
                        help="only the supplemental bounded integers and wide operations")
    parser.add_argument("--words", action="store_true",
                        help="also run the bounded and wide operation matrix with --skip-corpus")
    parser.add_argument("--shapes-only", action="store_true",
                        help="only the three-way variable-width enum, array and call matrix")
    parser.add_argument("--shapes", action="store_true",
                        help="also run the variable-width matrix with --skip-corpus")
    parser.add_argument("--memory-only", action="store_true",
                        help="only the memory and builtin matrix; --case selects from it")
    parser.add_argument("--memory", action="store_true",
                        help="also run the memory and builtin matrix with --skip-corpus")
    parser.add_argument("--supplements-only", action="store_true",
                        help="only the separate Lean/VM matrix; --case selects within that suite")
    parser.add_argument("--supplements", action="store_true",
                        help="also run the supplement matrix when using --skip-corpus")
    parser.add_argument("--require-all", action="store_true",
                        help="also fail on any explicitly reported pinned participant gap")
    parser.add_argument("--negative-specializations", action="store_true",
                        help="replay a calibrated semantic rejection for every observed implementation")
    parser.add_argument("--runghc", default="runghc")
    parser.add_argument("--keep-going", action="store_true", help="collect more failures before exiting 1")
    parser.add_argument("--work", type=Path, help="preserve artifacts in a new directory")
    parser.add_argument("--report", type=Path)
    options = parser.parse_args()
    matrices = [options.memory_only, options.supplements_only, options.gas_only, options.words_only,
                options.shapes_only]
    require(sum(matrices) <= 1, "select a single matrix")
    options.isolated = any(matrices)
    require(not options.require_all or (not options.case and not options.skip_corpus
                                        and not options.isolated
                                        and options.target_cairo == "both"),
            "--require-all requires both full profiles")
    require(0 <= options.seed < 2**64 and 0 <= options.extra <= 1024, "seed or count outside domain")
    profiles = {UPSTREAM_VERSION: options.oracle, LEGACY_VERSION: options.legacy_oracle}
    with tempfile.TemporaryDirectory(prefix="hc-sierra-sim-") as tmp:
        work = (options.work or Path(tmp)).resolve()
        if options.work:
            work.mkdir(parents=True, exist_ok=False)
        records = [profile(options, version, oracle, work / version)
                   for version, oracle in profiles.items() if options.target_cairo in ("both", version)]
    if options.report:
        report = {
            "format": "hc-sierra-sim/v1",
            "seed": options.seed,
            "extra": options.extra,
            "generator_sha256": sha256_file(GENERATOR),
            "driver_sha256": sha256_file(LEAN),
            "relations_driver_sha256": sha256_file(DECLARATIONS),
            "relations": relation_index(),
            "scope": "selected" if (options.case or options.skip_corpus or options.isolated
                                    or len(records) < 2) else "both",
            "branch_evidence": ("Lean vs generated paths, upstream core replay where available and "
                                "VM PCs projected onto nonempty statement intervals. Zero-word edges "
                                "cannot be distinguished directly by VM PC."
                                if options.trace else
                                "Lean trace versus generated branch paths. Upstream and VM compare observable outputs or panic data."),
            "effects": "No host interaction. Lean and VM compare range checks and bitwise instances. "
                       "The scalar gas matrix also compares each participant's final gas and the charged entry budget.",
            "proof_boundary": "Lean witnesses the local registry relation. The control interpreter, heap and Haskell model are tests.",
            "specializations": "Concrete source-local declarations and widths. Receipts record release-specific proof scopes.",
            "REQ-FID-3": "open for all programs and operation families without three participants",
            "profiles": records,
        }
        options.report.parent.mkdir(parents=True, exist_ok=True)
        options.report.write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
    if options.require_all:
        require(not any(r["open_participant_gaps"] for r in records),
                "REQ-FID-3 remains open: programs lack a comparison participant")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
