#!/usr/bin/env python3
"""Measure typed-checker coverage on pinned metered Sierra/CASM pairs, read-only.

The default is the release profile: the generated and hash-pinned 2.22.0
corpus (run make corpus first). Cairo 2.22.0 is the only supported target and
the only profile in a release report. --legacy adds the committed 2.19.6
corpus, which is legacy, outside the release gate and pending removal; such a
report is not a release report. A successful checker receipt is required for
every positive classification. Loss of a previous proof fails the regression
gate. This never authorizes an artifact.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from functools import cache
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import check_math_coverage as math  # noqa: E402
import outcome_image  # noqa: E402
import semantic_coverage as semantic  # noqa: E402
import safe_coverage as safe  # noqa: E402
import typed_runs  # noqa: E402
import native_outcomes  # noqa: E402
import entry_coverage  # noqa: E402
import funded_coverage  # noqa: E402
import charged_runs  # noqa: E402
import charged_network  # noqa: E402
import check_cursor_coverage as cursors  # noqa: E402
import trust_policy as trust_policy_v2  # noqa: E402
import returned_calls  # noqa: E402

# The only supported target. A release report contains exactly this profile.
RELEASE = "2.22.0"
# Legacy profile, outside the release gate and pending removal. Kept for
# make legacy-2.19.6 and for tests that use its committed corpus as fixtures.
LEGACY_VERSION = "2.19.6"
LEGACY = ROOT / "conformance/corpus"
CURRENT = ROOT / "build/targets/2.22.0/corpus"
PROFILE = ROOT / "conformance/profiles/2.22.0"
CLASSES = ("typed", "conditional", "partial", "unsupported")
# Pins are independent of both producers and of the generated report. A new
# corpus, even of the same size, requires review of the obligations it covers.
MANIFESTS = {
    "2.19.6": ("d5e2ac95e7307e127dd7a6ab587811d2ccfe4edae5290ac36d4dd3af1f99779c", 26612),
    "2.22.0": ("549cbdf591a506c14cd8c1600dfa512515fd58fea62594b948eda281512ed025", 26441),
}
# Hash the classification at each pinned statement. A proof on one
# specialization must never make up for a lost proof on another.
# Opaque handle domains moved 120 invocations per release, on the two routes
# together, from uncovered to covered (store, structural, struct and local-store
# rules over the new opaque handle domains); none lost coverage.
# The digest includes the rules version, so it also separates receipt-free
# from receipt-bound rows: packet, cursor and dispatch rows carry their own versions.
# The 2.22.0 pins were measured after all six branches of the third integration
# pass met. Against the previous pins 4,604 reference and 4,615 native rows
# changed their rule version (packet, cursor and dispatch rules); no invocation
# gained or lost coverage. Merging the operation rules, ownership, typing and
# target branches then covered 1,109 reference and 1,100 native rows that were
# open and changed no other row. Compared by row with a report of each merged
# branch, no row lost its rule. The legacy 2.19.6 pins were measured before that
# merge. They are stale, and the release gate does not read them.
# Review every change of a pin row by row. If a change only covers open rows,
# clearing the rows of its new rules must give the previous digests.
REFERENCE_OPERATIONS = {
    "2.19.6": "44b0de9c3c75689b780d9a709bbaa316677681c736c0bd68e4e0b87a4621d641",
    "2.22.0": "618d97e438b33f64e0ffbee535744bb23494ec3077ae67f0d9d7b387b950f2dd",
}
# Native IDs, order and declarations can differ from the reference. Bind
# assignments to each reviewed native Sierra image under its release.
NATIVE_OPERATIONS = {
    "2.19.6": "2d731fffd29e993a4b1f1517ef9cd6d7f5edb30afefa5c60f57a72119376bbba",
    "2.22.0": "21b5729053b7fbb902210eae8d48bc78ec17b8a8581973ad9829b18b75024294",
}
ROUTES = ("reference", "native")


def same_on_routes(value):
    """One reviewed value for each producer route, as separate exact copies."""
    return {route: deepcopy(value) for route in ROUTES}


# Functions and statements on each producer route. Native Sierra can have
# a different shape, so a receipt is compared with its own route's floor.
TYPED_FLOOR = {"ap_revocation": same_on_routes((2, 14)), "boolean_ops": same_on_routes((2, 28)),
               "bounded_guarantees": same_on_routes((3, 37)), "bounded_nonzero": same_on_routes((2, 9)),
               "conversions": same_on_routes((2, 81)), "felt_arith": same_on_routes((2, 28)),
               "gas_balance": same_on_routes((1, 6)),
               "i128_ops": {"reference": (3, 177), "native": (3, 179)},
               "int_consts": same_on_routes((4, 62)), "legacy_constants": same_on_routes((1, 5)),
               "sint_ops": {"reference": (6, 589), "native": (6, 597)},
               "sn_addresses": same_on_routes((4, 63)),
               "u512_divmod": {"reference": (3, 120), "native": (4, 133)}}

# Separate proofs of a complete Sierra return family. These cases stay
# conditional under the existing deterministic, raw-uniqueness checker.
# Entries give functions, statements and terminal error arms in the open function.
# Loops and recursive functions whose books are forged one field at a time, and then the
# declared sizes of the data they return.
RECURSIVE = ("amm_swap", "closures", "loop_break", "loop_sum", "mutual_recursion", "recursion_fib")

OUTCOME_FLOOR = {"u32_math": (6, 69, 3), "u64_math": (5, 75, 2), "u128_math": (5, 97, 2),
                 "integer_sqrt": (4, 46, 1), "div_rem": (4, 81, 1), "panic_path": (5, 46, 2),
                 "wide_mul": (4, 52, 1), "tuple_struct": (7, 233, 10), "small_checks": (5, 106, 2),
                 "u256_math": (6, 263, 2), "u256_muldiv": (6, 355, 1),
                 "i8_math": (9, 165, 4), "struct_option": (5, 171, 2),
                 "i128_math": (9, 230, 7), "storage_roundtrip": (4, 29, 1),
                 "match_enum": (5, 119, 1)}

# Per-program runs, steps through RET, allocated outcomes and complete
# sparse assignments. The three-way enum has different legacy and v2 dispatch.
MATCH_V2 = (14, 226, 7, "94e386ac85074b6bc17a7c72a923921045937d765dd0c3bec4d03c19ba0dbfdf")
OUTCOME_RUNS = {
    "match_enum": (14, 204, 7, "02ca10e2dad126a76315f72e892018e55a9cc69f575c9031bc7b29a94698b8c0"),
    "storage_roundtrip": (11, 138, 6, "ac067919fbb9b80ad2bad07195c6b3ccc9bf8019a867dabeca200ecf35377f34"),
    "i128_math": (22, 1926, 14, "3c1eb8b1077e18874fea3a92e012e223b184a6c09bbe5f755f47e56ca8dd2569"),
    "i8_math": (19, 370, 13, "8c0cd7004649832826fa1857f69a4b0f421a6934b7ecbc8edba0c117cf3844c5"),
    "struct_option": (14, 369, 8, "cdb3125caba968698e7ce5ad4f8f0db22d97ca2f4943a7914a9bf0466292c921"),
    "u32_math": (10, 163, 7, "336f7c7f79a4e41ab30924b05f0057a9bf62f06e245c1abee5229346deef6eda"),
    "u64_math": (9, 132, 6, "8e4facce9777376c1cdfed42c440951cb6c0390b2516781ca0da91db514151af"),
    "u128_math": (10, 296, 7, "04c326cec5ad2e0f854d709341684ae3be5afc63c6f195112d17f4c6cebfc1f6"),
    "integer_sqrt": (8, 282, 5, "7421cd8ee3647764a334e6bff40a321dd20b172ae222cd041268617f1826435f"),
    "div_rem": (7, 174, 4, "f579bb7b314b10c73b8dc3d8450b6939c6cf38694b796a4796a5ff4633d6b02d"),
    "panic_path": (9, 89, 7, "d4893ba964dd5e880f3ebe716c2da65f3a2fc702773cfa4ced920e5c72b2cb6d"),
    "wide_mul": (7, 136, 4, "cd851a54bcc8d42f9f34e7be7d4c263a5a1ea2fa01c7b5b9a972447e1440ec62"),
    "tuple_struct": (13, 285, 10, "bed332a3e1815e1eb28c6aa5efecc2eca3a120d90dd25137f664222b9bb8cc32"),
    "small_checks": (11, 183, 9, "e7d348efef580ca051243c16347488e0d0925f92576fdb1247c5a59de5db6641"),
    "u256_math": (11, 1152, 7, "c7603aed22032b0a8237497a4306799e19ff07e8dafde1f39afd09cf43def6d8"),
    "u256_muldiv": (11, 2554, 6, "03ebaa668f6e775da533e1225f0282b8c1f39d14b7adcb0fa26bc951b3363eea"),
}

# Single-program proof replays and rejection controls on each route.
SOURCE_PROOFS = {
    "legacy_constants": ("constants", 1, 20),
    "felt_arith": ("field", 10, 202),
    "boolean_ops": ("boolean", 5, 123),
    "bounded_nonzero": ("bounded", 43, 286),
    "bounded_guarantees": ("guarantees", 20, 460),
    "ap_revocation": ("revocation", 10, 147),
    "int_consts": ("integers", 13, 322),
    "gas_balance": ("gas-balance", 9, 200),
    "conversions": ("conversions", 14, 453),
    "sn_addresses": ("addresses", 32, 674),
    # The generic integer-core policy (SOURCE_MODELS below), no closed file.
    "i128_ops": ("int-core", 25, 182),
    "sint_ops": ("int-core", 67, 756),
}
# Releases on which each source proof is registered. A case outside a
# release's set must have no source evidence there, and vice versa.
SOURCE_VERSIONS = dict.fromkeys(
    ["legacy_constants", "felt_arith", "boolean_ops", "bounded_nonzero", "bounded_guarantees",
     "ap_revocation", "int_consts", "gas_balance", "conversions", "sn_addresses"], ("2.19.6", "2.22.0"))
SOURCE_VERSIONS.update(dict.fromkeys(["i128_ops", "sint_ops"], ("2.22.0",)))
# Metering mode the installed checker reports for each source proof.
SOURCE_METERING = {
    "legacy_constants": "empty-gas-ledger", "felt_arith": "empty-gas-ledger", "boolean_ops": "empty-gas-ledger",
    "bounded_nonzero": "empty-gas-ledger", "bounded_guarantees": "empty-gas-ledger",
    "ap_revocation": "empty-gas-ledger", "int_consts": "empty-gas-ledger", "gas_balance": "fixed-gas-reads",
    "conversions": "empty-gas-ledger", "sn_addresses": "empty-gas-ledger", "i128_ops": "empty-gas-ledger",
    "sint_ops": "empty-gas-ledger",
}
# Substitution control: a different valid corpus source submitted against
# this program's artifacts, and the diagnostic the checker must give.
SOURCE_SUBSTITUTES = {
    "legacy_constants": ("boolean_ops", "OBL-SRC-TRANSLATION:"),
    "felt_arith": ("boolean_ops", "OBL-SRC-TRANSLATION:"),
    "boolean_ops": ("felt_arith", "OBL-SRC-TRANSLATION:"),
    "bounded_nonzero": ("boolean_ops", "OBL-SRC-TRANSLATION:"),
    "bounded_guarantees": ("boolean_ops", "OBL-SRC-TRANSLATION:"),
    "ap_revocation": ("boolean_ops", "OBL-SRC-TRANSLATION:"),
    "int_consts": ("boolean_ops", "OBL-SRC-TRANSLATION:"),
    # A gas ledger cannot be used for an empty-ledger source.
    "gas_balance": ("boolean_ops", "OBL-SRC-META:"),
    "conversions": ("boolean_ops", "OBL-SRC-TRANSLATION:"),
    "sn_addresses": ("boolean_ops", "OBL-SRC-META:"),
    # The substitute is a closed file, whose solver refuses certified alignments.
    "i128_ops": ("boolean_ops", "OBL-SRC-META:"),
    "sint_ops": ("boolean_ops", "OBL-SRC-META:"),
}


# These cases are proved by the generic `Kind.derived` policy under the named
# source model, not by a closed file. Their receipts carry the program label
# "derived"; the source digest identifies the program.
DERIVED = "derived"
INT_CORE = "derived-int/v1"
MODELS = ("derived-core/v1", INT_CORE)
SOURCE_MODELS = {"i128_ops": INT_CORE, "sint_ops": INT_CORE}
# Every aligned statement of a derived case. The policy reads alignments from
# the certificate, so the driver's solver cannot refuse a coordinated change of
# the certificate and cost row. The driver lists these rows and the installed
# checker must refuse the change at every one of them.
SOURCE_ALIGNMENTS = {
    "i128_ops": {"reference": [3, 9, 17, 23, 31, 35, 41, 45, 51, 58, 62, 71, 78, 82, 91, 96, 101, 106, 129, 134],
                 "native": [3, 9, 17, 23, 31, 35, 41, 45, 51, 58, 65, 72, 79, 86, 93, 98, 103, 108, 131, 136]},
    "sint_ops": {"reference": [3, 10, 14, 25, 32, 36, 47, 53, 59, 63, 67, 72, 77, 82, 103, 110, 114, 125, 132, 136,
                               147, 153, 161, 165, 170, 175, 180, 185, 210, 217, 221, 232, 239, 243, 254, 260, 268,
                               272, 277, 282, 287, 292, 317, 324, 328, 339, 346, 350, 361, 367, 375, 379, 384, 389,
                               394, 399, 423, 428, 435, 440, 447, 452, 458, 463, 469, 473, 478, 483, 489, 494, 500,
                               506],
                 "native": [3, 10, 17, 26, 33, 40, 49, 55, 61, 65, 69, 74, 79, 84, 105, 112, 119, 128, 135, 142,
                            151, 157, 165, 169, 174, 179, 184, 189, 214, 221, 228, 237, 244, 251, 260, 266, 274,
                            278, 283, 288, 293, 298, 323, 330, 337, 346, 353, 360, 369, 375, 383, 387, 392, 397,
                            402, 407, 431, 436, 443, 448, 455, 460, 466, 471, 477, 481, 486, 491, 497, 502, 508,
                            514]},
}


def derived(case):
    return case in SOURCE_PROOFS and case in SOURCE_MODELS


def registered(version, case):
    """A source proof applies only on the releases it is registered for."""
    return case in SOURCE_PROOFS and version in SOURCE_VERSIONS.get(case, ())


def source_cases(version):
    return {case for case in SOURCE_PROOFS if registered(version, case)}


# External traces are optional. Both routes must reject every changed register
# and cell, including the finite-domain frame and input replacement controls.
VM_REFUSALS = {"felt_arith": 873, "boolean_ops": 474, "bounded_nonzero": 1717, "legacy_constants": 26}


def ensure(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def route_policy(table, case, route, message=None):
    """Look up an exact per-route policy. A missing route is never inherited."""
    ensure(case in table and isinstance(table[case], dict) and set(table[case]) == set(ROUTES)
           and route in ROUTES, message or f"{case}/{route}: no exact per-route policy")
    return table[case][route]


def source_scopes(case, route):
    """Only the exact program's indexed obligations may appear in a backend receipt."""
    policy = route_policy(SOURCE_OBLIGATIONS, case, route, f"{case}: unexpected proof scopes")
    return dict(Counter(scope for _, scope in policy))


def check_source_scopes(case, route, scopes):
    expected = source_scopes(case, route)
    ensure(case in SOURCE_PROOFS and json.dumps(scopes, sort_keys=True) == json.dumps(expected, sort_keys=True),
           f"{case}: unexpected proof scopes")


# Each row is [call statement, callee entry statement]. The two compilers
# may use unrelated libfunc and function identifiers.
# Keyed by producer route; each route has its own exact list.
SOURCE_CALLS = {
    "legacy_constants": same_on_routes([]), "felt_arith": same_on_routes([[26, 0]]),
    "boolean_ops": same_on_routes([[20, 0], [24, 0]]),
    "bounded_nonzero": same_on_routes([[7, 0]]),
    "bounded_guarantees": same_on_routes([[20, 10], [23, 10], [26, 0], [29, 0], [32, 0]]),
    "ap_revocation": same_on_routes([[12, 0]]), "int_consts": same_on_routes([[54, 0], [55, 20], [58, 40]]),
    "gas_balance": same_on_routes([]),
    "conversions": same_on_routes([[44, 0]]),
    "sn_addresses": same_on_routes([[33, 0], [37, 0], [41, 0], [45, 11], [49, 11], [50, 22]]),
    "i128_ops": {"reference": [[144, 0], [150, 0], [156, 0], [160, 128], [164, 128], [168, 128], [172, 128]],
                 "native": [[146, 0], [152, 0], [158, 0], [162, 130], [166, 130], [170, 130], [174, 130]]},
    "sint_ops": {"reference": [[519, 0], [524, 0], [530, 100], [536, 100], [542, 207], [548, 207], [554, 314],
                               [560, 314], [564, 421], [568, 421], [572, 421], [576, 421], [580, 421], [584, 421]],
                 "native": [[527, 0], [532, 0], [538, 102], [544, 102], [550, 211], [556, 211], [562, 320],
                            [568, 320], [572, 429], [576, 429], [580, 429], [584, 429], [588, 429], [592, 429]]},
}


def direct_calls(case, program):
    """Resolve every actual call independently of the checker and producer's labels."""
    declared = {d["id"]["id"]: d["long_id"] for d in program["libfunc_declarations"]}
    functions = {f["id"]["id"]: f for f in program["funcs"]}
    ensure(len(declared) == len(program["libfunc_declarations"]) and len(functions) == len(program["funcs"]),
           f"{case}: duplicate call declaration")
    pairs = []
    for index, st in enumerate(program["statements"]):
        if "Invocation" not in st:
            continue
        inv = st["Invocation"]
        d = declared[inv["libfunc_id"]["id"]]
        ensure(d["generic_id"] not in ("coupon_call", "dummy_function_call"), f"{case}: unsupported call")
        if d["generic_id"] != "function_call":
            continue
        generic, branches = d["generic_args"], inv["branches"]
        ensure(len(generic) == 1 and set(generic[0]) == {"UserFunc"} and len(branches) == 1
               and branches[0]["target"] == "Fallthrough" and index + 1 < len(program["statements"]),
               f"{case}: wrong direct call or continuation at {index}")
        target = generic[0]["UserFunc"]["id"]
        ensure(type(target) is int and target in functions, f"{case}: unknown callee at {index}")
        callee = functions[target]
        ensure(len(inv["args"]) == len(callee["params"])
               and len(branches[0]["results"]) == len(callee["signature"]["ret_types"]),
               f"{case}: wrong direct call arity at {index}")
        pairs.append([index, callee["entry_point"]])
    return pairs


def check_calls(case, route, program, receipt):
    """Only the reviewed calls of a registered program may support its source proof."""
    pairs = direct_calls(case, program)
    expected = route_policy(SOURCE_CALLS, case, route, f"{case}: unexpected direct call sites or targets")
    ensure(json.dumps(expected) == json.dumps(pairs)
           and json.dumps(receipt.get("direct_calls")) == json.dumps(pairs)
           and receipt.get("every_invocation") is True, f"{case}: unexpected direct call sites or targets")
    return pairs


def whole_program_counts(version, rows, route):
    """Count child calls only in the exact programs with checked source evidence."""
    programs = invocations = standalone = embedded = 0
    for row in rows:
        if not registered(version, row["case"]) or route not in row["operations"]:
            continue
        proof = row["source_receipts"][route]
        uses = row["operations"][route]["rows"]
        calls = [i for i, _ in proof["direct_calls"]]
        ensure(calls == [i for i, site in enumerate(uses) if site and site[1] == "function_call"]
               == [i for i, site in enumerate(uses) if site and site[2] is None],
               f"{row['case']}/{route}: local proof or call coverage changed")
        programs += 1
        invocations += sum(site is not None for site in uses)
        standalone += sum(site is not None and site[2] is not None for site in uses)
        embedded += len(calls)
    ensure(invocations == standalone + embedded, "overlapping invocation evidence")
    return dict(programs=programs, invocations=invocations, local=standalone, direct_calls=embedded)


def expected_metered(version, case, hashes, native):
    """Reconstruct the full installed-checker receipt independently of its output."""
    ensure(registered(version, case) and version in MANIFESTS, "unregistered metered source proof")
    route = "native" if native else "reference"
    functions, statements = route_policy(TYPED_FLOOR, case, route)
    backend = {"format": "hc-check/sierra-casm/v1", "mode": "metered", "scope": "complete", "kernel": True,
               "proof_scopes": source_scopes(case, route)}
    for key in ("sierra", "casm", "certificate", "meta", "costs"):
        backend[key + "_sha256"] = hashes[key]
    receipt = {"format": "hc-check/source-metered/v2", "scope": "exact-source-all-entries",
               "program": DERIVED if derived(case) else case, "source_sha256": hashes["source"],
               "upstream": "cairo-lang-" + version,
               "functions": functions, "statements": statements, "route": "lir-sierra" if native else "sierra",
               "sierra": "total-unique-on-admissible-inputs", "universal_scope": "Automatic.Run",
               "execution": "all-source-inputs-through-ret",
               "metering": SOURCE_METERING[case],
               "theorem": "HairyCairoChecker.Source.Invocations.sound", "backend": backend,
               "direct_calls": [pair.copy() for pair in route_policy(SOURCE_CALLS, case, route)],
               "every_invocation": True,
               "compatibility": "not-assessed", "producer_provenance": "not-attested", "production": False}
    if derived(case):
        receipt["source_model"] = SOURCE_MODELS[case]
    if native:
        receipt.update(lir_sha256=hashes["lir"], lir_certificate_sha256=hashes["lir_certificate"],
                       composition="HairyCairoChecker.Source.Metered.lowered")
    return receipt


def refuse_alignments(version, case, native, files, work, refused):
    """Change one certified alignment and its cost row together, for every row."""
    costs, cert = (json.loads(files[key].read_bytes()) for key in ("costs", "certificate"))
    rows = costs["ap_changes"]
    ensure([row["statement"] for row in rows]
           == route_policy(SOURCE_ALIGNMENTS, case, "native" if native else "reference"),
           f"{version}/{case}: aligned statements changed")
    paths = {"costs": work / "aligned-costs.json", "certificate": work / "aligned-cert.json"}
    for row in rows:
        site = cert["statements"][row["statement"]]
        old = row["ap_change"]
        ensure(site["align"] == old, f"{version}/{case}: detached alignment at {row['statement']}")
        row["ap_change"] = site["align"] = int(old == 0)
        paths["costs"].write_text(json.dumps(costs))
        paths["certificate"].write_text(json.dumps(cert))
        refused(paths)
        row["ap_change"] = site["align"] = old


def installed_metered(checker, version, case, files, work):
    """Require the installed proof on the same bytes as the independent driver."""
    native = "lir" in files

    def command(inputs, profile=version, placed=native):
        lir = ["--lir", inputs["lir"], inputs["lir_certificate"]] if placed else []
        return [checker, "source-check-metered", profile, inputs["source"], inputs["sierra"],
                inputs["casm"], inputs["certificate"], *lir, "--meta", inputs["meta"],
                "--costs", inputs["costs"], "--json"]

    proc = run(*command(files))
    ensure(proc.returncode == 0, f"{version}/{case}: installed source proof failed: {proc.stderr[:400]}")
    receipt = json.loads(proc.stdout)
    check_calls(case, "native" if native else "reference", json.loads(files["sierra"].read_bytes()), receipt)
    hashes = {key: digest(path) for key, path in files.items()}
    expected = expected_metered(version, case, hashes, native)
    ensure(json.dumps(receipt, sort_keys=True) == json.dumps(expected, sort_keys=True),
           f"{version}/{case}: installed metered receipt mismatch")

    def refused(args, diagnostic):
        result = run(*args)
        ensure(result.returncode == 1 and not result.stdout and result.stderr.startswith("rejected: " + diagnostic),
               f"{version}/{case}: expected {diagnostic}, got {result.returncode} {result.stderr[:250]}")

    changed = work / "changed-input"
    changed.write_bytes(files["source"].read_bytes() + b"\n")
    if derived(case):
        # The reader accepts the edited unit. Its receipt binds the edited
        # bytes, so it can never stand in for the registered source.
        spaced = run(*command(dict(files, source=changed)))
        ensure(spaced.returncode == 0, f"{version}/{case}: whitespace-edited derived source refused")
        edited = json.loads(spaced.stdout)
        ensure(edited.get("source_sha256") == digest(changed) != hashes["source"]
               and json.dumps(edited, sort_keys=True) != json.dumps(expected, sort_keys=True),
               f"{version}/{case}: derived receipt not bound to the source digest")
        refuse_alignments(version, case, native, files, work, lambda changed: refused(
            command({**files, **changed}), "OBL-SRC-TRANSLATION: OBL-GLUE-"))
    else:
        refused(command(dict(files, source=changed)), "OBL-SRC-SCOPE:")
    # Valid file, wrong semantics. Selecting a program by supplied label would miss this.
    other, diagnostic = SOURCE_SUBSTITUTES[case]
    ensure(other != case, f"{case}: substitution control must use a different source")
    refused(command(dict(files, source=files["source"].parents[1] / other / "program.cairo")), diagnostic)
    profiles = [release for release in MANIFESTS if release != version]
    ensure(profiles, f"{version}: no other release for the profile control")
    for release in profiles:
        refused(command(files, release), "OBL-SRC-PROFILE:")
    for key in ["meta", "costs"]:
        data = json.loads(files[key].read_bytes())
        data["sierra_sha256"] = "0" * 64
        changed.write_text(json.dumps(data))
        refused(command({**files, key: changed}), "OBL-SRC-META:")
    code = json.loads(files["casm"].read_bytes())
    code["instructions"][0]["size"] += 1
    changed.write_text(json.dumps(code))
    refused(command(dict(files, casm=changed)), "OBL-AUTO-CASM: instruction boundaries differ")
    if native:
        refused(command(files, placed=False), "OBL-SRC-PROFILE:")
        changed.write_bytes(files["lir"].read_bytes() + b"\n")
        refused(command(dict(files, lir=changed)), "LIR: artifact digest mismatch")
    missing = subprocess.run(command(files)[:-3] + ["--json"], capture_output=True, text=True, timeout=30)
    ensure(missing.returncode == 2 and not missing.stdout and missing.stderr.startswith("OBL-SRC-SCOPE:"),
           f"{version}/{case}: missing costs did not fail at usage check")
    return receipt


def pinned(version, base):
    """No silent denominator changes from missing directories or stale materializations."""
    pins = LEGACY if version == LEGACY_VERSION else PROFILE
    ensure(digest(pins / "MANIFEST.sha256") == MANIFESTS[version][0],
           f"{version}: manifest changed, review the semantic typing floor")
    for name in ("MANIFEST.sha256", "PROVENANCE.json"):
        ensure((pins / name).read_bytes() == (base / name).read_bytes(),
               f"{version}: {name} differs from the release pin")
    provenance = json.loads((base / "PROVENANCE.json").read_bytes())
    ensure(provenance["oracle"] == "cairo-lang " + version, "wrong corpus profile")
    entries = {}
    for line in (pins / "MANIFEST.sha256").read_text().splitlines():
        checksum, name = line.split("  ", 1)
        ensure(name not in entries, f"duplicate manifest entry {name}")
        entries[name] = checksum
    actual = {f.relative_to(base).as_posix() for f in base.glob("*/*") if f.is_file()}
    ensure(actual == set(entries), f"{version}: corpus inventory differs from the manifest")
    for name, checksum in entries.items():
        ensure(digest(base / name) == checksum, f"changed {version} artifact {name}")
    cases = sorted(Path(key).parent.name for key in entries if key.endswith("/program.sierra.json"))
    ensure(cases and all(f"{case}/program.casm.json" in entries for case in cases),
           f"{version}: no programs or missing CASM")
    return cases


def check_floor(version, cases, rows):
    """Check individual obligations before computing or publishing aggregates.

    Native shapes are checked whenever the row carries native Sierra."""
    ensure(len(set(cases)) == len(cases) == len(rows) == 100
           and {r["case"] for r in rows} == set(cases) and TYPED_FLOOR.keys() <= set(cases),
           f"{version}: missing, duplicate or unexpected coverage case")
    for row in rows:
        case = row["case"]
        size = (row["functions"], row["statements"])
        ensure(all(type(k) is int and k > 0 for k in size), f"{version}/{case}: invalid program size")
        ensure(row["status"] in ("conditional", "typed"), f"{version}/{case}: lost complete backend proof")
        if case in TYPED_FLOOR:
            ensure(row["status"] == "typed" and size == route_policy(TYPED_FLOOR, case, "reference"),
                   f"{version}/{case}: lost all-functions typing proof or changed scope")
            if isinstance(row.get("native_sierra"), str):
                native = json.loads(row["native_sierra"])
                ensure((len(native["funcs"]), len(native["statements"]))
                       == route_policy(TYPED_FLOOR, case, "native"),
                       f"{version}/{case}: changed native typing scope")
    ensure(sum(r["functions"] for r in rows) == 650
           and sum(r["statements"] for r in rows) == MANIFESTS[version][1],
           f"{version}: changed coverage denominator")


def run(*command):
    proc = subprocess.run(command, capture_output=True, text=True, timeout=120)
    if proc.returncode not in (0, 1) or "panicked at" in proc.stderr:
        raise ValueError(f"failed {command}: exit {proc.returncode}\n{proc.stderr[:700]}")
    return proc


def receipt_ok(receipt, files):
    expected = {"format": "hc-check/sierra-casm/v1", "mode": "metered", "scope": "complete"}
    ensure(receipt.get("kernel") is True and all(receipt.get(k) == v for k, v in expected.items()),
           f"unexpected backend receipt {receipt}")
    for key, path in files.items():
        ensure(receipt[key + "_sha256"] == digest(path), f"wrong receipt binding for {path}")


@cache
def operation_rules():
    """Check the audited inventory before interpreting any positive site."""
    inventory = math.lean_inventory()
    math.check_snapshot(math.report(json.loads(math.CATALOG.read_bytes()), inventory), math.REPORT.read_text())
    return math.site_rules(inventory)


# Every static obligation comes from a single registry implementation.
# The other slots arise independently from transport, the runtime and the
# actual fragment. Distinct obligations can share one Sierra statement.
STATIC_SCOPES = {
    "deferred", "external_empty_enum", "external_system", "external_debug", "external_cheatcode",
    "external_arena", "external_squash", "external_dictionary", "external_air", "external_random",
    "external_rc96", "comparison_token", "external_circuit", "allocation", "gas_metadata", "runtime_table",
}
SCOPE_ORDER = {"external_boxed_guarantee": 0, "runtime_return": 1,
               **dict.fromkeys(STATIC_SCOPES, 2), "range_check": 3}
REFERENCE_OBLIGATIONS = {
    "2.19.6": "2682fd2be0e10cd2cb82a3d2428f257f3e02cd954ae57ad98d303c56b0cd9097",
    "2.22.0": "cbc4b71c535c2d94607ed535440adacaf5e2ab3dedd42bfa88ef1fcbe1542730",
}
# Programs whose range_check rows the kernel's range-segment verdict removes
# (Report.rcSegment, V1.check_rc), per release and route. Exact in both
# directions: see check_range_segments.
RANGE_DISCHARGED = {
    "2.19.6": {
        "reference": [
            "account_multisig", "amm_swap", "array_ops", "bitwise_u256", "bounded_guarantees", "closures",
            "conversions", "dict_entry", "dict_felt", "div_rem", "ec_points", "erc20_allowance",
            "erc20_event_serde", "erc20_supply_u256", "erc20_transfer", "felt_compare", "felt_div",
            "generics_traits", "hash_mix", "i128_math", "i128_ops", "i8_math", "insertion_sort", "integer_sqrt",
            "keccak_u256", "loop_break", "loop_sum", "merkle_claim", "multicall_calldata", "mutual_recursion",
            "nested_arrays", "nullable_box", "option_result", "panic_path", "pedersen_hash", "poseidon_hash",
            "qm31_ops", "range_iterator", "range_signed", "recursion_fib", "serde_roundtrip", "sha256_words",
            "shifts_pow2", "sint_ops", "small_checks", "sn_addresses", "sn_calls", "sn_cheatcode",
            "sn_secp256k1", "sn_secp256r1", "sn_storage", "span_slice", "storage_roundtrip", "struct_option",
            "tuple_struct", "tx_nonce_hash", "u128_math", "u16_math", "u256_checked_math", "u256_divmod",
            "u256_inv_mod", "u256_math", "u256_muldiv", "u32_math", "u512_divmod", "u64_math", "u8_math",
            "uint_narrow", "wide_mul"
        ],
        "native": [
            "account_multisig", "amm_swap", "array_ops", "bitwise_u256", "bounded_guarantees", "closures",
            "conversions", "dict_entry", "dict_felt", "div_rem", "ec_points", "erc20_allowance",
            "erc20_event_serde", "erc20_supply_u256", "erc20_transfer", "felt_compare", "felt_div",
            "generics_traits", "hash_mix", "i128_math", "i128_ops", "i8_math", "insertion_sort", "integer_sqrt",
            "keccak_u256", "loop_break", "loop_sum", "merkle_claim", "multicall_calldata", "mutual_recursion",
            "nested_arrays", "nullable_box", "option_result", "panic_path", "pedersen_hash", "poseidon_hash",
            "qm31_ops", "range_iterator", "range_signed", "recursion_fib", "serde_roundtrip", "sha256_words",
            "shifts_pow2", "sint_ops", "small_checks", "sn_addresses", "sn_calls", "sn_cheatcode",
            "sn_secp256k1", "sn_secp256r1", "sn_storage", "span_slice", "storage_roundtrip", "struct_option",
            "tuple_struct", "tx_nonce_hash", "u128_math", "u16_math", "u256_checked_math", "u256_divmod",
            "u256_inv_mod", "u256_math", "u256_muldiv", "u32_math", "u512_divmod", "u64_math", "u8_math",
            "uint_narrow", "wide_mul"
        ],
    },
    "2.22.0": {
        "reference": [
            "account_multisig", "amm_swap", "array_ops", "bitwise_u256", "bounded_guarantees", "boxes_spans",
            "byte_array", "bytes31_ops", "closures", "conversions", "dict_entry", "dict_felt", "div_rem",
            "ec_points", "enum_payloads", "erc20_allowance", "erc20_event_serde", "erc20_supply_u256",
            "erc20_transfer", "felt_compare", "felt_div", "generics_traits", "hash_mix", "i128_math",
            "i128_ops", "i8_math", "insertion_sort", "integer_sqrt", "keccak_u256", "loop_break", "loop_sum",
            "match_enum", "merkle_claim", "multicall_calldata", "mutual_recursion", "nested_arrays",
            "nullable_box", "option_result", "panic_message", "panic_path", "pedersen_hash", "poseidon_hash",
            "qm31_ops", "range_iterator", "range_signed", "recursion_fib", "serde_roundtrip", "sha256_words",
            "sha512_block", "shifts_pow2", "sint_ops", "small_checks", "sn_addresses", "sn_calls",
            "sn_cheatcode", "sn_secp256k1", "sn_secp256r1", "sn_storage", "span_slice", "storage_roundtrip",
            "struct_option", "tuple_struct", "tx_nonce_hash", "u128_math", "u16_math", "u256_checked_math",
            "u256_divmod", "u256_inv_mod", "u256_math", "u256_muldiv", "u32_math", "u512_divmod", "u64_math",
            "u8_math", "uint_narrow", "wide_mul"
        ],
        "native": [
            "account_multisig", "amm_swap", "array_ops", "bitwise_u256", "bounded_guarantees", "boxes_spans",
            "byte_array", "bytes31_ops", "closures", "conversions", "dict_entry", "dict_felt", "div_rem",
            "ec_points", "enum_payloads", "erc20_allowance", "erc20_event_serde", "erc20_supply_u256",
            "erc20_transfer", "felt_compare", "felt_div", "generics_traits", "hash_mix", "i128_math",
            "i128_ops", "i8_math", "insertion_sort", "integer_sqrt", "keccak_u256", "loop_break", "loop_sum",
            "match_enum", "merkle_claim", "multicall_calldata", "mutual_recursion", "nested_arrays",
            "nullable_box", "option_result", "panic_message", "panic_path", "pedersen_hash", "poseidon_hash",
            "qm31_ops", "range_iterator", "range_signed", "recursion_fib", "serde_roundtrip", "sha256_words",
            "sha512_block", "shifts_pow2", "sint_ops", "small_checks", "sn_addresses", "sn_calls",
            "sn_cheatcode", "sn_secp256k1", "sn_secp256r1", "sn_storage", "span_slice", "storage_roundtrip",
            "struct_option", "tuple_struct", "tx_nonce_hash", "u128_math", "u16_math", "u256_checked_math",
            "u256_divmod", "u256_inv_mod", "u256_math", "u256_muldiv", "u32_math", "u512_divmod", "u64_math",
            "u8_math", "uint_narrow", "wide_mul"
        ],
    },
}
# The subset of RANGE_DISCHARGED whose verdict also rests on the runner's return
# word after the bytecode (Report.rcTail, V1.RcTail): the artifact has a
# runtime_return row, and the gate asks for RANGE_TAIL_POLICY as well.
RANGE_RUNTIME_RETURN = {
    "2.19.6": {
        "reference": [
            "account_multisig", "bitwise_u256", "erc20_allowance", "hash_mix", "keccak_u256", "merkle_claim",
            "pedersen_hash", "poseidon_hash", "shifts_pow2", "sn_secp256k1", "sn_secp256r1", "tx_nonce_hash",
            "u256_checked_math"
        ],
        "native": [
            "account_multisig", "bitwise_u256", "erc20_allowance", "hash_mix", "keccak_u256", "merkle_claim",
            "pedersen_hash", "poseidon_hash", "shifts_pow2", "sn_secp256k1", "sn_secp256r1", "tx_nonce_hash",
            "u256_checked_math"
        ],
    },
    "2.22.0": {
        "reference": [
            "account_multisig", "bitwise_u256", "boxes_spans", "erc20_allowance", "hash_mix", "keccak_u256",
            "merkle_claim", "pedersen_hash", "poseidon_hash", "shifts_pow2", "sn_secp256k1", "sn_secp256r1",
            "tx_nonce_hash", "u256_checked_math"
        ],
        "native": [
            "account_multisig", "bitwise_u256", "boxes_spans", "erc20_allowance", "hash_mix", "keccak_u256",
            "merkle_claim", "pedersen_hash", "poseidon_hash", "shifts_pow2", "sn_secp256k1", "sn_secp256r1",
            "tx_nonce_hash", "u256_checked_math"
        ],
    },
}
# Keyed by producer route. Each list must equal the receipt's indexed
# obligations on that route, which the kernel ties to the selected proof.
SOURCE_OBLIGATIONS = {
    "legacy_constants": same_on_routes([]), "felt_arith": same_on_routes([]), "boolean_ops": same_on_routes([]),
    "bounded_nonzero": same_on_routes([]),
    "bounded_guarantees": same_on_routes([[10, "deferred"], *[[i, "range_check"] for i in range(11, 15)]]),
    "ap_revocation": same_on_routes([]), "int_consts": same_on_routes([]),
    "gas_balance": same_on_routes([[1, "gas_metadata"]]),
    "conversions": same_on_routes([[i, "range_check"] for i in (1, 13, 25)]),
    "sn_addresses": same_on_routes([[0, "range_check"], [11, "range_check"]]),
    "i128_ops": {"reference": [[i, "range_check"] for i in (2, 16, 50, 70, 128)],
                 "native": [[i, "range_check"] for i in (2, 16, 50, 71, 130)]},
    "sint_ops": {"reference": [[i, "range_check"] for i in
                               (2, 24, 46, 102, 124, 146, 209, 231, 253, 316, 338, 360, 422, 434, 446, 457)],
                 "native": [[i, "range_check"] for i in
                            (2, 25, 48, 104, 127, 150, 213, 236, 259, 322, 345, 368, 430, 442, 454, 465)]},
}


# The ownership receipt applies one theorem under two named premises. Without
# a trusted premise write freshness stays open. The separate `contract` field
# records what the opt-in allocator contract `alloc.segments` discharges; the
# release gate counts it only when the trust policy names that id. The `append`
# field records what the second opt-in contract `alloc.provenance` adds to it.
# Both are premises about honest VM runs. Accepted executions can break them
# (docs/spec/02-trust-base.md), so each field carries CONTRACT_STATUS.
# The `calls` field records what the third opt-in contract `alloc.entry` adds to
# both: appends to arrays that functions pass to each other. Part of it is a
# promise of the entry function's caller, and `entries` lists the arguments it is about.
# The `arena` field records what the opt-in arena condition discharges. It is a
# premise about the caller, so it has a status of its own.
CONTRACT_STATUS = "assumed for honest Cairo VM runs, not enforced by a proof"
OWNERSHIP = {
    "format": "hc-check/ownership/v8",
    "theorem": "HairyCairoChecker.V1.Own.program_sound",
    "premises": ["segment layout", "bounded addresses"],
    "open": ["write freshness"],
}
OWNERSHIP_WRITES = ("array_new", "array_append", "into_box")
ALLOCATOR = "alloc.segments"
OWNERSHIP_CONTRACT = {
    "id": ALLOCATOR,
    "premise": "HairyCairoSpec.Trust.AllocatorContract",
    "status": CONTRACT_STATUS,
    "theorem": "HairyCairoChecker.V1.Memory.writes_sound",
    "discharges": ["write freshness"],
    "open": ["array_append provenance"],
}
# Statements whose write obligation the contract theorem covers.
CONTRACT_WRITES = ("array_new", "into_box", "blake2s_compress", "blake2s_compress_guarantees",
                   "blake2s_finalize", "blake2s_finalize_guarantees")
PROVENANCE = "alloc.provenance"
OWNERSHIP_APPEND = {
    "id": PROVENANCE,
    "premise": "HairyCairoSpec.Trust.SegmentProvenance",
    "status": CONTRACT_STATUS,
    "requires": [ALLOCATOR],
    "theorem": "HairyCairoChecker.V1.Memory.memory_sound",
    "discharges": ["array_append provenance"],
}
ENTRY = "alloc.entry"
ENTRY_STATUS = "assumed of the caller and of honest Cairo VM runs, not enforced by this program"
# Every clause of EntryContract. The first five are the caller's guarantee.
ENTRY_ASSUMES = [
    "count: each array argument the entry function owns has one segment",
    "prior: the caller made these segments before the first step, outside program, stack and code",
    "apart: no two array arguments share a cell",
    "ends: each array ends inside its segment, a whole number of elements after its start",
    "held: every other pointer argument is in the entry frame",
    "arrays: a read through a pointer into an array argument stays in its segment",
    "opened: a read through a pointer into a segment the run allocated stays in that segment",
    "others: a read through any other pointer stays in memory made before the run and off the array arguments",
]
OWNERSHIP_CALLS = {
    "id": ENTRY,
    "premise": "HairyCairoSpec.Trust.EntryContract",
    "status": ENTRY_STATUS,
    "assumes": ENTRY_ASSUMES,
    "requires": [ALLOCATOR, PROVENANCE],
    "theorem": "HairyCairoChecker.V1.Memory.calls_sound",
    "discharges": ["array_append provenance"],
}
ARENA = "arena.validated"
ARENA_STATUS = "assumed of the caller, not enforced by this program"
# Every clause of ArenaCondition. Only `accepted` is what the wrapper checks.
ARENA_ASSUMES = [
    "field: memory is indexed by field elements",
    "opened: the first arena record has a table below 2^64 and two zero counters",
    "accepted: the wrapper's arena check ran to its exit on the returned arena pointer",
    "real: every arena, dictionary and range-check pointer used and dictionary start is below 2^64",
    "real: the gas counter of each squash and the range-check cells it consumes are below 2^128",
]
OWNERSHIP_ARENA = {
    "id": ARENA,
    # The wrapper check's name. Gas receipts use it too, for a different premise (GAS_ARENA_ASSUMPTION).
    "name": "SEGMENT-ARENA-VALIDATED",
    "premise": "HairyCairoSpec.Trust.ArenaCondition",
    "status": ARENA_STATUS,
    "assumes": ARENA_ASSUMES,
    "theorem": "HairyCairoChecker.V1.Dictionaries.run_sound",
    "discharges": ["dictionary identity"],
    "alternative": "ill-typed execution",
}
# Each dictionary statement and the scope of its obligation.
ARENA_SITES = {"felt252_dict_new": "external_arena", "felt252_dict_entry_get": "external_dictionary",
               "felt252_dict_entry_finalize": "external_dictionary", "felt252_dict_squash": "external_squash"}
POLICY_STATUS = {ALLOCATOR: CONTRACT_STATUS, PROVENANCE: CONTRACT_STATUS, ENTRY: ENTRY_STATUS,
                 ARENA: ARENA_STATUS}
POLICY_REQUIRES = {PROVENANCE: [ALLOCATOR], ENTRY: [ALLOCATOR, PROVENANCE]}
POLICY_ASSUMES = {ENTRY: ENTRY_ASSUMES, ARENA: ARENA_ASSUMES}
# What the caller promises. --assume-all enables none of them.
CALLER_REQUIREMENTS = frozenset({"host.returned_block", ENTRY, ARENA})
# The ids whose policy entry must carry CONTRACT_STATUS, and no other entry may.
HONEST_RUN = frozenset({ALLOCATOR, PROVENANCE})
# The ids a line rests on for honest runs only: alloc.entry has clauses about pointers.
HONEST_CLAUSES = HONEST_RUN | {ENTRY}
# The policy file (TRUST_POLICY), its structural reader declared_contracts()
# and the pinned loader trust_policy() are shared by every opt-in contract and
# defined once below.


def inspect_ownership(sites, receipt):
    """Pin the receipt and recompute its write statements from the Sierra rows."""
    ensure(isinstance(receipt, dict) and set(receipt) == {*OWNERSHIP, "verified", "writes", "contract", "append", "calls", "arena"}
           and all(json.dumps(receipt[key]) == json.dumps(value) for key, value in OWNERSHIP.items())
           and type(receipt["verified"]) is bool, "invalid ownership receipt")
    writes = [i for i, site in enumerate(sites) if site is not None and site[1] in OWNERSHIP_WRITES]
    ensure(receipt["writes"] == writes, "ownership receipt write sites differ from the statements")
    contract = receipt["contract"]
    ensure(isinstance(contract, dict) and set(contract) == {*OWNERSHIP_CONTRACT, "verified", "sites", "makers", "fresh"}
           and all(json.dumps(contract[key]) == json.dumps(value) for key, value in OWNERSHIP_CONTRACT.items())
           and type(contract["verified"]) is bool, "invalid ownership receipt contract")
    pcs, makers = contract["sites"], contract["makers"]
    ensure((pcs is None) == (makers is None) and all(
        words is None or (isinstance(words, list) and all(type(pc) is int and pc >= 0 for pc in words))
        for words in (pcs, makers)), "invalid ownership receipt contract sites")
    ensure(not contract["verified"] or pcs is not None, "ownership receipt contract verified without sites")
    fresh = [i for i, site in enumerate(sites) if site is not None and site[1] in CONTRACT_WRITES]
    ensure(contract["fresh"] == fresh, "ownership receipt contract sites differ from the statements")
    append = receipt["append"]
    ensure(isinstance(append, dict) and set(append) == {*OWNERSHIP_APPEND, "verified", "fresh"}
           and all(json.dumps(append[key]) == json.dumps(value) for key, value in OWNERSHIP_APPEND.items())
           and type(append["verified"]) is bool, "invalid ownership receipt append")
    # Append.ownedOk contains Write.verifyWrite, so one cannot hold without the other.
    ensure(contract["verified"] or not append["verified"], "ownership receipt append verified without its contract")
    appends = [i for i, site in enumerate(sites) if site is not None and site[1] == "array_append"]
    ensure(append["fresh"] == appends, "ownership receipt append sites differ from the statements")
    calls = receipt["calls"]
    ensure(isinstance(calls, dict) and set(calls) == {*OWNERSHIP_CALLS, "verified", "entries", "fresh"}
           and all(json.dumps(calls[key]) == json.dumps(value) for key, value in OWNERSHIP_CALLS.items())
           and type(calls["verified"]) is bool and isinstance(calls["entries"], list), "invalid ownership receipt calls")
    for entry in calls["entries"]:
        ensure(isinstance(entry, list) and len(entry) == 3 and type(entry[0]) is int and isinstance(entry[1], list)
               and all(isinstance(a, list) and len(a) == 3 and all(type(x) is int for x in a)
                       and a[1] == a[0] + 1 and a[1] < -2 and a[2] >= 0 for a in entry[1])
               and isinstance(entry[2], list) and all(type(x) is int and x < -2 for x in entry[2]),
               "invalid ownership receipt calls entries")
        cells = [x for a in entry[1] for x in a[:2]] + entry[2]
        ensure(len(cells) == len(set(cells)), "invalid ownership receipt calls entries")
    ensure(contract["verified"] or not calls["verified"], "ownership receipt calls verified without its contract")
    ensure(calls["fresh"] == appends, "ownership receipt calls sites differ from the statements")
    arena = receipt["arena"]
    ensure(isinstance(arena, dict) and set(arena) == {*OWNERSHIP_ARENA, "verified", "entries", "sites"}
           and all(json.dumps(arena[key]) == json.dumps(value) for key, value in OWNERSHIP_ARENA.items())
           and type(arena["verified"]) is bool and isinstance(arena["entries"], list)
           and all(type(i) is int and i >= 0 for i in arena["entries"]), "invalid ownership receipt arena")
    dictionary = [i for i, site in enumerate(sites) if site is not None and site[1] in ARENA_SITES]
    ensure(arena["sites"] == dictionary, "ownership receipt arena sites differ from the statements")
    ensure(not arena["verified"] or (dictionary and arena["entries"]),
           "ownership receipt arena verified without a dictionary or an entry")


def arena_entries(program):
    """The functions that take one arena, return one, and take and return no dictionary."""
    holds = {}
    for decl in program["type_declarations"]:
        name, args = decl["long_id"]["generic_id"], decl["long_id"]["generic_args"]
        inner = [holds.get(a["Type"]["id"], 0) for a in args if "Type" in a] if name in ("Struct", "Enum") else []
        special = name in ("SegmentArena", "Felt252Dict", "Felt252DictEntry")
        # 1 for the arena pointer itself, 2 for anything else that holds a pointer.
        holds[decl["id"]["id"]] = 1 if name == "SegmentArena" else 2 if special or any(inner) else 0

    def only(types):
        return [holds[t["id"]] for t in types if holds[t["id"]]] == [1]
    return [f["id"]["id"] for f in program["funcs"]
            if only(f["signature"]["param_types"]) and only(f["signature"]["ret_types"])]


def entry_arrays(program):
    """For each function, its id and how many arrays it receives and owns.

    An array counts if it is a parameter or a field of a tuple or struct
    parameter. One in a snapshot is not owned. One in an enum or a box is not followed
    by the check, which then gives the function no right to it."""
    decls = {d["id"]["id"]: d["long_id"] for d in program["type_declarations"]}

    def count(ident, depth):
        kind = decls[ident]["generic_id"]
        if depth == 0 or kind not in ("Array", "Struct"):
            return 0
        if kind == "Array":
            return 1
        return sum(count(a["Type"]["id"], depth - 1) for a in decls[ident]["generic_args"] if "Type" in a)
    return [[f["id"]["id"], sum(count(t["id"], 8) for t in f["signature"]["param_types"])] for f in program["funcs"]]


ALLOC_HINTS = ("Core(Core(AllocSegment { ", "Core(Core(AllocConstantSize { ")


# Hints that may create memory at a place the artifact does not name.
MAKER_HINTS = ("Core(Core(AllocFelt252Dict {", "Starknet(SystemCall {", "Starknet(Cheatcode {")


def hint_words(casm, heads):
    """The word offsets of the hints of a CASM artifact (its bytes) with these heads, one per hint."""
    return sorted(ins["pc"] for ins in json.loads(casm)["instructions"]
                  for hint in ins["hints"] if hint.startswith(heads))


def alloc_sites(casm):
    """The word offsets of every allocation hint."""
    return hint_words(casm, ALLOC_HINTS)


def maker_sites(casm):
    """The word offsets of every dictionary, system-call and cheatcode hint."""
    return hint_words(casm, MAKER_HINTS)


def check_source_policy():
    """Every registry is keyed by the same cases, routes and known releases."""
    tables = (SOURCE_OBLIGATIONS, SOURCE_CALLS, SOURCE_PROOFS, SOURCE_VERSIONS, SOURCE_METERING, SOURCE_SUBSTITUTES)
    ensure(all(table.keys() == SOURCE_PROOFS.keys() for table in tables),
           "source obligation or direct call policies changed")
    for case in SOURCE_PROOFS:
        for table in (SOURCE_OBLIGATIONS, SOURCE_CALLS):
            for route in ROUTES:
                ensure(isinstance(route_policy(table, case, route), list), f"{case}/{route}: no exact list")
        versions = SOURCE_VERSIONS[case]
        ensure(isinstance(versions, tuple) and versions and len(set(versions)) == len(versions)
               and set(versions) <= MANIFESTS.keys(), f"{case}: unknown or empty source releases")
        ensure(case in TYPED_FLOOR and SOURCE_METERING[case] in ("empty-gas-ledger", "fixed-gas-reads"),
               f"{case}: no typed floor or unknown metering")
        other, diagnostic = SOURCE_SUBSTITUTES[case]
        ensure(other != case and diagnostic in ("OBL-SRC-TRANSLATION:", "OBL-SRC-META:"),
               f"{case}: invalid substitution control")
    ensure(SOURCE_MODELS.keys() == SOURCE_ALIGNMENTS.keys() and SOURCE_MODELS.keys() <= SOURCE_PROOFS.keys()
           and set(SOURCE_MODELS.values()) <= set(MODELS), "derived source models or alignments changed")
    for case in SOURCE_MODELS:
        for route in ROUTES:
            rows = route_policy(SOURCE_ALIGNMENTS, case, route)
            ensure(rows and rows == sorted(set(rows)), f"{case}/{route}: invalid aligned statements")


def inspect_obligations(sites, uses, counts):
    """Check exact statement order, scope vocabulary, multiplicity and backend totals."""
    ensure(isinstance(uses, list), "missing indexed proof obligations")
    last = (-1, -1)
    observed = Counter()
    for item in uses:
        ensure(isinstance(item, list) and len(item) == 2 and type(item[0]) is int
               and isinstance(item[1], str) and item[1] in SCOPE_ORDER, "invalid proof obligation")
        i, label = item
        ensure(0 <= i < len(sites) and sites[i] is not None, "proof obligation outside an invocation")
        key = i, SCOPE_ORDER[label]
        ensure(last < key, f"duplicate or misplaced proof obligation at {i}")
        last = key
        observed[label] += 1
    ensure(isinstance(counts, dict) and all(type(n) is int and n > 0 for n in counts.values())
           and counts == dict(observed), "backend proof counts disagree with indexed obligations")


# In-model discharges emitted by hc-check (V1.Discharge.discharges). Each
# identifier closes exactly one scope and cites the kernel-checked theorem
# that V1.Discharge.discharges_sound applies to the accepted report. They
# never require a trusted contract and are counted without any policy.
DISCHARGES = {
    "proved.deferred_paired": ("deferred", "HairyCairoChecker.V1.Discharge.deferred_discharged"),
    "proved.diagnostic": ("external_debug", "HairyCairoChecker.V1.Discharge.diagnostic_discharged"),
}
# Pins of the reviewed discharges, separate from the obligation and operation
# pins, which stay byte-identical. A new or lost discharge requires review.
REFERENCE_DISCHARGES = {
    "2.19.6": "a3a6c5ada37d42229f290e081aa5ac0c609c6ca83d4ebc4bf935d44ba3af509c",
    "2.22.0": "5b2dd9a30b26729ab081176857c0ef5dbbc2ecd0cff5160173b1208bf862b932",
}
NATIVE_DISCHARGES = {
    "2.19.6": "0765121511ad1cbe6dacc8156692f5082ce6604f3a0cacd316195f3020ac93ff",
    "2.22.0": "9266a635d7c2c6fd9b3f56859c2c96d4cf595c320c30b2dc7d922f45efff7987",
}


def inspect_discharges(uses, discharges, theorems):
    """Each discharge names a reported obligation, its own scope and the cited theorem."""
    ensure(isinstance(discharges, list) and isinstance(theorems, dict), "malformed discharges")
    order = {(item[0], item[1]): n for n, item in enumerate(uses)}
    last = -1
    cited = set()
    for item in discharges:
        ensure(isinstance(item, list) and len(item) == 3 and type(item[0]) is int
               and isinstance(item[1], str) and isinstance(item[2], str), "malformed discharge")
        i, scope, ident = item
        ensure(ident in DISCHARGES, f"unknown discharge {ident!r}")
        ensure(DISCHARGES[ident][0] == scope, f"discharge {ident} cannot close {scope} at {i}")
        position = order.get((i, scope))
        ensure(position is not None, f"discharge of an unreported obligation {scope} at {i}")
        ensure(last < position, f"duplicate or misplaced discharge at {i}")
        last = position
        cited.add(ident)
    ensure(theorems == {ident: DISCHARGES[ident][1] for ident in cited},
           "discharge theorems differ from the reviewed citations")


def discharge_pin(version, rows, route):
    """Bind every discharge to the release, case, route and exact Sierra image."""
    assignments = sorted((r["case"], r["operations"][route]["backend"]["sierra_sha256"],
                          r["operations"][route]["discharges"]) for r in rows)
    encoded = json.dumps([version, route, assignments], separators=(",", ":")).encode()
    return sha256(encoded).hexdigest()


def check_discharge_sites(version, rows):
    for route, pins in (("reference", REFERENCE_DISCHARGES), ("native", NATIVE_DISCHARGES)):
        actual = discharge_pin(version, rows, route)
        ensure(actual == pins[version],
               f"{version}: {route} discharges changed ({actual}), review each discharged statement")


# Contract-conditional rows emitted by hc-check (V1.Provenance.contractRows,
# sound by V1.Provenance.contract_discharged; V1.Host.hostRows, sound by
# V1.Host.host_discharged and V1.Host.program_tail_discharged;
# V1.Host.returnedRows, sound by V1.Host.returned_discharged). They are reported separately
# from DISCHARGES and are counted by the release gate only under an explicit
# --assume policy (tools/trust-policy.json declares them and enables none).
TRUST_POLICY = ROOT / "tools/trust-policy.json"
CONTRACT_THEOREM = "HairyCairoChecker.V1.Provenance.contract_discharged"
# The reviewed theorems a contract row may cite. Each declared id names
# exactly one of them in the trust policy, and the report must agree.
CONTRACT_THEOREMS = {
    CONTRACT_THEOREM,
    "HairyCairoChecker.V1.Host.host_discharged",
    "HairyCairoChecker.V1.Host.program_tail_discharged",
    "HairyCairoChecker.V1.Host.returned_discharged",
}


def declared_contracts(policy=None):
    """The declared contract ids, each with (scopes it may close, theorem, contract).

    The structural reading shared by report inspection (inspect_contracts) and
    the release gate's trust_policy(), which adds the module pins and the
    per-id bindings. The schema, including the enabled == [] rule, is validated
    by tools/trust_policy.py (hc-trust-policy/v2)."""
    policy = trust_policy_v2.load(TRUST_POLICY) if policy is None else trust_policy_v2.validate(policy)
    declared = {}
    for c in policy["contracts"]:
        ensure(c["module"] in policy["modules"] and c["id"] not in declared, "invalid trust policy")
        declared[c["id"]] = (set(c["scopes"]), c["theorem"], c["contract"])
    return declared


# Exact pins of the reviewed contract rows, separate from all other pins.
REFERENCE_CONTRACTS = {
    "2.19.6": "ef618bf357a5c91c9e439078424c70d718c34ec3373448608220b5cfc6c2f308",
    "2.22.0": "3552ca5bdc488165c5410f470ab7ff6f091649aa7db3e7316c4bcc34e80b8985",
}
NATIVE_CONTRACTS = {
    "2.19.6": "3e81ab4ae987a1c10a298a7eca4704328676bc8bff219bf9f018c4f7940ff126",
    "2.22.0": "700fd820765afbea86c9f3f6b999e3b8490db31b7dff4b7467d8275f6829148b",
}


def inspect_contracts(uses, report):
    """Each contract row names a reported obligation, a scope its ids may
    close, declared ids in kernel order and the cited theorem."""
    policy = declared_contracts()
    rows, theorems = report["contract_discharges"], report["contract_theorems"]
    counts, assurance = report["assumed_contracts"], report["assurance"]
    ensure(isinstance(rows, list) and isinstance(theorems, dict) and isinstance(counts, dict),
           "malformed contract discharges")
    order = {(item[0], item[1]): n for n, item in enumerate(uses)}
    last = -1
    seen = Counter()
    for item in rows:
        ensure(isinstance(item, list) and len(item) == 3 and type(item[0]) is int
               and isinstance(item[1], str) and isinstance(item[2], list) and item[2]
               and all(isinstance(x, str) for x in item[2]), "malformed contract discharge")
        i, scope, ids = item
        ensure(len(set(ids)) == len(ids), f"repeated contract id at {i}")
        for ident in ids:
            ensure(ident in policy, f"undeclared contract {ident!r}")
            ensure(scope in policy[ident][0], f"contract {ident} cannot close {scope} at {i}")
            seen[ident] += 1
        position = order.get((i, scope))
        ensure(position is not None, f"contract row for an unreported obligation {scope} at {i}")
        ensure(last < position, f"duplicate or misplaced contract row at {i}")
        last = position
    ensure(theorems == {ident: policy[ident][1] for ident in seen}
           and all(policy[ident][1] in CONTRACT_THEOREMS for ident in seen),
           "contract theorems differ from the reviewed citation")
    ensure(counts == dict(seen), "contract counts differ from the rows")
    ensure(assurance == ("conditional-on-contracts" if rows else "in-model"), "wrong assurance")


def contract_pin(version, rows, route):
    """Bind every contract row to the release, case, route and exact Sierra image."""
    assignments = sorted((r["case"], r["operations"][route]["backend"]["sierra_sha256"],
                          r["operations"][route]["contract_discharges"]) for r in rows)
    encoded = json.dumps([version, route, assignments], separators=(",", ":")).encode()
    return sha256(encoded).hexdigest()


# With --record-contract-pins, the measured pins are written out and a
# mismatch is reported only after the report is saved; the run still fails.
RECORDED_CONTRACTS = {}
DEFERRED_CONTRACT_ERRORS = []


def check_contract_sites(version, rows, record=False):
    for route, pins in (("reference", REFERENCE_CONTRACTS), ("native", NATIVE_CONTRACTS)):
        actual = contract_pin(version, rows, route)
        RECORDED_CONTRACTS[f"{version}/{route}"] = actual
        message = f"{version}: {route} contract rows changed ({actual}), review each conditional statement"
        if record and actual != pins[version]:
            DEFERRED_CONTRACT_ERRORS.append(message)
        else:
            ensure(actual == pins[version], message)


def check_scope_sites(version, rows):
    """Pin every use with the release, case, and exact Sierra specialization."""
    assignments = []
    for row in rows:
        reference = row["operations"]["reference"]
        assignments.append((row["case"], reference["backend"]["sierra_sha256"], reference["obligations"]))
    encoded = json.dumps([version, sorted(assignments)], separators=(",", ":")).encode()
    actual = sha256(encoded).hexdigest()
    ensure(actual == REFERENCE_OBLIGATIONS[version],
           f"{version}: indexed proof obligations changed ({actual}), review each affected statement")


def check_source_rows(version, rows):
    """Source evidence appears exactly on the cases registered for this release."""
    ensure({r["case"] for r in rows if "source_proof" in r or "source_receipts" in r} == source_cases(version),
           f"{version}: missing or unexpected source proof")


def check_source_sites(case, route, report):
    """No future source proof can inherit an implicit policy, also across routes."""
    expected = route_policy(SOURCE_OBLIGATIONS, case, route, f"{case}: incorrect source proof obligations")
    ensure(isinstance(report, dict) and json.dumps(report.get("obligations")) == json.dumps(expected),
           f"{case}: incorrect source proof obligations")


GAS_COMPOSITION_THEOREM = "HairyCairoChecker.Gas.Compose.Composed.discharges"
# OBL-LF-COST: for every returning execution from a function entry, the machine steps (each call's
# `call` and `ret` included), range checks and builtin records of the branches it takes, priced,
# are paid by the entry counter plus the wallet.
GAS_TARIFF_THEOREM = "HairyCairoChecker.Gas.Tariff.Tariffed.total"
# What that theorem covers and what it does not (docs/spec/02-trust-base.md).
GAS_TARIFF_SCOPE = ("returning executions: sum over branches taken of steps (call+ret included), "
                    "range checks and builtin records = the builtin pointers' advances, a dictionary squash's by "
                    "its records and refund; 800 per dictionary set aside for the runner's arena finalization; "
                    "holes balanced; "
                    "prefixes and one whole-run VM step count not covered")
# The priced entry bound: prices come from the runtime BuiltinCosts table.
GAS_PRECONDITION = ("gas+credit(entry)+wallet(entry)+sum(price*token_wallet(entry))<2^64; "
                    "BuiltinCosts parameters hold the runner's table; Felt252Dict parameters are one cell; "
                    "credit(entry)=5020 per record they hold")
# Every entry bound must be satisfiable for all prices below this cap
# (HairyCairoSpec.Sierra.Price.cap, also the bound of runtime.builtin_costs).
GAS_PRICE_CAP = 2**32
GAS_TOKENS = 7
GAS_COMPOSITION_KEYS = {"status", "theorem", "sierra_sha256", "meta_sha256", "costs_sha256", "sites",
                        "entries", "precondition", "price_cap", "lf_cost", "lf_cost_theorem", "lf_cost_scope"}
# A composition whose domain contains a Starknet syscall is proved only under the named host
# contract STARKNET-SYSCALL-GAS-HOST (HairyCairoSpec.Gas.SyscallGasHost, a hypothesis of the
# theorem, not an axiom): at every syscall invocation reached from the entry, the record read at
# the System pointer it passes has response gas at most its request gas. Such a
# receipt carries its own status and names the assumption; it never counts as "discharged".
# The release gate counts it only under --assume starknet_os.syscall_gas (GAS_HOST_POLICY).
GAS_CONDITIONAL_STATUS = "conditional-on-contracts"
GAS_HOST_ASSUMPTION = "STARKNET-SYSCALL-GAS-HOST"
GAS_HOST_PREDICATE = "HairyCairoSpec.Gas.SyscallGasHost"
# The trust-policy id of STARKNET-SYSCALL-GAS-HOST (tools/trust-policy.json).
# Receipts keep the Lean name GAS_HOST_ASSUMPTION; the release gate counts them
# only under --assume naming this id.
GAS_HOST_POLICY = "starknet_os.syscall_gas"
GAS_HOST_CONTRACT = ("at every syscall invocation reached from the entry, the record read at the System pointer "
                     "it passes has response gas <= request gas (the OS's cost is paid from the gas handed over)")
GAS_HOST_KEYS = {"host_assumption", "host_predicate", "host_contract", "host_sites"}
# A composition whose domain allocates, accesses or squashes a dictionary is proved only under the named
# contract SEGMENT-ARENA-VALIDATED (HairyCairoSpec.Gas.ArenaHost, likewise a hypothesis): the
# builtin's table is validated and each reached allocation and squash uses a row of it. It has its
# own fields and its own trust-policy id, GAS_ARENA_POLICY. A receipt that needs both contracts
# carries both groups of fields, and counts only when --assume names both ids. The id is not
# runtime.segment_arena (Trust.ArenaFresh), which closes external_arena rows and implies neither.
GAS_ARENA_ASSUMPTION = "SEGMENT-ARENA-VALIDATED"
GAS_ARENA_POLICY = "runtime.segment_arena_gas"
GAS_ARENA_PREDICATE = "HairyCairoSpec.Gas.ArenaHost"
GAS_ARENA_CONTRACT = ("the segment arena's table is validated (each row's start <= its end, the next row starts one "
                      "cell after), and every felt252_dict_new and felt252_dict_squash reached from the entry uses "
                      "a row of it")
GAS_ARENA_KEYS = {"arena_assumption", "arena_predicate", "arena_contract", "arena_sites"}
# Statements where the ledger holds a live gas reserve (its second account, between
# gas_reserve_create and gas_reserve_utilize). Present exactly when the program creates one.
GAS_RESERVE_KEY = "reserve_sites"


def gas_entry(e):
    """[entry, wallet, token wallets]: satisfiable for every price below GAS_PRICE_CAP."""
    if not (isinstance(e, list) and len(e) == 3 and type(e[0]) is int and type(e[1]) is int
            and isinstance(e[2], list) and len(e[2]) == GAS_TOKENS
            and all(type(x) is int and x >= 0 for x in e[2])):
        return None
    if not (0 <= e[1] and e[1] + GAS_PRICE_CAP * sum(e[2]) < 2**64):
        return None
    return e[0]


def syscall_statements(program):
    """Indices of the program's Starknet syscall invocations, read independently."""
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    return [i for i, st in enumerate(program["statements"])
            if set(st) == {"Invocation"} and names[st["Invocation"]["libfunc_id"]["id"]].endswith("_syscall")]


ARENA_LIBFUNCS = frozenset({"felt252_dict_new", "felt252_dict_entry_get", "felt252_dict_entry_finalize",
                            "felt252_dict_squash"})


def arena_statements(program):
    """Indices of the program's dictionary statements, read independently.

    An access counts too: the credit of a dictionary parameter is read off the same table."""
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    return [i for i, st in enumerate(program["statements"]) if set(st) == {"Invocation"}
            and names[st["Invocation"]["libfunc_id"]["id"]] in ARENA_LIBFUNCS]


def arena_sites(program, sites):
    """The receipt's arena sites are exactly those statements, at least one."""
    return (isinstance(sites, list) and sites and all(type(i) is int for i in sites)
            and "statements" in program and sites == arena_statements(program))


def host_sites(program, sites):
    """The receipt's host sites are exactly the program's syscall invocations, at least one."""
    return (isinstance(sites, list) and sites and all(type(i) is int for i in sites)
            and "statements" in program and sites == syscall_statements(program))


def reserve_creations(program):
    """Indices of the program's gas_reserve_create invocations, read independently."""
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    return [i for i, st in enumerate(program["statements"])
            if set(st) == {"Invocation"} and names[st["Invocation"]["libfunc_id"]["id"]] == "gas_reserve_create"]


def reserve_sites(program, sites):
    """Reserve sites: increasing statement indices, each the target of a gas_reserve_create
    success branch or a later statement; at least the success target of every creation."""
    if not (isinstance(sites, list) and sites and all(type(i) is int for i in sites)
            and sites == sorted(set(sites)) and "statements" in program
            and all(0 <= i < len(program["statements"]) for i in sites)):
        return False
    stmts = program["statements"]
    for i in reserve_creations(program):
        target = stmts[i]["Invocation"]["branches"][0]["target"]
        nxt = i + 1 if target == "Fallthrough" else target["Statement"]
        if nxt not in sites:
            return False
    return True


def inspect_gas_composition(program, report):
    """Validate the whole-program gas receipt against this exact report.

    A discharged receipt must cite the composition theorem, carry the backend's
    Sierra, metadata and tariff digests, list exactly the report's gas_metadata
    obligations in order and one entry per function ([entry, Const wallet, seven
    builtin token wallets], satisfiable for every runtime price below the cap),
    state the priced precondition, and carry the checked machine cost (lf_cost
    "ok" under Gas.Tariff.Tariffed.total). The checker
    leaves a receipt open, with an OBL-LF-COST reason, where a branch's machine
    cost exceeds the tariff. Anything else is a malformed receipt, never an open
    one.

    A receipt with status GAS_CONDITIONAL_STATUS is the same proof under the named
    contracts STARKNET-SYSCALL-GAS-HOST, SEGMENT-ARENA-VALIDATED or both: it must
    also carry exactly the fields of each contract it needs, and their sites must
    be this program's syscalls, and its dictionary statements. It is
    validated here but never reported as discharging. Returns whether the receipt
    discharges without any such assumption.
    """
    gc = report["gas_composition"]
    ensure(isinstance(gc, dict) and gc.get("status") in ("discharged", GAS_CONDITIONAL_STATUS, "open"),
           "invalid gas composition")
    if gc["status"] == "open":
        ensure(set(gc) == {"status", "reason"} and isinstance(gc["reason"], str)
               and gc["reason"].startswith("OBL-GAS-COMPOSE:"), "invalid open gas composition")
        return False
    proof = report["backend"]
    entries = gc.get("entries")
    conditional = gc["status"] == GAS_CONDITIONAL_STATUS
    if conditional:
        host, arena = GAS_HOST_KEYS & set(gc), GAS_ARENA_KEYS & set(gc)
        ensure(host or arena, "conditional gas composition receipt without a named contract")
        ensure(not host or GAS_HOST_KEYS == host and gc["host_assumption"] == GAS_HOST_ASSUMPTION
               and gc["host_predicate"] == GAS_HOST_PREDICATE and gc["host_contract"] == GAS_HOST_CONTRACT
               and host_sites(program, gc["host_sites"]), "invalid host-conditional gas composition receipt")
        ensure(not arena or GAS_ARENA_KEYS == arena and gc["arena_assumption"] == GAS_ARENA_ASSUMPTION
               and gc["arena_predicate"] == GAS_ARENA_PREDICATE and gc["arena_contract"] == GAS_ARENA_CONTRACT
               and arena_sites(program, gc["arena_sites"]), "invalid arena-conditional gas composition receipt")
        gc = {k: v for k, v in gc.items() if k not in GAS_HOST_KEYS | GAS_ARENA_KEYS}
    else:
        host = arena = False
    creates = "statements" in program and bool(reserve_creations(program))
    ensure((GAS_RESERVE_KEY in gc) == creates
           and (not creates or reserve_sites(program, gc[GAS_RESERVE_KEY])),
           "invalid gas reserve sites in gas composition receipt")
    gc = {k: v for k, v in gc.items() if k != GAS_RESERVE_KEY}
    ensure(set(gc) == GAS_COMPOSITION_KEYS and gc["theorem"] == GAS_COMPOSITION_THEOREM
           and all(gc[key] == proof[key] for key in ("sierra_sha256", "meta_sha256", "costs_sha256"))
           and gc["sites"] == [o for o in report["obligations"] if o[1] == "gas_metadata"]
           and gc["precondition"] == GAS_PRECONDITION
           and type(gc["price_cap"]) is int and gc["price_cap"] == GAS_PRICE_CAP and gc["lf_cost"] == "ok"
           and gc["lf_cost_theorem"] == GAS_TARIFF_THEOREM and gc["lf_cost_scope"] == GAS_TARIFF_SCOPE
           and isinstance(entries, list)
           and [gas_entry(e) for e in entries] == [f["entry_point"] for f in program["funcs"]],
           "invalid gas composition receipt")
    # No receipt can hide a contract its theorem would need.
    ensure(host or "statements" not in program or not syscall_statements(program),
           "gas composition receipt without the host contract for a program with syscalls")
    ensure(arena or "statements" not in program or not arena_statements(program),
           "gas composition receipt without the arena contract for a program with dictionaries")
    return not conditional


def inspect_operations(version, raw, report, rules, backend=None):
    """Read statements independently and retain every unresolved concrete use."""
    program = json.loads(raw)
    stmts = program["statements"]
    decls = program["libfunc_declarations"]
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in decls}
    ensure(len(names) == len(decls), "duplicate libfunc ID")
    ensure(isinstance(report, dict) and set(report) == {
        "format", "upstream", "production", "scope", "statements", "backend", "rows", "every_invocation", "obligations",
        "gas_composition", "range_segment", "ownership",
        "discharges", "discharge_theorems", "contract_discharges", "contract_theorems",
        "assumed_contracts", "assurance", "returned_calls", "counted_calls",
    } and report["format"] == "hc-check/operation-coverage/v5" and report["production"] is False
           and report["scope"] == "standalone-specializations" and report["upstream"] == "cairo-lang-" + version,
           "invalid operation coverage scope")
    proof = report["backend"]
    ensure(isinstance(proof, dict) and proof["kernel"] is True and proof["scope"] == "complete"
           and proof["format"] == "hc-check/sierra-casm/v1" and proof["mode"] == "metered"
           and proof["sierra_sha256"] == sha256(raw).hexdigest()
           and all(re.fullmatch("[0-9a-f]{64}", proof[key + "_sha256"])
                   for key in ("sierra", "casm", "certificate", "meta", "costs")), "operation backend binding")
    if backend is not None:
        ensure(json.dumps(proof, sort_keys=True) == json.dumps(backend, sort_keys=True),
               "operation proof detached from backend receipt")
    sites = report["rows"]
    ensure(isinstance(sites, list) and type(report["statements"]) is int
           and report["statements"] == len(sites) == len(stmts), "operation report length")
    counts, missing = Counter(), Counter()
    for i, (st, item) in enumerate(zip(stmts, sites)):
        if set(st) == {"Return"}:
            ensure(item is None, f"return claimed an operation at {i}")
            continue
        ensure(set(st) == {"Invocation"}, f"malformed statement at {i}")
        ident = st["Invocation"]["libfunc_id"]["id"]
        name = names[ident]
        ensure(isinstance(item, list) and len(item) == 3 and type(item[0]) is int
               and item[:2] == [ident, name], f"wrong operation at {i}")
        if item[2] is None:
            missing[name] += 1
        else:
            ensure(isinstance(item[2], str) and item[2] in rules.get(name, frozenset()),
                   f"unsupported mathematical rule at {i} for {name}")
            counts[item[2]] += 1
    ensure(report["every_invocation"] is (not missing), "operation completeness differs from rows")
    inspect_obligations(sites, report["obligations"], proof["proof_scopes"])
    inspect_gas_composition(program, report)
    inspect_range_segment(report["obligations"], report["range_segment"])
    inspect_ownership(sites, report["ownership"])
    inspect_discharges(report["obligations"], report["discharges"], report["discharge_theorems"])
    inspect_contracts(report["obligations"], report)
    ensure(report["ownership"]["arena"]["entries"] == arena_entries(program),
           "ownership receipt arena entries differ from the signatures")
    ensure([[ident, len(arrays)] for ident, arrays, _ in report["ownership"]["calls"]["entries"]]
           == entry_arrays(program), "ownership receipt calls entries differ from the signatures")
    # Two claims about calls, apart from every rule. Both are checked here. The release gate
    # counts only the calls of the second field, which are proved to return.
    returned_calls.inspect(report, direct_calls("operation report", program))
    return counts, missing


RANGE_SEGMENT = {"theorem": "HairyCairoChecker.V1.check_rc",
                 "receipt_theorem": "HairyCairoChecker.V1.check_range_open",
                 "assumption": "HairyCairoChecker.V1.RcAir"}
# The opt-in trust policy (tools/trust-policy.json, hc-trust-policy/v2). It
# declares the trusted external contracts and enables none: a contract's rows
# count only when the release gate is run with --assume naming it (HC_ASSUME).
# TRUST_POLICY and declared_contracts() are defined above with the contract rows.
# The range-check AIR contract V1.RcAir with its two companion premises (run
# shorter than 2^64 steps, code loaded 2^32 below 2^64). Its id must name the
# same theorem and assumption as the kernel's range_segment verdict.
RANGE_POLICY = "air.range_check"
# The runner's return word after the bytecode (V1.RcTail). V1.check_rc takes it
# as a separate premise, only for artifacts with a runtime_return row, so their
# range_check rows also need this second contract.
RANGE_TAIL_POLICY = "starknet_os.program_tail"
RANGE_RETURN = {"assumption": "HairyCairoChecker.V1.RcTail", "policy": RANGE_TAIL_POLICY}
# The same id closes runtime_return rows from Trust.ProgramTail. `agreement` proves that
# the two statements of the word are equivalent for an artifact that calls it.
RANGE_COMPANION = {"scopes": ["range_check"], "requires": [RANGE_POLICY], "contract": RANGE_RETURN["assumption"],
                   "theorem": RANGE_SEGMENT["theorem"],
                   "agreement": "HairyCairoChecker.V1.Host.rcTail_iff_programTail"}


def trust_policy():
    """The declared contract ids, each with the scopes it may close, its theorem and contract.

    Nothing may be enabled in the file: a contract counts only when the release
    gate is run with --assume naming it. Every module that fixes the meaning of a root
    is pinned by hash; check_trust_policy.lean derives that list from the roots."""
    policy = json.loads(TRUST_POLICY.read_text(encoding="utf-8"))
    declared = declared_contracts(policy)
    # Each premise keeps its own text: what it is about, the ids it needs and every clause.
    for key, texts in (("status", POLICY_STATUS), ("requires", POLICY_REQUIRES), ("assumes", POLICY_ASSUMES)):
        ensure({c["id"]: c[key] for c in policy["contracts"] if key in c} == texts,
               f"trust policy {key} must be exactly the reviewed text of {sorted(texts)}")
    for module, pin in policy["modules"].items():
        ensure(digest(ROOT / module) == pin, f"trusted contract module {module} changed")
    ensure(declared.get(RANGE_POLICY) == ({"range_check"}, RANGE_SEGMENT["theorem"], RANGE_SEGMENT["assumption"]),
           f"trust policy {RANGE_POLICY} must close range_check by {RANGE_SEGMENT['theorem']} "
           f"under {RANGE_SEGMENT['assumption']}")
    ensure(declared.get(GAS_HOST_POLICY) == ({"gas_metadata"}, GAS_COMPOSITION_THEOREM, GAS_HOST_PREDICATE),
           f"trust policy {GAS_HOST_POLICY} must close gas_metadata by {GAS_COMPOSITION_THEOREM} "
           f"under {GAS_HOST_PREDICATE}")
    ensure(declared.get(GAS_ARENA_POLICY) == ({"gas_metadata"}, GAS_COMPOSITION_THEOREM, GAS_ARENA_PREDICATE),
           f"trust policy {GAS_ARENA_POLICY} must close gas_metadata by {GAS_COMPOSITION_THEOREM} "
           f"under {GAS_ARENA_PREDICATE}")
    ensure(declared.get(ALLOCATOR) == ({"allocation"}, OWNERSHIP_CONTRACT["theorem"], OWNERSHIP_CONTRACT["premise"]),
           f"trust policy {ALLOCATOR} must close allocation by {OWNERSHIP_CONTRACT['theorem']} "
           f"under {OWNERSHIP_CONTRACT['premise']}")
    ensure(declared.get(PROVENANCE) == ({"array ownership"}, OWNERSHIP_APPEND["theorem"], OWNERSHIP_APPEND["premise"])
           and POLICY_REQUIRES[PROVENANCE] == OWNERSHIP_APPEND["requires"],
           f"trust policy {PROVENANCE} must close array ownership by {OWNERSHIP_APPEND['theorem']} "
           f"under {OWNERSHIP_APPEND['premise']}, only together with {ALLOCATOR}")
    ensure(declared.get(ENTRY) == ({"array ownership"}, OWNERSHIP_CALLS["theorem"], OWNERSHIP_CALLS["premise"])
           and POLICY_REQUIRES[ENTRY] == OWNERSHIP_CALLS["requires"],
           f"trust policy {ENTRY} must close array ownership by {OWNERSHIP_CALLS['theorem']} "
           f"under {OWNERSHIP_CALLS['premise']}, only together with {ALLOCATOR} and {PROVENANCE}")
    ensure(declared.get(ARENA) == (set(ARENA_SITES.values()), OWNERSHIP_ARENA["theorem"], OWNERSHIP_ARENA["premise"]),
           f"trust policy {ARENA} must close the dictionary scopes by {OWNERSHIP_ARENA['theorem']} "
           f"under {OWNERSHIP_ARENA['premise']}")
    ensure(trust_policy_v2.caller_requirements(policy) == CALLER_REQUIREMENTS,
           f"exactly {sorted(CALLER_REQUIREMENTS)} must be caller requirements")
    # The one id with a second use. Its own row closes runtime_return only, so that a contract
    # row can never name it for range_check. V1.check_rc states the same word as RcTail.
    companions = {c["id"]: c["companions"] for c in policy["contracts"] if "companions" in c}
    ensure(companions == {RANGE_TAIL_POLICY: [RANGE_COMPANION]} and declared.get(RANGE_TAIL_POLICY) == (
               {"runtime_return"}, "HairyCairoChecker.V1.Host.program_tail_discharged",
               "HairyCairoSpec.Trust.ProgramTail"),
           f"trust policy {RANGE_TAIL_POLICY} must close runtime_return, and range_check only with {RANGE_POLICY} "
           f"by {RANGE_SEGMENT['theorem']} under {RANGE_RETURN['assumption']}")
    return declared


def range_policies(segment):
    """The contracts a passing range segment verdict rests on. All must be assumed."""
    needed = {RANGE_POLICY}
    if segment["runtime_return"]["required"]:
        needed.add(RANGE_TAIL_POLICY)
    return needed


def inspect_range_segment(uses, segment):
    """Bind the kernel's range-check segment verdict to the exact indexed obligations.

    The open list must be the indexed list, minus exactly its range_check rows
    when the kernel reports the segment check passed (check_range_open). The
    verdict names the trusted AIR builtin contract it rests on, and separately
    whether it also rests on the runner's return word: exactly when the artifact
    has a runtime_return row (Report.rcTail, V1.rcTail_iff). The release
    gate reads only this open list (check_release_coverage.open_premises), and
    check_range_segments pins which programs it discharges.
    """
    ensure(isinstance(segment, dict) and set(segment) == {
               "discharged", "open_obligations", "runtime_return", *RANGE_SEGMENT}
           and type(segment["discharged"]) is bool
           and all(segment[key] == name for key, name in RANGE_SEGMENT.items()), "invalid range segment verdict")
    tail = segment["runtime_return"]
    ensure(isinstance(tail, dict) and set(tail) == {"required", *RANGE_RETURN}
           and all(tail[key] == name for key, name in RANGE_RETURN.items())
           and tail["required"] is any(u[1] == "runtime_return" for u in uses),
           "range segment hides or invents its dependency on the runner's return word")
    expected = [u for u in uses if not (segment["discharged"] and u[1] == "range_check")]
    ensure(segment["open_obligations"] == expected, "range segment open obligations disagree with indexed obligations")


def range_discharges(version, rows):
    """Per route, the cases whose kernel verdict removes at least one range_check row, and
    those among them whose verdict also needs the runner's return word."""
    found, tails = {}, {}
    for row in rows:
        for route, report in row["operations"].items():
            ensure(isinstance(report, dict) and isinstance(report.get("range_segment"), dict),
                   f"{version}/{row['case']}/{route}: missing range segment verdict")
            inspect_range_segment(report["obligations"], report["range_segment"])
            if report["range_segment"]["discharged"] and any(u[1] == "range_check" for u in report["obligations"]):
                found.setdefault(route, []).append(row["case"])
                if report["range_segment"]["runtime_return"]["required"]:
                    tails.setdefault(route, []).append(row["case"])
    return tuple({route: sorted(cases) for route, cases in sorted(table.items())} for table in (found, tails))


def check_range_segments(version, rows):
    """Pin, per release and route, exactly which programs the range segment discharges.

    The verdict itself comes only from the kernel (Report.rcSegment, V1.check_rc).
    This pin is stricter: a lost discharge or a new one both fail until the
    affected program is reviewed and the pin is updated deliberately.
    """
    actual = range_discharges(version, rows)
    routes = {route for row in rows for route in row["operations"]}
    expected = tuple({route: cases for route, cases in table[version].items() if route in routes and cases}
                     for table in (RANGE_DISCHARGED, RANGE_RUNTIME_RETURN))
    ensure(actual == expected,
           f"{version}: range segment discharges changed ({json.dumps(actual)}), review each affected program")


def return_control(checker, files, sites):
    """Submit a well-formed extra branch on a terminal row of each accepted route."""
    i = next((j for j, site in enumerate(sites) if site is None), None)
    if i is None:
        return  # A program with no returns cannot exercise this control.
    certificate = files["certificate"]
    forged = json.loads(certificate.read_bytes())
    statement = forged["statements"][i]
    ensure(statement["impl"] == "return" and statement["branches"] == [], "noncanonical accepted return")
    statement["branches"] = [{"ap_change": 1, "refs_out": []}]
    path = certificate.with_name("extra-return-branch.json")
    path.write_text(json.dumps(forged))
    proc = run(checker, "sierra-casm-math-report", files["sierra"], files["casm"], path,
               "--meta", files["meta"], "--costs", files["costs"], "--json")
    ensure(rejection(proc) == f"OBL-GLUE-BRANCH: statement {i}: return has no branches",
           f"wrong refusal for stale branch at return {i}")


def operations(checker, version, files, backend):
    proc = run(checker, "sierra-casm-math-report", files["sierra"], files["casm"], files["certificate"],
               "--meta", files["meta"], "--costs", files["costs"], "--json")
    ensure(proc.returncode == 0, f"operation report failed {proc.stderr[:300]}")
    report = json.loads(proc.stdout)
    receipt_ok(report["backend"], files)
    inspect_operations(version, files["sierra"].read_bytes(), report, operation_rules(), backend)
    return_control(checker, files, report["rows"])
    return report


def operation_counts(rows, route):
    sites = [item for row in rows if route in row.get("operations", {})
             for item in row["operations"][route]["rows"] if item is not None]
    covered = Counter(item[2] for item in sites if item[2] is not None)
    evidence = Counter()
    for rule, uses in covered.items():
        evidence[math.strength(rule)] += uses
    return dict(invocations=len(sites), covered=sum(covered.values()), by_rule=dict(sorted(covered.items())),
                by_evidence=dict(sorted(evidence.items())))


# The direct calls proved to return (returned_calls.counted), as reference and native counts per program.
# Paired programs are listed too, although the gate accounts for their calls by the source proof.
# The legacy 2.19.6 profile has no entry: it was not measured with this receipt field.
COUNTED_CALLS = {"2.22.0": {
    "amm_swap": (26, 26), "ap_revocation": (1, 1), "boolean_ops": (2, 2), "bounded_guarantees": (5, 5),
    "bounded_nonzero": (1, 1), "closures": (13, 12), "conversions": (1, 1), "div_rem": (3, 3),
    "felt_arith": (1, 1), "felt_div": (7, 7), "i128_math": (17, 14), "i128_ops": (7, 7), "i8_math": (14, 18),
    "int_consts": (3, 3), "integer_sqrt": (3, 3), "loop_break": (26, 26), "loop_sum": (14, 14),
    "match_enum": (7, 7), "mutual_recursion": (16, 16), "panic_path": (5, 8), "recursion_fib": (8, 8),
    "sint_ops": (14, 14), "small_checks": (6, 6), "sn_addresses": (6, 6), "storage_roundtrip": (3, 3),
    "struct_option": (7, 7), "tuple_struct": (15, 9), "u128_math": (5, 5), "u16_math": (9, 9),
    "u256_divmod": (9, 9), "u256_inv_mod": (11, 8), "u256_math": (6, 6), "u256_muldiv": (8, 7),
    "u32_math": (7, 7), "u512_divmod": (2, 3), "u64_math": (5, 5), "wide_mul": (3, 3)}}


def check_counted_calls(version, rows):
    """A program must neither lose nor gain counted calls without a review of its typing."""
    if version != RELEASE:
        return
    actual = {row["case"]: tuple(len(returned_calls.counted(row["operations"][route])) for route in ROUTES)
              for row in rows}
    actual = {name: calls for name, calls in sorted(actual.items()) if any(calls)}
    ensure(actual == COUNTED_CALLS[version], f"{version}: counted direct calls changed ({actual})")


def compute_native_pin(version, rows):
    """Bind each native statement to the exact specialization in that artifact."""
    assignments = sorted((r["case"], sha256(r["native_sierra"].encode()).hexdigest(),
                          r["operations"]["native"]["rows"]) for r in rows)
    encoded = json.dumps([version, assignments], separators=(",", ":")).encode()
    return sha256(encoded).hexdigest()


def check_operation_scope(version, rows, *, paired=False):
    assignments = sorted((r["case"], r["operations"]["reference"]["rows"]) for r in rows)
    actual = sha256(json.dumps(assignments, separators=(",", ":")).encode()).hexdigest()
    ensure(actual == REFERENCE_OPERATIONS[version],
           f"{version}: concrete operation coverage changed ({actual}), review individual invocations")
    native = []
    for row in rows:
        has_native = paired
        ensure(set(row["operations"]) == ({"reference", "native"} if has_native else {"reference"})
               and (isinstance(row.get("native_sierra"), str) if has_native else "native_sierra" not in row),
               f"{version}/{row['case']}: unexpected native operation scope")
        if has_native:
            native.append(row)
    if paired:
        ensure(len(native) == len(rows) == len({r["case"] for r in native}),
               f"{version}: missing native operation scope")
        actual = compute_native_pin(version, native)
        ensure(actual == NATIVE_OPERATIONS[version],
               f"{version}: concrete native operation coverage changed ({actual}), review individual invocations")


def rejection(proc):
    marker = ": rejected: "
    ensure(proc.returncode == 1 and marker in proc.stderr,
           f"expected diagnostic from hc-check, got {proc.stdout[:200]} {proc.stderr[:200]}")
    return proc.stderr.split(marker, 1)[1].strip()


def gas_controls(checker, files):
    """A syntactically valid counter query cannot authorize a missing or changed refund."""
    args = [checker, "sierra-casm-typed", files["sierra"], files["casm"], files["certificate"]]
    meta, costs = files["meta"], files["costs"]
    forged = meta.with_name("changed-meta.json")
    table = json.loads(meta.read_bytes())
    ensure(table["gas"] == [{"statement": 1, "amount": 300}], "unexpected gas_balance ledger")
    table["gas"][0]["amount"] += 1
    forged.write_text(json.dumps(table))
    for flags, reason in [
            ([], "OBL-LF-COST: statement 1:"),
            (["--meta", meta], "OBL-META-SOLVE: metered receipt requires both"),
            (["--costs", costs], "OBL-META-SOLVE: metered receipt requires both"),
            (["--no-gas"], "statement 1: certificate branch disagrees"),
            (["--meta", forged, "--costs", costs], "OBL-META-SOLVE: the gas metadata differs")]:
        actual = rejection(run(*args, *flags, "--json"))
        ensure(actual.startswith(reason), f"gas_balance wrong refusal: {actual}")


def semantic_attempt(checker, version, case, files, native=False):
    """Use the installed checker. Only a refusal of both policies counts as an open case."""
    core = [checker, "sierra-casm-semantic", files["sierra"], files["casm"], files["certificate"]]
    lir = ["--lir", files["lir"], files["lir_certificate"]] if native else []
    flags = ["--meta", files["meta"], "--costs", files["costs"], "--json"]
    proof = run(*core, *lir, *flags)
    if proof.returncode != 0:
        why = rejection(proof)
        ensure(not proof.stdout and why.startswith("OBL-SEMANTIC: OBL-AUTO-TYPE: ")
               and " / OBL-AUTO-OUTCOME: " in why,
               f"{version}/{case}: unexpected semantic failure {why}")
        return {"refusal": why}

    result = json.loads(proof.stdout)
    receipt_ok(result["backend"], {k: files[k] for k in ("sierra", "casm", "certificate", "meta", "costs")})
    if native:
        # The LIR proof is mandatory even when the same Sierra program
        # already has an independently replayed backend certificate.
        bare = run(*core, *flags)
        ensure(not bare.stdout and rejection(bare).startswith("OBL-SEMANTIC-PROFILE:"),
               f"{version}/{case}: detached LIR accepted")
        if case in ("u512_divmod", "ap_revocation"):
            wrong = run(*core, "--lir", files["lir"], files["certificate"], *flags)
            ensure(wrong.returncode == 1 and not wrong.stdout and "rejected: " in wrong.stderr,
                   f"{version}/{case}: wrong LIR certificate accepted")
    return result


def native_program(version, case, source, work, checker, oracle, native):
    """Compile the verifier-selected bytes. Use the reference only to price the emitted Sierra."""
    hs, rust = native
    work.mkdir()
    env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
    env.update(HC_HS=str(hs.resolve()), HC_CHECK=str(checker.resolve()), HC_ORACLE=str(work / "absent"))

    def build(*args):
        proc = subprocess.run(args, env=env, text=True, capture_output=True, timeout=120)
        ensure(proc.returncode == 0, f"{version}/{case}: native compilation failed: {proc.stderr[:500]}")
        return proc.stdout

    files = {"sierra": work / "program.sierra.json", "casm": work / "program.casm.json",
             "certificate": work / "cert.json", "meta": work / "meta.json", "costs": work / "costs.json"}
    lir, witness = work / "lir.json", work / "lir-cert.json"
    lower, upper = work / "lir-receipt.json", work / "receipt.json"
    raw = [rust, "compile-cairo", source, "--frontend", "native", "--target-cairo", version]
    price_input = work / "price-input.json"
    build(*raw, "-o", price_input)
    build(oracle, "gas-costs", price_input, "-o", files["costs"])
    typed = semantic.policy(case, "native", TYPED_FLOOR, OUTCOME_FLOOR) == "unique-raw"
    safety = ["--require-typed"] if typed else []
    if registered(version, case):
        safety.append("--reject-external")
    build(*raw, "-o", files["sierra"], "--casm", files["casm"], "--cert-v1", files["certificate"],
          "--gas-meta", files["meta"], "--costs", files["costs"], "--receipt", upper,
          "--require-complete", *safety,
          "--require-lir", "--lir", lir, "--lir-cert", witness, "--lir-receipt", lower)
    ensure(price_input.read_bytes() == files["sierra"].read_bytes(), "detached native pricing input")
    replay = json.loads(build(checker, "lir-sierra", lir, files["sierra"], witness, "--json"))
    mode = "sierra-casm-typed" if typed else "sierra-casm-complete"
    proof = json.loads(build(checker, mode, files["sierra"], files["casm"], files["certificate"],
                             "--meta", files["meta"], "--costs", files["costs"], "--json"))
    backend = proof["backend"] if typed else proof
    receipt_ok(backend, files)
    ensure(semantic.encoded(replay) == semantic.encoded(json.loads(lower.read_bytes()))
           and semantic.encoded(proof) == semantic.encoded(json.loads(upper.read_bytes()))
           and replay["lir_sha256"] == digest(lir) and replay["certificate_sha256"] == digest(witness),
           f"{version}/{case}: native receipt mismatch")
    program = json.loads(files["sierra"].read_bytes())
    semantic.check_lir(version, replay, backend, len(program["funcs"]), len(program["statements"]))
    if typed:
        ensure(proof["upstream"] == "cairo-lang-" + version and proof["functions"] == replay["functions"]
               and proof["format"] == "hc-check/sierra-casm-typed/v1" and proof["production"] is False
               and proof["scope"] == "all-functions-typed"
               and proof["sierra"] == "total-unique-on-admissible-inputs"
               and proof["casm"] == "conditional-on-Automatic.Run",
               f"{version}/{case}: native deterministic proof mismatch")
    sites = operations(checker, version, files, backend)
    files.update(lir=lir, lir_certificate=witness, source=source)
    accepted = semantic_attempt(checker, version, case, files, native=True)
    receipt = None
    if registered(version, case):
        check_source_scopes(case, "native", backend["proof_scopes"])
        receipt = installed_metered(checker, version, case, files, work)
    return {key: digest(path) for key, path in files.items()}, receipt, sites, replay, accepted


def verify_source_report(version, case, report, hashes, vm_digest=None, native_hashes=None):
    name, replays, refused = SOURCE_PROOFS[case]
    ensure(vm_digest is None or case in VM_REFUSALS, f"{case}: unexpected external VM evidence")
    expected = {"format": f"hc-test/source-{name}/v1", "production": False,
                "upstream": "cairo-lang-" + version, "replays": replays, "refused": refused,
                "sha256": hashes}
    vm = dict(vm_sha256=vm_digest, vm_refused=VM_REFUSALS[case]) if vm_digest is not None else {}
    expected.update(vm)
    if native_hashes is not None:
        ensure(native_hashes["source"] == hashes["source"], f"{name} source bytes changed between producers")
        expected["native"] = dict(sha256=native_hashes, replays=replays, refused=refused,
                                  detached_lir_refused=2, **vm)
    if derived(case):
        # Listed by the driver; `refuse_alignments` checks each of them.
        expected["coordinated_alignments"] = route_policy(SOURCE_ALIGNMENTS, case, "reference")
        if native_hashes is not None:
            expected["native"]["coordinated_alignments"] = route_policy(SOURCE_ALIGNMENTS, case, "native")
    if case == "sn_addresses":
        variants = dict(expected, format="hc-test/address-witnesses/v1", replays=9, refused=9)
        if native_hashes is not None:
            variants["native"] = dict(expected["native"], replays=9, refused=9)
        expected["alternate_witnesses"] = variants
    ensure(json.dumps(report, sort_keys=True) == json.dumps(expected, sort_keys=True),
           f"{version}: wrong {name} proof binding or scope")


def check_constant_operations(report):
    """Require both literal and both structural proofs on each route, independent of local IDs."""
    expected = [["felt252_const", "hc-math/literal/v1"], ["bytes31_const", "hc-math/literal/v1"],
                ["struct_construct", "hc-math/struct/v1"], ["store_temp", "hc-math/store/v1"], None]
    ensure(report["every_invocation"] is True and
           [item[1:] if item is not None else None for item in report["rows"]] == expected,
           "legacy_constants lost complete operation coverage")


def check_gas_observations(program, report, route):
    """Check the gas read locations and exact input/output groups of both readings."""
    expected = [
        ("get_available_gas", "hc-math/gas-read/v1", [0], [1, 2]),
        ("get_unspent_gas", "hc-math/gas-read/v1", [1], [3, 4]),
        ("struct_construct", "hc-math/struct/v1", [2, 4], [5]),
        ("store_temp", "hc-math/store/v1", [3], [3]),
        ("store_temp", "hc-math/store/v1", [5], [5]),
    ]
    uses = report["rows"]
    code = program["statements"]
    check_source_scopes("gas_balance", route, report["backend"]["proof_scopes"])
    ensure(report["every_invocation"] is True and len(uses) == len(code) == 6 and uses[-1] is None,
           "incomplete gas observations")
    decls = {d["id"]["id"]: d["long_id"] for d in program["libfunc_declarations"]}

    def slots(group):
        ids = [x["id"] for x in group]
        ensure(all(type(x) is int for x in ids), "invalid gas variable")
        return ids

    for i, (name, rule, args, results) in enumerate(expected):
        invocation = code[i]["Invocation"]
        ident = invocation["libfunc_id"]["id"]
        branches = invocation["branches"]
        ensure(type(ident) is int and json.dumps(uses[i]) == json.dumps([ident, name, rule])
               and decls[ident]["generic_id"] == name
               and (i >= 2 or decls[ident]["generic_args"] == []) and len(branches) == 1
               and branches[0]["target"] == "Fallthrough" and slots(invocation["args"]) == args
               and slots(branches[0]["results"]) == results, f"wrong gas observation at {i}")
    ensure(slots(code[-1]["Return"]) == [3, 5], "wrong gas result order")


def check_word_settlement(program, report):
    """Match the exact split witness and its four ordered consumers in the source proof.

    Run only for the two bound routes of bounded_guarantees. The Lean proof
    supplies the execution theorem. This check keeps the diagnostic ledger
    tied to its typed program, range pointer and linear token positions.
    """
    producer, consumer = math.SETTLED["producer"], math.SETTLED["consumer"]
    sites = report["rows"]
    ensure([i for i, item in enumerate(sites) if item and item[1] in (producer, consumer)] == list(range(10, 15))
           and report["backend"]["proof_scopes"] == {"deferred": 1, "range_check": 4},
           "wrong word settlement scope")
    decls = {d["id"]["id"]: d["long_id"] for d in program["libfunc_declarations"]}

    def link(index, name, rule, args, results, generic):
        invocation = program["statements"][index]["Invocation"]
        ident = invocation["libfunc_id"]["id"]
        branches = invocation["branches"]
        ensure(sites[index] == [ident, name, rule] and
               decls[ident] == {"generic_id": name, "generic_args": generic} and
               len(branches) == 1 and branches[0]["target"] == "Fallthrough",
               f"wrong word settlement declaration at {index}")
        ins = [x["id"] for x in invocation["args"]]
        outs = [x["id"] for x in branches[0]["results"]]
        ensure(all(type(x) is int for x in ins + outs) and ins == args and outs == results,
               f"wrong word settlement flow at {index}")

    link(10, producer, "hc-math/word-witness/v1", [1], [2, 3, 4, 5], [])
    rc = 0
    for i in range(4):
        link(11 + i, consumer, "hc-math/bounded/v1", [rc, 2 + i], [6 + i],
             [{"Value": [0, []]}, {"Value": [1, [2**32 - 1]]}])
        rc = 6 + i


def verify_source_evidence(version, base, row, paired):
    """Cross-check both readers, the pinned files and the exact scope of each route."""
    case = row["case"]
    ensure(registered(version, case), "no registered source proof")
    report = row.get("source_proof")
    ensure(isinstance(report, dict), "missing source proof")
    ensure((row["functions"], row["statements"]) == route_policy(TYPED_FLOOR, case, "reference"),
           "changed source scope")
    common = {"source", "sierra", "casm", "certificate", "meta", "costs"}

    def bindings(data, extra):
        ensure(isinstance(data, dict), "missing producer")
        hashes = data.get("sha256")
        ensure(isinstance(hashes, dict) and set(hashes) == common | extra
               and all(isinstance(h, str) and re.fullmatch("[0-9a-f]{64}", h) for h in hashes.values()),
               "invalid artifact digests")
        return hashes

    reference = bindings(report, {"observation"})
    for key, name in [("source", "program.cairo"), ("sierra", "program.sierra.json"),
                      ("casm", "program.casm.json"), ("observation", "run.json")]:
        ensure(reference[key] == digest(base / case / name), f"detached pinned {key}")
    receipts = {"reference": expected_metered(version, case, reference, False)}
    native = None
    if paired:
        native = bindings(report.get("native"), {"lir", "lir_certificate"})
        receipts["native"] = expected_metered(version, case, native, True)
    for route in receipts:
        checked = row["operations"].get(route, {})
        check_source_sites(case, route, checked)
        sierra = row["native_sierra"] if route == "native" else (base / case / "program.sierra.json").read_bytes()
        parsed = json.loads(sierra)
        check_calls(case, route, parsed, receipts[route])
        if case == "bounded_guarantees":
            check_word_settlement(parsed, checked)
        if case == "legacy_constants":
            check_constant_operations(checked)
        if case == "gas_balance":
            check_gas_observations(parsed, checked, route)
    verify_source_report(version, case, report, reference, native_hashes=native)
    ensure(json.dumps(row.get("source_receipts"), sort_keys=True) == json.dumps(receipts, sort_keys=True),
           "missing or detached installed source receipts")


def source_proof(version, case, base, work, backend, vm_runs=None, native_hashes=None):
    """Replay the proof driver on the same five files as the typed receipt."""
    tools = ROOT / "tools"
    lean = [os.getenv("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false", "-Dlinter.missingDocs=true", "-DwarningAsError=true"]
    with tempfile.TemporaryDirectory(prefix="hc-source-proof-") as folder:
        def invoke(*args):
            proc = subprocess.run([*lean, *args], cwd=ROOT / "checker", text=True, capture_output=True,
                                  env=dict(os.environ, LEAN_PATH=folder),
                                  timeout=600 if derived(case) else 120)
            ensure(proc.returncode == 0, f"{version}/{case}: source proof failed: {proc.stdout[:500]} "
                   f"{proc.stderr[:500]}")
            return proc.stdout

        # Felt-fragment units have no corpus case; their replay driver is
        # tools/check_derived_source.py. Refuse rather than fall through.
        ensure(not derived(case) or SOURCE_MODELS[case] == INT_CORE,
               f"{version}/{case}: no corpus driver for this source model")
        if case == "felt_arith":
            modules = ("VmTrace", "FieldControls", "FieldVm")
            driver = [tools / "check_compiled_field.lean"]
        elif case == "legacy_constants":
            modules = ("VmTrace", "FiniteVm")
            driver = [tools / "check_compiled_constants.lean"]
        elif case in ("ap_revocation", "int_consts"):
            modules = ()
            driver = [tools / "check_scalar_programs.lean", case]
        elif case == "sn_addresses":
            modules = ()
            driver = [tools / "check_compiled_addresses.lean"]
        elif case == "conversions":
            modules = ()
            driver = [tools / "check_compiled_conversions.lean"]
        elif case == "gas_balance":
            modules = ()
            driver = [tools / "check_gas_balance.lean"]
        elif case == "bounded_guarantees":
            modules = ()
            driver = [tools / "check_compiled_guarantees.lean"]
        elif derived(case):
            modules = ()
            driver = [tools / "check_int_derived.lean"]
        else:
            modules = ("VmTrace", "FiniteVm")
            driver = [tools / "check_compiled_finite.lean", case]
        for module in ("ProgramRunner", *modules):
            invoke("-R", tools, "-o", Path(folder) / (module + ".olean"), tools / (module + ".lean"))
        extra = ["--native", work / "native"] if native_hashes is not None else []
        vm_digest = None
        if vm_runs is not None:
            path = Path(folder) / "external.json"
            path.write_text(json.dumps(vm_runs))
            vm_digest = digest(path)
            extra.extend(["--vm", path])
        report = json.loads(invoke("--run", *driver, version, base, work, *extra))
        if case == "sn_addresses":
            ensure("alternate_witnesses" not in report, "unexpected address evidence")
            report["alternate_witnesses"] = json.loads(
                invoke("--run", *driver, "--witnesses", version, base, work, *extra))
    hashes = {name: backend[name + "_sha256"] for name in ("sierra", "casm", "certificate", "meta", "costs")}
    hashes.update(source=digest(base / "program.cairo"), observation=digest(base / "run.json"))
    verify_source_report(version, case, report, hashes, vm_digest, native_hashes)
    runs = "both producers" if native_hashes is not None else "upstream"
    print(f"{version}: proved all {case} entries for {runs}, "
          f"replays {report['replays']}, refusals {report['refused']} per producer.", flush=True)
    return report


def measure(checker, oracle, version, base, scratch, case, *, vm_runs=None, native=None):
    work = scratch / case
    work.mkdir()
    files = {"sierra": base / case / "program.sierra.json", "casm": base / case / "program.casm.json",
             "certificate": work / "cert.json", "meta": work / "meta.json", "costs": work / "costs.json"}
    si = files["sierra"]
    p = json.loads(si.read_bytes())
    row = {"case": case, "functions": len(p["funcs"]), "statements": len(p["statements"])}
    for kind, output, extra in (("gas-meta", "meta", ()), ("gas-costs", "costs", ()),
                                ("cert", "certificate", ("--claims", "registry"))):
        proc = run(oracle, kind, si, *extra, "-o", files[output])
        ensure(proc.returncode == 0, f"{case}: oracle {kind} failed\n{proc.stderr[:600]}")
        data = json.loads(files[output].read_bytes())
        ensure(data["upstream"] == "cairo-lang-" + version, f"{case}: wrong {kind} profile")
    cert = json.loads(files["certificate"].read_bytes())
    unproved = [i for i, s in enumerate(cert["statements"]) if s["impl"] == "uncertified"]
    ensure(cert["scope"] == ("partial" if unproved else "complete"), f"{case}: scope mismatch")
    args = (si, files["casm"], files["certificate"], "--meta", files["meta"], "--costs", files["costs"])
    row["semantics"] = {"reference": semantic_attempt(checker, version, case, files)}
    row["safe_typing"] = {"reference": safe.attempt(checker, files)}
    row["operations"] = {}
    hashes = other = None
    if native:
        nw = work / "native"
        hashes, other, sites, replay, outcome = native_program(
            version, case, base / case / "program.cairo", nw, checker, oracle, native)
        row["operations"]["native"] = sites
        row["semantics"]["native"] = outcome
        row["safe_typing"]["native"] = safe.attempt(checker, {
            "sierra": nw / "program.sierra.json", "casm": nw / "program.casm.json", "certificate": nw / "cert.json",
            "meta": nw / "meta.json", "costs": nw / "costs.json", "lir": nw / "lir.json",
            "lir_certificate": nw / "lir-cert.json"}, native=True)
        row["native_lir"] = replay
        row["native_sierra"] = (nw / "program.sierra.json").read_bytes().decode("utf-8")
        # The release gate recomputes the allocation hints from these exact bytes.
        row["native_casm"] = (nw / "program.casm.json").read_bytes().decode("utf-8")
    typed = run(checker, "sierra-casm-typed", *args, "--json")
    if typed.returncode == 0:
        if case == "gas_balance":
            gas_controls(checker, files)
        result = json.loads(typed.stdout)
        receipt_ok(result["backend"], files)
        row["operations"]["reference"] = operations(checker, version, files, result["backend"])
        ensure(not unproved and result["format"] == "hc-check/sierra-casm-typed/v1"
               and result["scope"] == "all-functions-typed" and result["production"] is False
               and result["upstream"] == "cairo-lang-" + version
               and result["sierra"] == "total-unique-on-admissible-inputs"
               and result["casm"] == "conditional-on-Automatic.Run"
               and result["functions"] == row["functions"] > 0,
               f"{case}: invalid typed receipt")
        if registered(version, case):
            check_source_scopes(case, "reference", result["backend"]["proof_scopes"])
            source = base / case / "program.cairo"
            installed = installed_metered(checker, version, case, dict(files, source=source), work)
            row["source_receipts"] = {"reference": installed}
            if native:
                row["source_receipts"]["native"] = other
            row["source_proof"] = source_proof(version, case, base / case, work, result["backend"],
                                                vm_runs, hashes)
        return dict(row, status="typed")

    reason = rejection(typed)
    if unproved:
        ensure(reason.startswith("OBL-COMPLETE:"), f"{case}: partial certificate bypassed scope gate")
        partial = run(checker, "sierra-casm", *args)
        if partial.returncode == 0:
            ensure("sierra-casm v1 (partial)" in partial.stdout
                   and f", {len(unproved)} uncertified" in partial.stdout, f"{case}: invalid partial report")
            return dict(row, status="partial", reason=reason, uncertified=unproved)
        reason = rejection(partial)
    else:
        complete = run(checker, "sierra-casm-complete", *args, "--json")
        if complete.returncode == 0:
            backend = json.loads(complete.stdout)
            receipt_ok(backend, files)
            row["operations"]["reference"] = operations(checker, version, files, backend)
            ensure(reason.startswith("OBL-AUTO-TYPE:"), f"{case}: unexpected typed rejection {reason}")
            if case in OUTCOME_FLOOR:
                proc = run(checker, "sierra-casm-outcomes", *args, "--json")
                ensure(proc.returncode == 0, f"{case}: installed outcome proof failed: {proc.stderr[:300]}")
                row["outcome_receipt"] = json.loads(proc.stdout)
                receipt_ok(row["outcome_receipt"]["backend"], files)
                for flags, marker in [(args, "OBL-AUTO-OUTCOME:"), ((*args[:-2], "--json"), "OBL-META-SOLVE:")]:
                    bad = run(checker, "sierra-casm-outcomes", *flags)
                    ensure(not bad.stdout and rejection(bad).startswith(marker), f"{case}: expected {marker}")
            return dict(row, status="conditional", reason=reason)
        ensure(rejection(complete) == reason, f"{case}: inconsistent backend refusal")
    # Only an explicit backend refusal is measured as unsupported. Missing files,
    # crashes, stale binaries, timeouts and malformed evidence fail the measurement.
    ensure(reason.startswith("OBL-") and not reason.startswith(("OBL-META-", "OBL-AUTO-")),
           f"{case}: unexpected backend refusal {reason}")
    return dict(row, status="unsupported", reason=reason)


# Each route has its own signatures, so each route has its own refusals.
SIGNATURE_REFUSALS = {"reference": "signature_refusals", "native": "native_signature_refusals"}


def signatures(base, rows, route):
    """Explain one route's signature gaps without weakening or re-running the program with altered types."""
    if route == "reference":
        return signature_probe(rows, route, [(base / row["case"] / "program.sierra.json").resolve() for row in rows],
                               [row["functions"] for row in rows])
    with tempfile.TemporaryDirectory(prefix="hc-signatures-") as directory:
        paths = [Path(directory).resolve() / (row["case"] + ".sierra.json") for row in rows]
        for path, row in zip(paths, rows):
            path.write_bytes(row["native_sierra"].encode("utf-8"))
        return signature_probe(rows, route, paths, [len(json.loads(row["native_sierra"])["funcs"]) for row in rows])


def signature_probe(rows, route, paths, functions):
    proc = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                           "--run", "../tools/check_automatic.lean", "--signatures", *paths],
                          cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
    ensure(proc.returncode == 0, f"signature diagnostics failed: {proc.stdout[:300]} {proc.stderr[:300]}")
    probes = [json.loads(line) for line in proc.stdout.splitlines()]
    ensure(len(probes) == len(rows), "incomplete signature diagnostics")
    gas_cases = []
    key = SIGNATURE_REFUSALS[route]
    for path, row, probe, count in zip(paths, rows, probes, functions, strict=True):
        ensure(probe["path"] == str(path) and probe["functions"] == count,
               f"signature diagnostics disagree on {path}")
        bad = probe["refusals"]
        if row["semantics"][route].get("returns") == "unique-raw" or (route, row["status"]) == ("reference", "typed"):
            ensure(not bad, f"typed receipt and executable domain check disagree for {path}")
        if route == "reference" and row.get("reason", "").endswith("unsupported parameter or return type"):
            ensure(bad, f"typed refusal has no signature diagnostic for {path}")
        if bad and all(item["gas_only"] for item in bad):
            gas_cases.append(row["case"])
        row[key] = bad
    all_bad = [r for row in rows for r in row[key]]
    return {"programs_with_signature_refusals": sum(bool(row[key]) for row in rows),
            "signatures_refused": len(all_bad),
            "including_gas_builtin": sum("GasBuiltin" in r["domains"] for r in all_bad),
            "gas_only_signatures": sum(r["gas_only"] for r in all_bad),
            "programs_with_only_gas_signature_gaps": gas_cases}


def verify_outcomes(version, base, scratch, rows, lines):
    """Keep the exact family proof separate from a deterministic typed receipt."""
    evidence = [json.loads(line) for line in lines]
    ensure([r["case"] for r in evidence] == list(OUTCOME_FLOOR),
           f"{version}: missing, duplicate or unexpected outcome case")
    by_case = {row["case"]: row for row in rows}
    for report in evidence:
        name = report["case"]
        row = by_case[name]
        program, work = base / name, scratch / name
        hashes = {k: digest(v) for k, v in {
            "sierra": program / "program.sierra.json", "casm": program / "program.casm.json",
            "certificate": work / "cert.json", "meta": work / "meta.json", "costs": work / "costs.json",
            "observation": program / "run.json"}.items()}
        functions, statements, arms = OUTCOME_FLOOR[name]
        runs, steps, allocations, pin = (MATCH_V2 if version == "2.22.0" and name == "match_enum"
                                         else OUTCOME_RUNS[name])
        ensure(digest(work / "outcome-runs.json") == pin, f"{name}: unreviewed allocation witnesses")
        machine = dict(profile=version, runs=runs, steps=steps, allocations=allocations, entries=functions,
                       sha256=pin, theorem="HairyCairoChecker.V1.AutomaticOutcome.Realized.total")
        first = {"i8_math": "HairyCairoChecker.V1.SignedMix.Source.evaluation_iff",
                 "struct_option": "HairyCairoChecker.V1.Manhattan.Source.evaluation_iff",
                 "match_enum": "HairyCairoChecker.V1.Area.Source.evaluation_iff"}.get(name)
        payload = dict(entry=statements-6, execution="HairyCairoChecker.Source.CompiledPayload.execute",
                       returns="HairyCairoChecker.Source.CompiledPayload.all_returns",
                       ownership="requires-prior-ownership")
        expected = {"case": name, "upstream": "cairo-lang-" + version, "functions": functions, "machine": machine,
                    "first_entry_theorem": first, "terminal_payload": payload,
                    "statements": statements, "checked_error_arms": arms, "scope": "all-functions-outcomes",
                    "sierra": "total-exact-return-family", "casm": "conditional-on-Automatic.Run",
                    "panic_contents": "not-modeled", "theorem": "HairyCairoChecker.V1.AutomaticOutcome.check_sound",
                    "production": False, "hashes": hashes}
        ensure(row["status"] == "conditional" and (row["functions"], row["statements"]) == (functions, statements)
               and json.dumps(report, sort_keys=True) == json.dumps(expected, sort_keys=True),
               f"{version}/{name}: wrong outcome evidence or deterministic scope")
        receipt = {k: v for k, v in expected.items() if k not in
                   {"case", "checked_error_arms", "hashes", "machine", "first_entry_theorem", "terminal_payload"}}
        receipt.update(format="hc-check/sierra-casm-outcomes/v1", backend=row["operations"]["reference"]["backend"])
        ensure(json.dumps(row.get("outcome_receipt"), sort_keys=True) == json.dumps(receipt, sort_keys=True),
               f"{version}/{name}: installed outcome receipt differs from the proof")
        row["outcome_proof"] = report


def byte_evidence(version, row, report, installed, hashes):
    """Check the scope, backend identity and control artifact for the heap-dependent caller."""
    ensure(row["case"] == "u8_math" and row["status"] == "conditional"
           and (row["functions"], row["statements"]) == (4, 103)
           and "outcome_proof" not in row and "outcome_receipt" not in row,
           f"{version}: unexpected promotion or changed byte scope")
    expected = {"upstream": "cairo-lang-" + version, "functions": 4, "statements": 103,
                "scope": "conditional-bitwise-caller", "records": 3, "total_entries": 3,
                "sierra": "safe-exact-record-relation", "casm": "conditional-on-Automatic.Run",
                "panic_contents": "not-modeled", "production": False,
                "theorem": "HairyCairoChecker.V1.AutomaticByte.check_sound",
                "provision": "HairyCairoChecker.V1.AutomaticByte.provision",
                "memory": "HairyCairoChecker.V1.AutomaticByte.check_cells",
                "requires": "exact-bitwise-records-for-xor-on-success",
                "arithmetic": "HairyCairoChecker.V1.AutomaticByte.check_xor"}
    evidence = dict(expected, case=row["case"], hashes=hashes)
    backend = row["operations"]["reference"]["backend"]
    receipt = dict(expected, format="hc-check/sierra-casm-byte-bitwise/v1", backend=backend)
    ensure(json.dumps(report, sort_keys=True) == json.dumps(evidence, sort_keys=True),
           f"{version}: byte evidence or scope mismatch")
    ensure(json.dumps(installed, sort_keys=True) == json.dumps(receipt, sort_keys=True),
           f"{version}: installed bitwise receipt differs from the proof")


def verify_byte(checker, version, base, scratch, rows):
    """This additional proof does not increase either totality floor."""
    name = "u8_math"
    program, work = base / name, scratch / name
    files = {"sierra": program / "program.sierra.json", "casm": program / "program.casm.json",
             "certificate": work / "cert.json", "meta": work / "meta.json", "costs": work / "costs.json"}
    row, = [r for r in rows if r["case"] == name]
    receipt_ok(row["operations"]["reference"]["backend"], files)
    args = [files["sierra"], files["casm"], files["certificate"],
            "--meta", files["meta"], "--costs", files["costs"]]
    command = "sierra-casm-byte-bitwise"
    accepted = run(checker, command, *args, "--json")
    ensure(accepted.returncode == 0, f"{version}: bitwise check failed {accepted.stderr[:300]}")
    installed = json.loads(accepted.stdout)
    receipt_ok(installed["backend"], files)
    for mode, flags, marker in [("sierra-casm-outcomes", [*args, "--json"], "OBL-AUTO-OUTCOME:"),
                                (command, args, "OBL-AUTO-BYTE:"),
                                (command, [*args[:-2], "--json"], "OBL-META-SOLVE:")]:
        denied = run(checker, mode, *flags)
        ensure(not denied.stdout and rejection(denied).startswith(marker),
               f"{version}: expected {marker} for the byte proof")
    proof = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                            "--run", "../tools/check_automatic_outcome.lean", version, base, scratch, name],
                           cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
    ensure(proof.returncode == 0, f"{version}: byte controls failed: {proof.stdout[-400:]} {proof.stderr[:400]}")
    report = json.loads(proof.stdout)
    hashes = {k: digest(v) for k, v in dict(files, observation=program / "run.json").items()}
    byte_evidence(version, row, report, installed, hashes)
    row["bitwise_proof"] = report
    row["bitwise_receipt"] = installed


def check_funded_policy():
    """Every accepted guarded policy must also have actual machine executions."""
    require_refund = funded_coverage.REFUNDS.keys()
    ensure(charged_runs.FLOOR.keys() == require_refund and
           charged_network.FLOOR.keys() == funded_coverage.WALLETS.keys() - require_refund,
           "missing or overlapping funded execution policy")


def profile(checker, version, base, oracle, jobs, native=None, record=False):
    base = base.resolve()
    cases = pinned(version, base)
    operation_rules()
    with tempfile.TemporaryDirectory(prefix="hc-coverage-") as directory:
        def probe(case):
            return measure(checker, oracle, version, base, Path(directory), case, native=native)
        with ThreadPoolExecutor(max_workers=jobs) as workers:
            rows = list(workers.map(probe, cases))
        payload = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                  "--run", "../tools/check_compiled_payload.lean", version, base / "panic_path",
                                  Path(directory) / "panic_path"],
                                 cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
        ensure(payload.returncode == 0 and "verified payload entry" in payload.stdout,
               f"{version}: payload controls failed: {payload.stdout[:300]} {payload.stderr[:300]}")
        print(payload.stdout.strip(), flush=True)
        for case, script, marker in (
                ("bounded_guarantees", "check_guarantees.lean", "checked bounded words, paired verifiers and RC replay"),
                ("u512_divmod", "check_wide_division.lean", "checked wide division, multiplication and all guarantee links"),
                ("bounded_nonzero", "check_bounded.lean", "21 refusals passed."),
                ("felt_arith", "check_success.lean", "checked success returns, replay and declaration properties")):
            control = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                      "--run", "../tools/" + script, base / case,
                                      Path(directory) / case / "cert.json"],
                                     cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
            ensure(control.returncode == 0 and marker in control.stdout,
                   f"{version}: {case} controls failed: {control.stdout[:300]} {control.stderr[:300]}")
            print(control.stdout.strip(), flush=True)
        if version == "2.22.0":
            # The type-driven outcome layout must bind each panic result to its hashed name.
            layout = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                     "--run", "../tools/check_outcome_layout.lean", version,
                                     base / "u256_inv_mod", Path(directory) / "u256_inv_mod"],
                                    cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
            ensure(layout.returncode == 0 and layout.stdout.strip() ==
                   f"{version} checked Keccak vectors and 6 forged panic result identities",
                   f"{version}: outcome layout controls failed: {layout.stdout[-300:]} {layout.stderr[:300]}")
            print(layout.stdout.strip(), flush=True)

        if native:
            narrowing = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                        "--run", "../tools/check_narrowing.lean", version, base, directory],
                                       cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
            expect = f"{version} checked 18 unsigned and address conversion sites and both terminal programs"
            ensure(narrowing.returncode == 0 and narrowing.stdout.strip() == expect,
                   f"{version}: narrowing checks failed: {narrowing.stdout[-300:]} {narrowing.stderr[:300]}")
            print(narrowing.stdout.strip(), flush=True)
            composite = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                        "--run", "../tools/check_composite.lean", version, base, directory],
                                       cwd=ROOT / "checker", text=True, capture_output=True, timeout=180)
            expect = f"{version} checked 459 reference and 460 native packet sites in six metered programs"
            ensure(composite.returncode == 0 and composite.stdout.strip() == expect,
                   f"{version}: composite checks failed: {composite.stdout[-300:]} {composite.stderr[:300]}")
            print(composite.stdout.strip(), flush=True)
            wide = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                   "--run", "../tools/check_native_wide_division.lean", version,
                                   Path(directory) / "u512_divmod/native"],
                                  cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
            ensure(wide.returncode == 0 and "checked native remainder, both branches and all 133 statements"
                   in wide.stdout, f"{version}: native wide controls failed: {wide.stdout[-300:]} {wide.stderr[:300]}")
            print(wide.stdout.strip(), flush=True)
        direct = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                 "--run", "../tools/check_direct_calls.lean", base, directory,
                                 "--paired" if native else "--reference",
                                 *[case for case in SOURCE_MODELS if registered(version, case)]],
                                # Hang guard only. The 28 calls of sint_ops replay a composed caller of
                                # several hundred steps for every control, in the interpreter.
                                cwd=ROOT / "checker", text=True, capture_output=True, timeout=1200)
        count = sum(len(route_policy(SOURCE_CALLS, case, route)) for case in source_cases(version)
                    for route in (ROUTES if native else ROUTES[:1]))
        ensure(direct.returncode == 0 and sum(x.startswith("call ") for x in direct.stdout.splitlines()) == count,
               f"{version}: call checks failed: {direct.stdout[-350:]} {direct.stderr[:350]}")
        print(f"{version}: verified {count} direct calls in the original caller images.", flush=True)

        ensure(OUTCOME_FLOOR.keys() == OUTCOME_RUNS.keys(), "missing or stale outcome witness policy")
        for name in OUTCOME_FLOOR:
            outcome_image.propose(name, base / name, Path(directory) / name)
        outcome = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                                  "--run", "../tools/check_automatic_outcome.lean",
                                  version, base, directory, *OUTCOME_FLOOR],
                                 cwd=ROOT / "checker", text=True, capture_output=True, timeout=300)
        ensure(outcome.returncode == 0, f"{version}: outcome controls failed: "
               f"{outcome.stdout[-400:]} {outcome.stderr[:400]}")
        verify_outcomes(version, base, Path(directory), rows, outcome.stdout.splitlines())
        # Programs that never return, and forged measures of real recursive programs.
        book = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                               "--run", "../tools/check_automatic_book.lean",
                               *[path for name in RECURSIVE for path in
                                 (base / name / "program.sierra.json", Path(directory) / name / "meta.json")]],
                              cwd=ROOT / "checker", text=True, capture_output=True, timeout=300)
        ensure(book.returncode == 0 and re.fullmatch(
            r"automatic book: 3 measures without gas, 4 diverging programs refused, [1-9][0-9]* forged books refused, "
            r"[1-9][0-9]* forged sizes refused",
            book.stdout.strip()), f"{version}: recursion controls failed: {book.stdout[-300:]} {book.stderr[:300]}")
        print(f"{version}: {book.stdout.strip()}", flush=True)
        verify_byte(checker, version, base, Path(directory), rows)
        funded = funded_coverage.verify(checker, version, base, Path(directory), rows, native is not None, jobs)
        check_funded_policy()
        charged = charged_runs.verify(version, base, Path(directory), rows, native is not None)
        network = charged_network.verify(version, base, Path(directory), rows, native is not None)
        sampled = typed_runs.verify(version, base, Path(directory), rows, native is not None)
        if native:
            placed = native_outcomes.verify(version, base, Path(directory), rows)
        executions = entry_coverage.verify(checker, version, base, Path(directory), rows, native is not None,
                                          source_cases(version), jobs)
    scalar = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                             "--run", "../tools/check_wide_scalars.lean", base],
                            cwd=ROOT / "checker", text=True, capture_output=True, timeout=120)
    ensure(scalar.returncode == 0 and "checked unsigned widening and two-limb floor roots" in scalar.stdout,
           f"{version}: scalar controls failed: {scalar.stdout[:300]} {scalar.stderr[:300]}")
    print(scalar.stdout.strip(), flush=True)
    check_floor(version, cases, rows)
    check_operation_scope(version, rows, paired=native is not None)
    cursors.verify(version, rows, base, paired=native is not None)
    check_scope_sites(version, rows)
    check_range_segments(version, rows)
    if native is not None:
        check_discharge_sites(version, rows)
        check_contract_sites(version, rows, record)
    semantics = semantic.verify(version, rows, TYPED_FLOOR, OUTCOME_FLOOR, native is not None)
    for row in rows:
        for route, result in row["semantics"].items():
            returned_calls.check_typing(row["operations"][route], result)
    if native is not None:
        check_counted_calls(version, rows)
    check_source_policy()
    check_source_rows(version, rows)
    for row in rows:
        if registered(version, row["case"]):
            verify_source_evidence(version, base, row, paired=native is not None)
    buckets = {status: sum(r["status"] == status for r in rows) for status in CLASSES}
    reasons = Counter(re.sub(r"^OBL-AUTO-TYPE: (statement [0-9]+: )?", "", r["reason"])
                      for r in rows if "reason" in r)
    outcomes = [r for r in rows if "outcome_proof" in r]
    ensure({r["case"] for r in outcomes} == set(OUTCOME_FLOOR), f"{version}: outcome policy changed")
    summary = {"programs": len(rows), "semantics": semantics,
               "safe_typing": safe.verify(version, rows, native is not None), **buckets, "functions": sum(r["functions"] for r in rows),
               "statements": sum(r["statements"] for r in rows),
               "typed_executions": sampled, "entry_runs": executions,
               "funded": funded, "charged_executions": charged, "network_executions": network,
               "functions_in_typed_programs": sum(r["functions"] for r in rows if r["status"] == "typed"),
               "conditional_with_outcome_proof": len(outcomes),
               "outcome_executions": {key: sum(r["outcome_proof"]["machine"][key] for r in outcomes)
                                      for key in ("entries", "runs", "steps", "allocations")},
               "functions_with_outcome_proof": sum(r["functions"] for r in outcomes),
               "statements_with_outcome_proof": sum(r["statements"] for r in outcomes),
               "first_refusals": dict(sorted(reasons.items())), "abi": signatures(base, rows, "reference"),
               "source_invocations": {route: whole_program_counts(version, rows, route)
                                      for route in (("reference", "native") if native else ("reference",))},
               "operations": {route: operation_counts(rows, route) for route in
                              (["reference", "native"] if native else ["reference"])}}
    if native:
        summary["native_outcome_executions"] = placed
        summary["native_abi"] = signatures(base, rows, "native")
    print(version, json.dumps(summary, sort_keys=True), flush=True)
    print("  typed programs", [r["case"] for r in rows if r["status"] == "typed"], flush=True)
    return {"manifest_sha256": digest(base / "MANIFEST.sha256"), "summary": summary, "cases": rows}


def release_shape(versions):
    """Label only a report of exactly the release profile as a release report."""
    ensure(versions and len(set(versions)) == len(versions) and set(versions) <= MANIFESTS.keys(),
           "unknown or duplicate coverage profile")
    return {"format": "hc-automatic-coverage/v2", "mode": "metered", "production": False,
            "release": RELEASE if versions == [RELEASE] else None, "profiles": {}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--hs", type=Path, help="also verify native translations, together with --rust")
    parser.add_argument("--rust", type=Path, help="native hc binary for paired source proofs")
    parser.add_argument("--legacy-oracle", type=Path, default=ROOT / "rs/oracle-219/target/release/hc-oracle-219")
    parser.add_argument("--current-oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--current", type=Path, nargs="?", const=CURRENT, default=CURRENT, metavar="CORPUS",
                        help="2.22.0 release corpus (default build/targets/2.22.0/corpus); always measured")
    parser.add_argument("--legacy", action="store_true",
                        help="also measure the legacy 2.19.6 profile; the report is then not a release report")
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "4")))
    parser.add_argument("--report", type=Path, help="write a per-program JSON report")
    parser.add_argument("--record-contract-pins", type=Path, metavar="FILE",
                        help="write the measured REFERENCE/NATIVE_CONTRACTS pins to FILE; "
                             "a mismatch still fails the run after the report is written")
    args = parser.parse_args()
    ensure((args.hs is None) == (args.rust is None), "native proof requires both --hs and --rust")
    native = (args.hs, args.rust) if args.hs else None
    ensure(1 <= args.jobs <= 64, "expected 1 to 64 concurrent checks")
    profiles = [(LEGACY_VERSION, LEGACY, args.legacy_oracle)] if args.legacy else []
    profiles.append((RELEASE, args.current, args.current_oracle))
    report = release_shape([version for version, _, _ in profiles])
    if args.report:
        for base in [PROFILE, *(root for _, root, _ in profiles)]:
            ensure(not args.report.resolve().is_relative_to(base.resolve()), "report path inside pinned data")
    checker_id = digest(args.checker)
    for version, base, oracle in profiles:
        report["profiles"][version] = profile(args.checker, version, base, oracle, args.jobs, native=native,
                                              record=args.record_contract_pins is not None)
    ensure(digest(args.checker) == checker_id, "checker changed during coverage measurement")
    report["checker_sha256"] = checker_id
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    if args.record_contract_pins:
        args.record_contract_pins.parent.mkdir(parents=True, exist_ok=True)
        args.record_contract_pins.write_text(json.dumps(RECORDED_CONTRACTS, indent=2, sort_keys=True) + "\n")
    ensure(not DEFERRED_CONTRACT_ERRORS, "; ".join(DEFERRED_CONTRACT_ERRORS))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.TimeoutExpired) as error:
        raise SystemExit(f"automatic coverage failed: {error}") from None
