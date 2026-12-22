"""Validate the per-route semantic contract and its exact metered bindings.

Reference and native placement can have different signatures, control flow
and even raw determinism. A result is never copied between the two.
"""
from collections import Counter
from hashlib import sha256
import json
import re


# The complete native artifact set, including the placement and lowering
# receipts, is reviewed separately from statement coverage. A rewritten
# artifact can keep all counts while changing the program's meaning.
NATIVE_ARTIFACTS = {
    "2.19.6": "3512cb8345016f720ecb8f164528e208d9d0a53666606b4505c023cced9ea792",
    "2.22.0": "ecb431298f7b472dc16f2f35e3d92bc0f4a3c7ef0f0ce3c59ef5aa9ff5a90c2b",
}
NATIVE_SCOPE = {"2.19.6": (649, 27050), "2.22.0": (649, 26907)}
NATIVE_OBLIGATIONS = {
    "2.19.6": "22bf9ce1db205107ed39936e075995003a658222bb790349ab343d1a2bfc1dca",
    "2.22.0": "d8d4f6beb2d5961169398349809aa75757db62c562ad9de4d0e3736ade7c2681",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encoded(value):
    # In particular, a number 1 must never count as Boolean true.
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def check_lir(version, lir, backend, functions, statements):
    require(isinstance(lir, dict) and type(lir.get("blocks")) is int and 0 < lir["blocks"] <= statements,
            "invalid placement scope")
    for key in ("lir_sha256", "certificate_sha256"):
        require(isinstance(lir.get(key), str) and re.fullmatch("[0-9a-f]{64}", lir[key]),
                "invalid placement digest")
    expected = dict(format="hc-check/lir-sierra/v1", upstream="cairo-lang-" + version,
                    metered=True, lir_sha256=lir["lir_sha256"], sierra_sha256=backend["sierra_sha256"],
                    certificate_sha256=lir["certificate_sha256"], functions=functions,
                    blocks=lir["blocks"], statements=statements, fragment="linear-blocks-v1",
                    theorem="HairyCairoChecker.LirSierra.backward",
                    composition="HairyCairoChecker.LirSierra.check_sound_typed")
    require(encoded(lir) == encoded(expected), "placement differs from metered target")


# The checker derives the exactness label from the accepted policy, together with
# the theorem that proves it for every declared function. `returns` names the
# policy; `exactness` is the strength of the resulting typing contract.
DETERMINISTIC = "deterministic"
UP_TO_ALLOCATION = "exact-up-to-allocation"
EXACTNESS = {
    "unique-raw": (DETERMINISTIC, "HairyCairoChecker.V1.Semantic.Accepted.deterministic_returns"),
    "exact-family": (UP_TO_ALLOCATION, "HairyCairoChecker.V1.Semantic.Accepted.returns_up_to_allocation"),
}


def exactness(receipt):
    """Read the checker's own exactness field. Refuse a missing, unknown or mismatched value."""
    require(isinstance(receipt, dict) and "refusal" not in receipt, "no semantic receipt")
    require("exactness" in receipt and "exactness_theorem" in receipt, "receipt has no exactness field")
    label = receipt["exactness"]
    require(isinstance(label, str) and label in {value for value, _ in EXACTNESS.values()},
            f"unknown exactness {label!r}")
    mode = receipt.get("returns")
    require(isinstance(mode, str) and mode in EXACTNESS, f"unknown return policy {mode!r}")
    require((label, receipt["exactness_theorem"]) == EXACTNESS[mode],
            f"exactness {label} does not match the {mode} proof")
    return label


def contract(version, mode, backend, functions, statements, lir=None):
    result = dict(format="hc-check/semantic/v1", upstream="cairo-lang-" + version, backend=backend,
                  scope="all-functions", functions=functions, statements=statements, returns=mode,
                  theorem="HairyCairoChecker.V1.Semantic.Accepted.sound",
                  casm="conditional-on-Automatic.Run", machine_existence=False,
                  source_preservation=False, production=False, route="sierra")
    result["exactness"], result["exactness_theorem"] = EXACTNESS[mode]
    if lir is not None:
        result.update(route="lir-sierra", lir_sha256=lir["lir_sha256"],
                      lir_certificate_sha256=lir["certificate_sha256"],
                      composition="HairyCairoChecker.V1.Semantic.Accepted.placed")
    return result


# Programs whose result types come from the declarations alone. Functions and
# statements on each route. No case here has a hand-written profile: its
# execution evidence is one run per entry, constructed from the artifacts.
STRUCTURAL = {
    "amm_swap": {"reference": (14, 653), "native": (14, 651)},
    "closures": {"reference": (8, 253), "native": (8, 239)},
    "felt_div": {"reference": (6, 110), "native": (6, 110)},
    "loop_break": {"reference": (12, 448), "native": (12, 448)},
    "loop_sum": {"reference": (8, 188), "native": (8, 188)},
    "mutual_recursion": {"reference": (9, 251), "native": (9, 251)},
    "recursion_fib": {"reference": (5, 156), "native": (5, 156)},
    "u16_math": {"reference": (7, 146), "native": (7, 146)},
    "u256_divmod": {"reference": (7, 148), "native": (7, 148)},
    "u256_inv_mod": {"reference": (8, 297), "native": (5, 273)},
}


def policy(case, route, typed, outcomes):
    # Native mulmod has an additional nonzero test and a reachable panic
    # helper. No deterministic claim is transferred from the reference.
    if route == "native" and case == "u512_divmod":
        return "exact-family"
    if case in typed:
        return "unique-raw"
    if case in outcomes or case in STRUCTURAL:
        return "exact-family"
    return None


def independent(version, name, route, result, backend, functions, statements, lir):
    """Check that a guarded proof did not supply the row's unguarded semantic decision.

    A structural program must carry its own complete receipt for this exact artifact. Any
    other program must still be refused.
    """
    if name not in STRUCTURAL:
        return isinstance(result, dict) and set(result) == {"refusal"}
    if STRUCTURAL[name][route] != (functions, statements):
        return False
    return encoded(result) == encoded(contract(version, "exact-family", backend, functions, statements, lir))


def verify(version, rows, typed, outcomes, paired):
    """Recompute every positive claim and the combined denominator."""
    routes = ("reference", "native") if paired else ("reference",)
    require(not set(typed).intersection(outcomes) and not set(STRUCTURAL).intersection([*typed, *outcomes]),
            "ambiguous semantic policies")
    require(len({r["case"] for r in rows}) == len(rows), "repeated semantic case")
    artifacts, obligations = [], []
    counts = {route: Counter(programs=0, functions=0, statements=0, unproved=0,
                             deterministic=0, families=0, proved_functions=0, proved_statements=0)
              for route in routes}
    for row in rows:
        name = row["case"]
        require(set(row.get("semantics", {})) == set(routes) and ("native_lir" in row) == paired,
                f"{version}/{name}: incomplete route coverage")
        for route in routes:
            tag = f"{version}/{name}/{route}"
            target = row["operations"][route]
            backend = target["backend"]
            lir = None
            if route == "native":
                raw = row["native_sierra"].encode()
                program = json.loads(raw)
                functions, statements = len(program["funcs"]), len(program["statements"])
                require(sha256(raw).hexdigest() == backend["sierra_sha256"], f"{tag}: detached target")
                lir = row["native_lir"]
                check_lir(version, lir, backend, functions, statements)
                artifacts.append((name, lir, backend))
                obligations.append((name, backend["sierra_sha256"], target["obligations"]))
            else:
                functions, statements = row["functions"], row["statements"]
            require(type(functions) is int and type(statements) is int and 0 < functions <= statements
                    and statements == len(target["rows"]), f"{tag}: wrong semantic scope")
            mode = policy(name, route, typed, outcomes)
            result = row["semantics"][route]
            metrics = counts[route]
            metrics.update(programs=1, functions=functions, statements=statements)
            if route == "reference":
                require(row["status"] == ("typed" if mode == "unique-raw" else "conditional"),
                        f"{tag}: changed raw determinism")
            if mode is None:
                require(isinstance(result, dict) and set(result) == {"refusal"}
                        and isinstance(result["refusal"], str) and re.fullmatch(
                            r"OBL-SEMANTIC: OBL-AUTO-TYPE: .+ / OBL-AUTO-OUTCOME: .+", result["refusal"]),
                        f"{tag}: expected explicit semantic refusal")
                if route == "reference":
                    require(result["refusal"].startswith("OBL-SEMANTIC: " + row["reason"] + " / "),
                            f"{tag}: inconsistent deterministic refusal")
                metrics["unproved"] += 1
                continue
            require(name not in STRUCTURAL or STRUCTURAL[name][route] == (functions, statements),
                    f"{tag}: changed structural scope {(functions, statements)}")
            expected = contract(version, mode, backend, functions, statements, lir)
            require(encoded(result) == encoded(expected), f"{tag}: missing or invalid semantic receipt")
            metrics["deterministic" if exactness(result) == DETERMINISTIC else "families"] += 1
            metrics.update(proved_functions=functions, proved_statements=statements)
    if paired:
        native = counts["native"]
        require((native["functions"], native["statements"]) == NATIVE_SCOPE[version],
                f"{version}: changed native denominator")
        actual = sha256(encoded([version, sorted(artifacts)])).hexdigest()
        require(actual == NATIVE_ARTIFACTS[version], f"{version}: changed native artifacts ({actual})")
        actual = sha256(encoded([version, sorted(obligations)])).hexdigest()
        require(actual == NATIVE_OBLIGATIONS[version], f"{version}: changed native obligations ({actual})")
    return {route: dict(count) for route, count in counts.items()}
