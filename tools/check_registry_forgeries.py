"""Replay gas forgeries against complete, metered claims for the Cairo 2.22.0 release.

Run python3 -I tools/check_registry_forgeries.py ORACLE CHECKER [--report PATH]
after materializing the release corpus. --legacy ORACLE_219 also replays the
legacy 2.19.6 profile and its historical recipes (make legacy-2.19.6, not the
release gate). No historical fixture is
rewritten. The oracle generates a fresh registry certificate, local cost table
and gas metadata separately. Both hc-check modes must first accept the untouched
artifacts. Never count a parser error, a different obligation, or an unchecked
partial site as a successful semantic rejection.

The inventory distinguishes measured rejections here from other suites' test
definitions. It does not infer a mutation score for a suite it did not run.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from release_corpus import CORPUS, HISTORICAL, PROFILE  # noqa: E402

FORGERIES = REPO / "conformance/forgeries"
RECIPES = FORGERIES / "sierra-casm-2.19.6"  # legacy 2.19.6 recipes, inventoried with --legacy
MODES = ("registry", "strict")
PRICED = {"hash_mix", "poseidon_hash"}
DEBITS = {"withdraw_gas", "withdraw_gas_all"}
CREDITS = {"redeposit_gas", "get_unspent_gas"}
CLASSES = {"F-" + suffix for suffix in (
    "HINT", "INSTANCE", "AP", "STACK", "GAS", "BRANCH", "RELOC", "ENCODE",
    "REFS", "ENTRY", "BIND", "COST", "CERT",
)}
# Classified under F-STACK in §9.3, recorded separately by review 2.
FRAME = "F-FRAME"
# Whole-program gas composition (hc-check sierra-casm-math-report): an understated
# local tariff must leave the gas_composition receipt open with OBL-LF-COST.
COMPOSE = "F-GAS-COMPOSE"
# Receipts proved under the named syscall host contract carry their own status.
HOST_STATUS = "conditional-on-contracts"
HOST_ASSUMPTION = "STARKNET-SYSCALL-GAS-HOST"
ARENA_ASSUMPTION = "SEGMENT-ARENA-VALIDATED"
COMPOSE_MODE = "operations"
# Accepted understatements per program on Cairo 2.22.0. The tariff is upstream's and the
# corpus is pinned, so a lower number means that forgeries were lost, not that there are fewer.
COMPOSE_EDITS = {"hash_mix": 7, "loop_sum": 4, "boxed_enum_gas": 9, "sn_storage": 9,
                 "keccak_u256": 32, "dict_felt": 7}
TARIFF_THEOREM = "HairyCairoChecker.Gas.Tariff.Tariffed.total"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def encode(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


def invoke(args, status=0, reason=""):
    result = subprocess.run(args, capture_output=True, text=True)
    label = " ".join(map(str, args))
    require(result.returncode == status and (not status or not result.stdout)
            and reason in result.stderr and "panicked at" not in result.stderr.lower()
            and "accepted:" not in result.stderr,
            f"{label}: expected exit {status} {reason!r}, got {result.returncode} "
            f"stdout={result.stdout[:500]!r} stderr={result.stderr[:1000]!r}")
    return result.stdout


def record(rows, version, mode, case, cls, test, reason, **details):
    rows.append({"upstream": version, "mode": mode, "case": case, "class": cls,
                 "test": test, "reason": reason, "status": 1, **details})


def precursor(checker, work, rows):
    """The six old hand-written M0 controls share one valid ret envelope."""
    valid = read(FORGERIES / "encoding/size-lie.json")
    valid["body"]["instructions"][0]["size"] = 1
    control = work / "m0.json"
    control.write_bytes(encode(valid))
    require("accepted: sierra-to-casm casm-encoding, 1 instructions" in invoke([checker, control]),
            "M0 ret control did not reach encoding verification")
    cases = {
        "encoding/size-lie": "instruction 0: size 2 but the encoding implies 1",
        "encoding/too-wide": "instruction 0: word 39238596913736417278 is not a valid instruction encoding",
        "encoding/two-op1-sources": "instruction 0: word 2346234666224156670 is not a valid instruction encoding",
        "envelope/empty-claim": "casm-encoding certificate lists no instructions",
        "envelope/short-digest": "input_sha256 is not 64 lowercase hex digits",
        "envelope/wrong-stage": "no checker for body kind",
    }
    require({p.relative_to(FORGERIES).with_suffix("").as_posix()
             for k in ("encoding", "envelope") for p in (FORGERIES / k).glob("*.json")} == set(cases),
            "review M0 inventory and provide a diagnostic for every new case")
    for name, reason in cases.items():
        invoke([checker, FORGERIES / (name + ".json")], 1, "rejected: " + reason)
        cls = "F-ENCODE" if name.startswith("encoding/") else "F-CERT"
        record(rows, None, "M0", "ret", cls, name, reason)
    bad = work / "bad-version.json"
    bad.write_bytes(encode(dict(valid, format_version=1)))
    reason = "unsupported format_version 1"
    invoke([checker, bad], 1, "rejected: " + reason)
    record(rows, None, "M0", "ret", "F-CERT", "version", reason)


def inventory():
    """Count definitions, not results, including the old unclaimed sites (legacy 2.19.6)."""
    by_class = defaultdict(Counter)
    gas = {}
    for path in sorted(RECIPES.glob("*/*.json")):
        r = read(path)
        cls, name = r["class"], r["case"]
        require(cls in CLASSES and type(r["claimed"]) is bool and path.parent.name == cls.lower()
                and r["format"] == "hc-forgery/sierra-casm/v1", f"unknown recipe {path}")
        by_class[cls]["claimed" if r["claimed"] else "unclaimed"] += 1
        if cls == "F-GAS":
            require(name not in gas and path.name == f"{name}.perturb-gas-constant.json"
                    and r["operator"] == "perturb-gas-constant" and not r["claimed"]
                    and r["reject"] == "OBL-GLUE-INSTANCE" and len(r["edits"]) == 1,
                    f"review new gas recipe {path}")
            gas[name] = r
    require(len(gas) == 45 and PRICED.issubset(gas), "review changed historical F-GAS inventory")
    return dict(by_class), gas


def generic_ids(program):
    by_id = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    return [by_id[r["Invocation"]["libfunc_id"]["id"]] if "Invocation" in r else "return"
            for r in program["statements"]]


class Trial:
    """Immutable accepted inputs. Mutations always use independent private files."""

    def __init__(self, oracle, checker, version, corpus, pins, name, work, rows, controls):
        self.version, self.name, self.rows = version, name, rows
        self.oracle, self.checker = oracle, checker
        self.work = work / version / name
        self.work.mkdir(parents=True)
        self.paths = {}
        for kind in ("sierra", "casm"):
            path = corpus / name / f"program.{kind}.json"
            require(sha256_file(path) == pins[f"{name}/{path.name}"], f"unpinned {version} {path}")
            self.paths[kind] = path
        for kind, cmd in (("certificate", ["cert", "--claims", "registry"]),
                          ("meta", ["gas-meta"]), ("costs", ["gas-costs"])):
            path = self.work / (kind + ".json")
            invoke([oracle, cmd[0], self.paths["sierra"], *cmd[1:], "-o", path])
            self.paths[kind] = path
        self.digests = {k + "_sha256": sha256_file(v) for k, v in self.paths.items()}
        self.program, self.casm, self.cert, self.meta, self.costs = (
            read(self.paths[k]) for k in ("sierra", "casm", "certificate", "meta", "costs"))
        self.ids = generic_ids(self.program)
        self.stmts = self.cert["statements"]
        self.amounts = {r["statement"]: r["amount"] for r in self.meta["gas"]}
        self.debits = [i for i, g in enumerate(self.ids) if g in DEBITS]
        self.credits = [i for i, g in enumerate(self.ids) if g in CREDITS]
        self.tables = [r["statement"] for r in self.meta.get("token_usages", [])
                       if self.ids[r["statement"]] == "withdraw_gas"]
        marker = "cairo-lang-" + version
        require(all(doc["upstream"] == marker for doc in (self.cert, self.meta, self.costs))
                and self.casm["producer"] == f"cairo-lang {version}"
                and self.cert["scope"] == "complete" and len(self.stmts) == len(self.ids)
                and all(s["impl"] != "uncertified" for s in self.stmts)
                and len(self.amounts) == len(self.meta["gas"])
                and set(self.amounts) == set(self.debits + self.credits)
                and self.tables == [i for i in self.debits if self.stmts[i]["impl"] == "withdraw_gas_priced"]
                and all(d["sierra_sha256"] == self.digests["sierra_sha256"] for d in (self.meta, self.costs)),
                f"{version}/{name}: expected complete, release-bound registry evidence")
        result = invoke(self.command("registry", self.paths))
        require("accepted: sierra-casm v1 (complete)" in result and " 0 uncertified" in result
                and "check_sound applies" in result and "Lean wallet checked against" in result
                and "unchecked gas" not in result, f"{version}/{name}: {result}")
        receipt = json.loads(invoke(self.command("strict", self.paths)))
        require(receipt["format"] == "hc-check/sierra-casm/v1" and receipt["scope"] == "complete"
                and receipt["kernel"] is True and receipt["mode"] == "metered"
                and all(receipt[k] == h for k, h in self.digests.items())
                and receipt["proof_scopes"].get("gas_metadata", 0) == len(self.amounts),
                f"{version}/{name}: wrong metered receipt or gas coverage")
        controls.append({"upstream": version, "case": name, "modes": list(MODES), "receipt": receipt,
                         "debits": self.debits, "credits_and_queries": self.credits,
                         "implicit_price_tables": self.tables})

    def command(self, mode, paths):
        strict = mode == "strict"
        return [self.checker, "sierra-casm-complete" if strict else "sierra-casm",
                paths["sierra"], paths["casm"], paths["certificate"],
                "--meta", paths["meta"], "--costs", paths["costs"], *(["--json"] if strict else [])]

    def reject(self, cls, test, reason, *, modes=MODES, **changed):
        paths = dict(self.paths)
        digests = {}
        for k, doc in changed.items():
            data = encode(doc)
            digests[k] = sha256(data).hexdigest()
            require(doc != read(self.paths[k]), f"{self.name}/{test}: no change to {k}")
            paths[k] = self.work / ("changed-" + k + ".json")
            paths[k].write_bytes(data)
        require(changed and cls in CLASSES | {FRAME}, f"empty or unknown mutation {test}")
        for mode in modes:
            try:
                invoke(self.command(mode, paths), 1, "rejected: " + reason)
            except ValueError as error:
                raise ValueError(f"{self.version}/{self.name}/{mode}/{test}: {error}") from error
            record(self.rows, self.version, mode, self.name, cls, test, reason, changed_sha256=digests)

    def rebind(self, program):
        # For tests targeting environment / branch checks, the charge graph is
        # unchanged. Rebind *both* verifier inputs so digest checks cannot pass
        # the test on behalf of the intended semantic check.
        digest = sha256(encode(program)).hexdigest()
        return dict(sierra=program, meta=dict(self.meta, sierra_sha256=digest),
                    costs=dict(self.costs, sierra_sha256=digest))

    def instance(self, i):
        return (f"OBL-GLUE-INSTANCE: statement {i} at pc {self.stmts[i]['pc']}: "
                f"code is not the proved {self.ids[i]}")

    def change_word(self, pc, to, *, original=None):
        doc = deepcopy(self.casm)
        word = doc["bytecode"][pc]
        require(word != str(to) and (original is None or word == original), f"{self.name}: stale word {pc}")
        doc["bytecode"][pc] = str(to)
        # Match hc-conform's rendering, so the frozen historical digest
        # checks the *exact* modified artifact as well as the numeric delta.
        for op in doc["instructions"]:
            if op["pc"] <= pc < op["pc"] + op["size"]:
                op["text"] = "(forged) was: " + op["text"]
                break
        return doc


def price_pc(trial, i):
    """Identify the actual debit, independently of the old recipe's label."""
    stmt, k = trial.stmts[i], trial.amounts[i]
    start, kind = stmt["pc"], stmt["impl"]
    stop = trial.stmts[i + 1]["pc"]
    words = trial.casm["bytecode"]
    if kind == "withdraw_gas":
        # The other addition, at +3, uses the complementary failure bound.
        require(stop == start + 10 and int(words[start + 3]) == (1 << 128) - k,
                f"{trial.name}: unexpected ordinary withdrawal at {i}")
        pc = start + 8
    else:
        require(kind in ("withdraw_gas_all", "withdraw_gas_priced"),
                f"{trial.name}: wrong withdrawal implementation {kind}")
        # Priced withdrawals with an implicit table prepend a two-word
        # call and two-word address calculation. Neither is the price.
        start += 4 if kind == "withdraw_gas_priced" else 0
        # op1 immediate, res add, regular pc (Cairo flags bits 2..9).
        pc = next(op["pc"] + 1 for op in trial.casm["instructions"]
                  if start <= op["pc"] < stop and op["size"] == 2
                  and ((int(words[op["pc"]]) >> 48) & 0x3fc) == 0x24)
    require(pc < stop and words[pc] == str(k), f"{trial.name}: missing debit {k} at {pc}")
    return pc


def partial_replay(t, recipe, i, edited, observations):
    """Two historical failures were outside the original claimed scope."""
    path = t.work / "baseline.json"
    invoke([t.oracle, "cert", t.paths["sierra"], "-o", path])
    cert = read(path)
    require(cert["scope"] == "partial" and cert["statements"][i]["impl"] == "uncertified"
            and sha256_file(path) == recipe["base_sha256"]["cert"], "historical certificate drift")
    base = dict(t.paths, certificate=path)
    priced = t.command("registry", base)
    plain = priced[:-4]
    for args in (plain, priced):
        require("accepted: sierra-casm v1 (partial)" in invoke(args), "expected partial baseline")
    mutated = t.work / "historical.casm.json"
    mutated.write_bytes(encode(edited))
    plain[3] = priced[3] = mutated
    # A future strengthening may reject this even without metering. An
    # acceptance must explicitly name the unchecked withdrawal, never cost
    # us a rejection in either of the metered registry scores.
    result = subprocess.run(plain, capture_output=True, text=True)
    if result.returncode == 0:
        warning = re.search(r"unchecked gas at statements (\[[^\]]+\])", result.stdout)
        require(warning and i in json.loads(warning[1]) and "(partial)" in result.stdout
                and "check_sound applies" not in result.stdout,
                f"{t.name}: historical gas edit accepted without its scope warning")
        outcome = "accepted-unclaimed"
    else:
        require(result.returncode == 1 and not result.stdout
                and re.search(r"rejected: (OBL-LF-COST|OBL-GLUE-INSTANCE):", result.stderr),
                f"{t.name}: unexpected historical result {result.stderr}")
        outcome = "rejected"
    observations.append({"upstream": t.version, "mode": "baseline-no-prices", "case": t.name,
                         "class": "F-GAS", "statement": i, "outcome": outcome})
    reason = "OBL-LF-COST: inconsistent builtin withdrawal constant at pc " + str(recipe["edits"][0]["pc"] - 1)
    invoke(priced, 1, "rejected: " + reason)
    record(t.rows, t.version, "baseline-metered", t.name, "F-GAS", "priced-unclaimed", reason)


def replay(t, recipe, observations):
    """Historical bytes on 2.19, fresh typed statement ranges on 2.22.

    Exercise all withdrawals in the affected programs. Seven legacy edits
    actually hit a price-table relocation. Preserve those edits and mutate
    each real debit as a separate check, even if the charge is zero.
    """
    historical = t.version == LEGACY_VERSION
    exact = None
    if historical and recipe:
        edit, = recipe["edits"]
        match = re.match(r"statement (\d+) \((withdraw_gas(?:_all)?)\): gas constant at pc (\d+) ",
                         recipe["description"])
        require(match and edit["op"] == "set-word" and int(match[3]) + 1 == edit["pc"]
                and int(edit["from"]) > 0 and int(edit["to"]) == int(edit["from"]) - 1,
                f"{t.name}: stale recipe")
        i, exact = int(match[1]), edit["pc"]
        require(t.ids[i] == match[2] and t.stmts[i]["pc"] < exact < t.stmts[i + 1]["pc"]
                and all(t.digests[k + "_sha256"] == recipe["base_sha256"][k] for k in ("sierra", "casm")),
                f"{t.name}: mismatched source, body or artifact")
        edited = t.change_word(exact, edit["to"], original=edit["from"])
        require(sha256(encode(edited)).hexdigest() == recipe["forged_sha256"]["casm"],
                f"{t.name}: historical byte-for-byte replay failed")
        if t.name in PRICED:
            require(match[2] == "withdraw_gas_all" and edit["from"] == "2970",
                    f"{t.name}: changed legacy unclaimed price")
            partial_replay(t, recipe, i, edited, observations)
        if exact == price_pc(t, i):
            cls = "F-GAS"
        else:
            require(t.stmts[i]["impl"] == "withdraw_gas_priced" and exact == t.stmts[i]["pc"] + 3,
                    f"{t.name}: recipe word {exact} is neither a price nor its relocation")
            cls = "F-RELOC"
        t.reject(cls, f"historical-word-{exact}", t.instance(i), casm=edited)

    for i in t.debits:
        pc = price_pc(t, i)
        amount = t.amounts[i]
        if pc != exact:
            t.reject("F-GAS", f"withdraw-{i}-word-{pc}", t.instance(i),
                     casm=t.change_word(pc, amount - 1 if amount else 1))
        if t.stmts[i]["impl"] == "withdraw_gas_priced":
            loc = t.stmts[i]["pc"] + 3
            if loc != exact:
                t.reject("F-RELOC", f"price-table-{i}-word-{loc}", t.instance(i),
                         casm=t.change_word(loc, int(t.casm["bytecode"][loc]) - 1))
    require(not recipe or t.debits, f"{t.name}: no counterpart to the historical withdrawal")

    # Some credits compile to no instructions at all. Never pretend there is
    # an immediate to corrupt. Raise each refund or query separately against
    # the untouched verifier price table, even for zero-valued actions.
    for i in t.credits:
        meta = deepcopy(t.meta)
        next(r for r in meta["gas"] if r["statement"] == i)["amount"] += 1
        t.reject("F-GAS", f"wallet-{t.ids[i]}-{i}", "OBL-META-SOLVE: the gas metadata differs", meta=meta)


def prices(t):
    """Reach the price and wallet checks with otherwise well-formed mutations."""
    i = t.ids.index("withdraw_gas_all")
    amount, pc = t.amounts[i], price_pc(t, i)
    require(amount > 0 and t.meta["token_usages"] and t.stmts[i]["hints"],
            f"{t.name}: need a priced withdrawal with hints")
    lowered = t.change_word(pc, amount - 1)
    t.reject("F-GAS", "overcharge", t.instance(i), casm=t.change_word(pc, amount + 1))
    reason = "OBL-META-SOLVE: the gas metadata differs from the checked solver's amounts"
    forged = deepcopy(t.meta)
    next(r for r in forged["gas"] if r["statement"] == i)["amount"] -= 1
    t.reject("F-COST", "understate-wallet", reason, meta=forged)
    t.reject("F-COST", "understate-both-wallet-and-casm", reason, meta=forged, casm=lowered)
    # With a live token row, deleting only the amount fails binding. Delete
    # the entire statement from both maps to reach the solver independently.
    remaining = [r for r in t.meta["gas"] if r["statement"] != i]
    tokens = [r for r in t.meta["token_usages"] if r["statement"] != i]
    require(len(tokens) + 1 == len(t.meta["token_usages"]), "missing priced token row")
    t.reject("F-GAS", "orphan-counts", f"OBL-META-BIND: invalid builtin counts at statement {i}",
             meta=dict(t.meta, gas=remaining))
    t.reject("F-GAS", "omit-wallet", reason, meta=dict(t.meta, gas=remaining, token_usages=tokens))
    t.reject("F-GAS", "duplicate-wallet", "OBL-META-BIND: duplicate statement",
             meta=dict(t.meta, gas=t.meta["gas"] + [t.meta["gas"][0]]))
    t.reject("F-COST", "remove-runtime-counts",
             "OBL-META-SOLVE: builtin counts disagree with the local cost table",
             meta=dict(t.meta, token_usages=[]))
    costs = deepcopy(t.costs)
    align = costs["ap_changes"][0]
    align["ap_change"] += 1
    t.reject("F-AP", "shift-alignment", f"OBL-META-SOLVE: alignment differs at statement {align['statement']}",
             costs=costs)
    t.reject("F-COST", "duplicate-local-price", "OBL-META-SOLVE: duplicate cost key",
             costs=dict(t.costs, libfuncs=t.costs["libfuncs"] + [t.costs["libfuncs"][0]]))
    t.reject("F-BIND", "foreign-metadata", "OBL-META-BIND: the gas metadata is for the Sierra file",
             meta=dict(t.meta, sierra_sha256="0" * 64))
    t.reject("F-BIND", "foreign-prices", "OBL-META-SOLVE: the gas cost table is for the Sierra file",
             costs=dict(t.costs, sierra_sha256="0" * 64))
    other = LEGACY_VERSION if t.version == UPSTREAM_VERSION else UPSTREAM_VERSION
    t.reject("F-BIND", "cross-profile-prices", f"OBL-META-SOLVE: upstream cairo-lang-{other} differs",
             costs=dict(t.costs, upstream="cairo-lang-" + other))
    for key in ("meta", "costs"):
        cert = deepcopy(t.cert)
        cert["inputs"][key] = "untrusted.json"
        t.reject("F-CERT", "select-" + key, f"OBL-CERT-SHAPE: inputs.{key}: gas information must come from the verifier",
                 certificate=cert)
    t.reject("F-CERT", "wrong-format", "OBL-CERT-SHAPE: unsupported format", certificate=dict(t.cert, format="invented"))
    first = t.costs["ap_changes"][0]["statement"]
    t.reject("F-CERT", "empty-statement-table", f"OBL-META-SOLVE: alignment differs at statement {first}",
             certificate=dict(t.cert, statements=[]))
    # Removing just the final return keeps the alignment rows intact.
    require(t.ids[-1] == "return", "expected a final return after every alignment")
    t.reject("F-CERT", "short-statement-table",
             f"OBL-GLUE-INSTANCE: certificate has {len(t.stmts)-1} statements",
             certificate=dict(t.cert, statements=t.stmts[:-1]))
    t.reject("F-CERT", "scope-downgrade", "OBL-COMPLETE: whole-program verification requires",
             modes=("strict",), certificate=dict(t.cert, scope="partial"))


def glue(t):
    """Exercise proof obligations independently, without stale price digests."""
    cert = deepcopy(t.cert)
    cert["functions"][0]["entry_pc"] += 1
    t.reject("F-ENTRY", "entry-offset", "OBL-GLUE-ENTRY: the entry table disagrees", certificate=cert)

    # A tail call has no surviving AP-relative temporaries to mask this
    # error with a reference or a join-point violation.
    call = next(j for j, name in enumerate(t.ids[:-1])
                if name == "function_call" and t.ids[j + 1] == "return"
                and t.stmts[j]["branches"][0]["refs_out"][0])
    pc = t.stmts[call]["pc"]
    cert = deepcopy(t.cert)
    b = cert["statements"][call]["branches"][0]
    b["ap_change"] = 0 if b["ap_change"] == "unknown" else b["ap_change"] + 1
    t.reject("F-AP", "callee-ap", f"OBL-GLUE-AP: statement {call}: the call claims ap change",
             certificate=cert)
    cert = deepcopy(t.cert)
    cert["statements"][call]["branches"][0]["refs_out"][0][0]["deref"]["off"] += 1
    t.reject("F-STACK", "call-result-offset", f"OBL-GLUE-STACK: statement {call}: results not at",
             certificate=cert)
    t.reject("F-RELOC", "call-rel", f"OBL-GLUE-INSTANCE: statement {call} at pc {pc}: not `call rel",
             casm=t.change_word(pc + 1, int(t.casm["bytecode"][pc + 1]) + 1))
    ret = t.stmts[call + 1]["pc"]
    reason = f"OBL-GLUE-INSTANCE: statement {call + 1} at pc {ret}: not `ret`"
    t.reject("F-ENCODE", "ret-wide", reason,
             casm=t.change_word(ret, int(t.casm["bytecode"][ret]) + (1 << 65)))
    t.reject("F-INSTANCE", "ret-replaced", reason, casm=t.change_word(ret, t.casm["bytecode"][pc]))

    i = t.ids.index("withdraw_gas_all")
    stmt = t.stmts[i]
    h = stmt["hints"][0]["pc"]
    for test in ("omit-hint", "extra-hint"):
        casm = deepcopy(t.casm)
        op = next(p for p in casm["instructions"] if p["pc"] == h)
        op["hints"] = [] if test == "omit-hint" else op["hints"] * 2
        t.reject("F-HINT", test, f"OBL-GLUE-HINT: statement {i} at pc {stmt['pc']}: hints are not",
                 casm=casm)
    for test in ("omit-lemma", "wrong-lemma"):
        cert = deepcopy(t.cert)
        sites = cert["statements"][i]["hints"]
        if test == "omit-lemma":
            sites.pop(0)
        else:
            sites[0]["constrained_by"]["lemma"] = "other_impl_sound"
        t.reject("F-HINT", test, f"OBL-GLUE-HINT: hint at pc {h} does not cite", certificate=cert)
    cert = deepcopy(t.cert)
    cert["statements"][i]["hints"] *= 2
    t.reject("F-HINT", "duplicate-citation", f"OBL-GLUE-HINT: statement {i} has duplicate or misplaced",
             certificate=cert)

    program = deepcopy(t.program)
    var = 1 << 60
    program["statements"][i]["Invocation"]["args"][0]["id"] = var
    t.reject("F-REFS", "non-live-input", f"OBL-GLUE-REFS: statement {i}: variable {var} is not live",
             **t.rebind(program))
    program = deepcopy(t.program)
    branch = program["statements"][i]["Invocation"]["branches"][0]
    require(branch["target"] == "Fallthrough", f"{t.name}: expected fallthrough")
    branch["target"] = {"Statement": i + 1}
    t.reject("F-BRANCH", "fallthrough-to-explicit", f"OBL-GLUE-BRANCH: statement {i}: branch kinds differ",
             **t.rebind(program))


def local_frame(t):
    """Repeat review 2's coordinated, externally visible out-of-frame move.

    A one-word-only mutation would exercise instance equality instead. Adjust
    the proof's slot, every operator using it, and the corresponding hint.
    """
    require(t.ids[:2] == ["alloc_local", "finalize_locals"]
            and t.casm["bytecode"][1] == "1", f"{t.name}: unexpected frame layout")

    def move(x):
        if isinstance(x, list):
            return [move(v) for v in x]
        if isinstance(x, dict):
            if x == {"off": 0, "reg": "fp"}:
                return dict(x, off=1)
            return {k: move(v) for k, v in x.items()}
        return x

    cert = dict(t.cert, statements=move(t.stmts))
    casm = deepcopy(t.casm)
    for pc, shift in [(35, 0), (42, 16), (48, 16)]:
        word = int(casm["bytecode"][pc])
        require((word >> shift) & 0xffff == 0x8000, "expected zero local offset")
        casm["bytecode"][pc] = str(word + (1 << shift))
    hint = next(p for p in casm["instructions"] if p["pc"] == 40)["hints"]
    require("register: FP, offset: 0 }" in hint[0], "missing local in comparison hint")
    hint[0] = hint[0].replace("register: FP, offset: 0 }", "register: FP, offset: 1 }")
    t.reject(FRAME, "move-local-outside-frame", "OBL-GLUE-FRAME: statement 0: the local",
             casm=casm, certificate=cert)


def constants(t):
    end = t.cert["code_size"]
    words = t.casm["bytecode"]
    require(end < len(words), "no constant segment")
    t.reject("F-RELOC", "descriptor-word", "OBL-GLUE-INSTANCE: constant segments differ",
             casm=t.change_word(len(words) - 1, int(words[-1]) + 1))
    t.reject("F-RELOC", "uncovered-tail", "OBL-GLUE-INSTANCE: words after the code are not covered",
             casm=dict(t.casm, bytecode=words + ["1"]))


def wallet(t):
    """A self-consistent local change still conflicts with the verified amount."""
    i = next(j for j, st in enumerate(t.stmts)
             if st["impl"] == "withdraw_gas" and t.amounts[j] > 0)
    start, k = t.stmts[i]["pc"], t.amounts[i]
    doc = t.change_word(start + 3, (1 << 128) - k + 1)
    t.reject("F-GAS", "failure-shift", t.instance(i), casm=doc)
    hint = next(p for p in doc["instructions"] if p["pc"] == start)["hints"]
    require(f"value: {k} }}" in hint[0], f"{t.name}: missing hint charge {k}")
    hint[0] = hint[0].replace(f"value: {k} }}", f"value: {k-1} }}")
    doc["bytecode"][start + 8] = str(k - 1)
    t.reject("F-GAS", "undercharge-both-arms-and-hint", t.instance(i), casm=doc)


def composition(t, host=False, arena=False):
    """F-GAS-COMPOSE: understate one branch of the local tariff, keeping the metadata valid.

    The untouched operation report must discharge gas_metadata with lf_cost "ok" (for a
    program with syscalls, `host`, under the named STARKNET-SYSCALL-GAS-HOST contract, and
    for one with dictionaries, `arena`, under SEGMENT-ARENA-VALIDATED, with
    a separate status, never "discharged"). Then each
    regular libfunc branch constant is lowered by one hole (10) in turn (a syscall's constant,
    which includes upstream's allowance for the OS side, is set to 0). Where the wallet
    check (OBL-META-SOLVE) or the fixed function_call price rejects the edit, the
    understatement is visible to the solver and belongs to another class. Every edit the
    checker accepts is one only the machine cost check can see: its composition receipt must
    be open with OBL-LF-COST. A single discharged receipt fails the run. Returns the count.
    """
    def report(costs):
        return [t.checker, "sierra-casm-math-report", t.paths["sierra"], t.paths["casm"],
                t.paths["certificate"], "--meta", t.paths["meta"], "--costs", costs, "--json"]
    untouched = json.loads(invoke(report(t.paths["costs"])))["gas_composition"]
    expected = HOST_STATUS if host or arena else "discharged"
    require(untouched.get("status") == expected and untouched.get("lf_cost") == "ok"
            and untouched.get("host_assumption") == (HOST_ASSUMPTION if host else None)
            and untouched.get("arena_assumption") == (ARENA_ASSUMPTION if arena else None)
            and untouched.get("lf_cost_theorem") == TARIFF_THEOREM,
            f"{t.version}/{t.name}: expected a discharged composition with checked costs, got {untouched}")
    count = 0
    for li, lf in enumerate(t.costs["libfuncs"]):
        for bi, constant in enumerate(lf["branches"]):
            if constant < 10:
                continue
            forged = deepcopy(t.costs)
            # A syscall's constant also carries upstream's allowance for the OS side
            # (SYSTEM_CALL_COST), which the tariff does not measure: under
            # STARKNET-SYSCALL-GAS-HOST the OS is paid from the gas handed over. Lowering it by
            # one hole stays above the caller's CASM, so drop the whole constant instead.
            syscall = lf["generic"].endswith("_syscall")
            forged["libfuncs"][li]["branches"][bi] = 0 if syscall else constant - 10
            data = encode(forged)
            path = t.work / "changed-costs.json"
            path.write_bytes(data)
            test = f"{'zero' if syscall else 'understate'}-{lf['generic']}-{lf['id']}-branch-{bi}"
            result = subprocess.run(report(path), capture_output=True, text=True)
            if result.returncode:
                require(result.returncode == 1 and ("rejected: OBL-META-SOLVE:" in result.stderr
                                                    or "function_call costs" in result.stderr),
                        f"{t.version}/{t.name}/{test}: unexpected rejection {result.stderr[:300]!r}")
                continue
            receipt = json.loads(result.stdout)["gas_composition"]
            reason = receipt.get("reason", "")
            require(receipt.get("status") == "open" and reason.startswith("OBL-GAS-COMPOSE: OBL-LF-COST: "),
                    f"{t.version}/{t.name}/{test}: understated tariff not refused: {receipt}")
            record(t.rows, t.version, COMPOSE_MODE, t.name, COMPOSE, test, reason.split(": ", 1)[1],
                   status=0, changed_sha256={"costs": sha256(data).hexdigest()})
            count += 1
    require(count > 0, f"{t.version}/{t.name}: no understated tariff the metadata still agrees with")
    return count


# These suites have their own entry points, fixtures and exit checks. This
# list describes what to run. It never awards a rejection for finding a file.
OTHER_SUITES = [
    ("M0-generated", "hc-conform forgeries", "hc-check <envelope>",
     "F-ENCODE", "invalid word or size, exit 1"),
    ("registry", "hc-conform forgeries", "sierra-casm --meta",
     "2.22.0 recipe inventory", "claimed sites, exit 1; unclaimed sites conditional"),
    ("baseline-review", "conformance/forgeries/review/forge.py", "sierra-casm",
     "F-AP F-STACK F-ENTRY F-HINT F-INSTANCE", "OBL-GLUE-{AP,STACK,ENTRY,HINT,INSTANCE}"),
    ("strict-driver", "tools/check_strict.py", "hc compile --require-complete",
     "F-BIND F-CERT F-GAS", "withhold mismatched outputs and receipts"),
    ("unmetered-optimizer", "tools/check_power.py", "casm-power / casm-unroll",
     "F-ENTRY F-HINT F-INSTANCE F-CERT", "recompute loop and hint witnesses"),
    ("unmetered-optimizer", "tools/check_product.py", "casm-product",
     "F-INSTANCE F-CERT F-GAS", "replay the unmetered product and transport"),
    ("unmetered-optimizer", "tools/check_fold.py", "casm-fold",
     "F-INSTANCE F-CERT", "recompute the fold plan and compare the lowering"),
    ("metered-optimizer", "tools/check_metered.py", "casm-superopt / hc verify",
     "F-GAS F-ENTRY F-HINT F-AP F-CERT F-RELOC", "reject altered artifacts even after resealing"),
    ("Sierra-optimizer", "tools/check_sierra_traces.py", "sierra-*",
     "F-BIND F-BRANCH F-REFS F-GAS F-CERT", "check source, target and rewrite witness"),
]


def check_composed(composed):
    """Every F-GAS-COMPOSE program ran and refused exactly its pinned number of edits."""
    require(composed == COMPOSE_EDITS, f"gas composition forgeries differ from the pinned counts: "
                                       f"{set(composed.items()) ^ set(COMPOSE_EDITS.items())}")
    return sum(composed.values())


def summarize(rows, controls, recipes, observations, versions, composed):
    """Only reached after every individual exit code and diagnostic agreed."""
    counts = defaultdict(Counter)
    for row in rows:
        counts[row["upstream"], row["mode"], row["class"]][row["reason"].split(":")[0]] += 1
    expected = {(None, "M0", "F-ENCODE"): 3, (None, "M0", "F-CERT"): 4}
    if LEGACY_VERSION in versions:
        expected[LEGACY_VERSION, "baseline-metered", "F-GAS"] = 2
    sites = {}
    for version in versions:
        cases = [c for c in controls if c["upstream"] == version]
        debits = sum(len(c["debits"]) for c in cases)
        credits = sum(len(c["credits_and_queries"]) for c in cases)
        tables = sum(len(c["implicit_price_tables"]) for c in cases)
        sites[version] = {"programs": len(cases), "debits": debits, "credits_and_queries": credits,
                          "implicit_price_tables": tables}
        for mode in MODES:
            # Freeze the planned controls separately from measured results.
            # Derive variable targets from Sierra and the untouched metadata.
            plan = {"F-HINT": 5, "F-INSTANCE": 1, "F-AP": 3, "F-STACK": 1, FRAME: 1,
                    "F-GAS": debits + credits + 10, "F-BRANCH": 1, "F-RELOC": tables + 3,
                    "F-ENCODE": 1, "F-REFS": 1, "F-ENTRY": 1, "F-BIND": 7, "F-COST": 8,
                    "F-CERT": 12 if mode == "strict" else 10}
            require(set(plan) == CLASSES | {FRAME}, "missing class in the mutation plan")
            expected.update({(version, mode, k): n for k, n in plan.items()})
            withdrawals = [r for r in rows if r["mode"] == mode and r["upstream"] == version
                           and r["class"] == "F-GAS" and r["test"].startswith(("withdraw-", "historical-word-"))]
            require(len(withdrawals) == debits, f"{version}/{mode}: missing debit tests")
            if version == LEGACY_VERSION:
                exact = [r for r in rows if r["mode"] == mode and r["test"].startswith("historical-word-")]
                require(len(exact) == 45 and sum(r["class"] == "F-RELOC" for r in exact) == 7,
                        "expected all 45 historical edits, including seven table relocations")
    expected[(UPSTREAM_VERSION, COMPOSE_MODE, COMPOSE)] = check_composed(composed)
    if LEGACY_VERSION in versions:
        require({r["case"] for r in observations} == PRICED, "missing historical unclaimed case")
    else:
        require(not observations, "historical observations outside the legacy profile")
    actual = {key: sum(c.values()) for key, c in counts.items()}
    require(actual == expected, f"test counts differ from the plan: {set(actual.items()) ^ set(expected.items())}")
    scores = [{"upstream": version, "mode": mode, "class": cls, "applicable": expected[version, mode, cls],
               "exercised": sum(c.values()), "rejected": sum(c.values()), "diagnostics": dict(c)}
              for (version, mode, cls), c in counts.items()]
    return {
        "format": "hc-conform/registry-forgeries/v1",
        "measured": {"classes": scores, "controls": controls, "rejections": rows,
                     "sites": sites, "conditional_observations": observations},
        "inventory_only": {
            "historical_recipes": recipes,
            "other_suites": [dict(mode=m, suite=s, checker=c, classes=f, expected=d)
                             for m, s, c, f, d in OTHER_SUITES],
        },
        "limits": [
            "Class counts cover the declared mutations in this run only. A class is not all specializations.",
            "Withdrawals change CASM debits. Credits and queries change metadata against unchanged verifier costs.",
            "The two unpriced partial observations are excluded from the rejection totals.",
            "M0 generated mutants, other baseline recipes and optimizer certificates run in separate suites.",
            "Malformed JSON, duplicate keys and closed certificate schemas require independent parser tests.",
            "Local prices and builtin usage tables are verifier inputs. Agreement does not establish their authority.",
            "F-GAS-COMPOSE lowers one regular branch constant at a time in six 2.22.0 programs (loop_sum, hash_mix, boxed_enum_gas with a gas reserve, sn_storage and keccak_u256 under STARKNET-SYSCALL-GAS-HOST, and dict_felt under SEGMENT-ARENA-VALIDATED); an open receipt, exit 0, is the rejection.",
        ],
    }


def main():
    args = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "checker"):
        args.add_argument(name, type=Path)
    args.add_argument("--legacy", type=Path,
                      help="also replay the legacy 2.19.6 profile and its historical recipes (not a release check)")
    args.add_argument("--report", type=Path)
    options = args.parse_args()
    # The historical recipes belong to the legacy 2.19.6 corpus. The release
    # profile's withdrawals are all mutated below from fresh statement ranges.
    recipes, gas = inventory() if options.legacy else ({}, {})
    profiles = [(UPSTREAM_VERSION, options.oracle, CORPUS, PROFILE)]
    if options.legacy:
        profiles.insert(0, (LEGACY_VERSION, options.legacy, HISTORICAL, HISTORICAL))
    rows, controls, observations = [], [], []
    composed = {}
    with tempfile.TemporaryDirectory(prefix="hc-registry-forgeries-") as directory:
        work = Path(directory)
        precursor(options.checker, work, rows)
        for version, oracle, root, pins in profiles:
            manifest = {name: digest for digest, name in (s.split("  ", 1) for s in
                        (pins / "MANIFEST.sha256").read_text().splitlines())}
            names = {p.partition("/")[0] for p in manifest if p.endswith("/program.sierra.json")}
            require(names == {p.parent.name for p in root.glob("*/program.sierra.json")}
                    and set(gas) <= names and len(names) >= 100, f"{version}: incomplete program inventory")
            debits = credits = 0
            # Run every distinct obligation before the remaining word edits.
            focus = ["hash_mix", "poseidon_hash", "loop_sum", "generics_traits",
                     "circuit_modmul", "erc20_transfer", "sn_storage", "boxed_enum_gas", "keccak_u256", "dict_felt"]
            for name in focus + sorted(names.difference(focus)):
                t = Trial(oracle, options.checker, version, root, manifest, name, work, rows, controls)
                replay(t, gas.get(name), observations)
                debits += len(t.debits)
                credits += len(t.credits)
                if name in PRICED:
                    prices(t)
                if name == "hash_mix":
                    glue(t)
                    if version == UPSTREAM_VERSION:
                        # Runtime-priced: withdraw_gas_all with Pedersen and Poseidon tokens.
                        composed[name] = composition(t)
                elif name == "loop_sum":
                    wallet(t)
                    if version == UPSTREAM_VERSION:
                        composed[name] = composition(t)
                elif name == "boxed_enum_gas" and version == UPSTREAM_VERSION:
                    # Gas reserves: the ledger's second account (create, utilize).
                    composed[name] = composition(t)
                elif name == "sn_storage" and version == UPSTREAM_VERSION:
                    # Syscalls: the receipt is conditional on STARKNET-SYSCALL-GAS-HOST.
                    composed[name] = composition(t, host=True)
                elif name == "keccak_u256" and version == UPSTREAM_VERSION:
                    # u128_byte_reverse: four Bitwise records per invocation, and keccak_syscall.
                    composed[name] = composition(t, host=True)
                elif name == "dict_felt" and version == UPSTREAM_VERSION:
                    # Dictionaries: the deposit at an access, the allowance at an allocation and
                    # the squash's fixed cost. Conditional on SEGMENT-ARENA-VALIDATED.
                    composed[name] = composition(t, arena=True)
                elif name == "generics_traits":
                    local_frame(t)
                elif name == "circuit_modmul":
                    constants(t)
                elif name == "erc20_transfer":
                    # Different, individually accepted program artifact, same release.
                    t.reject("F-BIND", "foreign-casm", "OBL-GLUE-INSTANCE: code_size exceeds the bytecode",
                             casm=read(root / "hash_mix/program.casm.json"))
            print(f"Cairo {version}: {len(names)} programs, {debits} withdrawals and "
                  f"{credits} credits/queries checked in each metered mode", flush=True)
    report = summarize(rows, controls, recipes, observations, [version for version, *_ in profiles], composed)
    if options.report:
        options.report.parent.mkdir(parents=True, exist_ok=True)
        options.report.write_bytes(encode(report))
    print(f"registry forgeries ({', '.join(v for v, *_ in profiles)}): "
          f"{len(controls)} complete metered controls in both modes, "
          f"{len(rows)} expected rejections including M0 and metered baseline; "
          f"{len(observations)} historical unpriced observations recorded separately")


if __name__ == "__main__":
    main()
