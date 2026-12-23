"""Validate the opt-in contract policy and compute the release views.

tools/trust-policy.json (hc-trust-policy/v2) declares every external
contract a release row may depend on and enables none of them. Each id
records how it is qualified (issue #44). `roots` names every premise, and the
functions that read a premise's inputs from an artifact. `modules` pins by hash
every module the meaning of a root depends on:

  route       none | proved-reduction | air-derived | runtime-checked |
              audited | test-only | caller-requirement
  production  false for a contract that only a test host satisfies
              (test-only) and for an obligation on whoever calls the entry
              (caller-requirement), which no program or runtime can meet
  reduces_to  ids of the contracts or models this one follows from
              (a proved-reduction id qualifies only if every one of
              these is itself qualified)
  evidence    [{repo, rev, file, sha256, theorem | check}] pins
  audit       {status: not-performed | performed, os_rev}

The gate prints four views (`VIEWS`). Only `off` is the default and only
it decides the default exit status:

  off         no contract counts
  qualified   (checked on the tested runs, not proved for all runs)
              production ids whose route qualifies, whose every evidence
              pin validates, and, for runtime-checked ids, whose blocking
              runtime report shows zero failures and no unexplained skips.
              The evidence is per program: a listed statement may lie in a
              branch or function that the checked run never entered
  production  every production id
  test-host   every declared id, including test-only hosts and caller
              requirements

A caller requirement is in none of the first three views. The gate lists the
rows that rest on it, and counts them only when --assume names its id.

The optional top-level `models` table declares premises about a whole run
that imply contracts (`model.builtin_segments`: the restated cairo-vm-lean
builtin rules, HairyCairoSpec.Trust.ModelValid). A model has the fields
MODEL_FIELDS; `implies` lists exactly the contract ids whose `reduces_to`
names it. A model is qualified like a contract (route, pins, runtime
report under its own id).

An external repo pin is verifiable only where the repo is available: its
`repos` entry gives a `local` path relative to the root, or an `env`
variable holding an absolute path to a checkout.

A broken or unverifiable pin makes an id unqualified; it never makes the
gate pass. A missing or unbound runtime report leaves `qualified` equal to
`off`. Run python3 -I tools/trust_policy.py to validate the policy.
"""

from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
POLICY = ROOT / "tools/trust-policy.json"
FORMAT = "hc-trust-policy/v2"
QUALIFICATION_FORMAT = "hc-contract-qualification/v1"
ROUTES = ("none", "proved-reduction", "air-derived", "runtime-checked", "audited", "test-only",
          "caller-requirement")
# Routes of the ids that are not production contracts.
CALLER = "caller-requirement"
NOT_PRODUCTION = frozenset({"test-only", CALLER})
# Routes that may place a production id in the qualified view.
QUALIFYING = frozenset({"proved-reduction", "air-derived", "runtime-checked", "audited"})
AUDIT_STATUS = ("not-performed", "performed")
VIEWS = ("off", "qualified", "production", "test-host")
CONTRACT_FIELDS = {"id", "family", "lean", "contract", "module", "theorem", "scopes", "premises",
                   "route", "production", "reduces_to", "evidence", "audit"}
# aliases: receipt names of a contract whose rows other receipt fields carry.
# requires: ids a contract never counts without.
# status: what kind of run the contract is assumed for, when no proof enforces it.
# assumes: one line per clause of the premise, printed whenever the id is on
# (tools/check_trust_policy.lean compares the lines with the clauses).
# companions: other scopes the same id closes from another statement of the same
# premise, only together with other ids. `scopes` never lists them, so a contract
# row cannot cite the id for them.
OPTIONAL_FIELDS = {"aliases", "requires", "status", "assumes", "companions"}
COMPANION_FIELDS = {"scopes", "requires", "contract", "theorem", "agreement"}
EVIDENCE_FIELDS = {"repo", "rev", "file", "sha256"}
MODEL_FIELDS = {"lean", "module", "theorem", "checker", "implies", "route", "evidence"}
SELF = "hairy-cairo"
# Contracts whose statement no host model gives content to: one opaque
# transcript or relation satisfies them. A clean runtime report says little,
# so no route may ever qualify them.
NOT_MODELLED = frozenset({"starknet_os.syscall_io", "host.cheatcode"})
HEX64 = re.compile(r"[0-9a-f]{64}")


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def validate(policy):
    """Schema of the whole policy. Raises ValueError on the first defect."""
    ensure(isinstance(policy, dict) and policy.get("format") == FORMAT, f"trust policy must be {FORMAT}")
    ensure(policy.get("enabled") == [], "the trust policy must declare contracts without enabling any")
    ensure(isinstance(policy.get("repos"), dict), "trust policy needs a repos table")
    contracts = policy.get("contracts")
    ensure(isinstance(contracts, list) and contracts, "trust policy declares no contracts")
    ids = [c.get("id") if isinstance(c, dict) else None for c in contracts]
    ensure(all(isinstance(i, str) for i in ids) and len(set(ids)) == len(ids), "repeated or missing contract id")
    for c in contracts:
        ident = c["id"]
        fields = set(c) - OPTIONAL_FIELDS
        ensure(fields == CONTRACT_FIELDS, f"{ident}: fields {sorted(fields ^ CONTRACT_FIELDS)} differ")
        for key in ("scopes", "premises", *((OPTIONAL_FIELDS - {"status", "companions"}) & set(c))):
            ensure(isinstance(c[key], list) and c[key] and all(isinstance(x, str) and x for x in c[key]),
                   f"{ident}: {key} must be a nonempty list of strings")
        ensure(isinstance(c.get("status", "-"), str) and c.get("status", "-"), f"{ident}: status must be a string")
        if "companions" in c:
            ensure(isinstance(c["companions"], list) and c["companions"], f"{ident}: companions must be a nonempty list")
            for x in c["companions"]:
                ensure(isinstance(x, dict) and set(x) == COMPANION_FIELDS
                       and all(isinstance(x[k], str) and x[k] for k in ("contract", "theorem", "agreement"))
                       and all(isinstance(x[k], list) and x[k] and all(isinstance(y, str) for y in x[k])
                               for k in ("scopes", "requires")), f"{ident}: malformed companion")
                ensure(not set(x["scopes"]) & set(c["scopes"]), f"{ident}: a companion repeats a scope")
                ensure(set(x["requires"]) <= set(ids) - {ident}, f"{ident}: a companion requires other declared ids")
        ensure(c["route"] in ROUTES, f"{ident}: unknown route {c['route']!r}")
        ensure(type(c["production"]) is bool, f"{ident}: production must be a boolean")
        # A test-only host or a caller requirement is never production, and nothing else is not.
        ensure((c["route"] in NOT_PRODUCTION) == (not c["production"]),
               f"{ident}: route test-only or {CALLER} exactly when production is false")
        ensure(ident not in NOT_MODELLED or c["route"] not in QUALIFYING,
               f"{ident}: has no host model, so no route may qualify it")
        ensure(isinstance(c["reduces_to"], list) and all(isinstance(x, str) and x != ident for x in c["reduces_to"]),
               f"{ident}: reduces_to must list other ids")
        validate_evidence(policy, ident, c["evidence"])
        audit = c["audit"]
        ensure(isinstance(audit, dict) and set(audit) == {"status", "os_rev"} and audit["status"] in AUDIT_STATUS,
               f"{ident}: audit must be {{status, os_rev}}")
        ensure((audit["status"] == "performed") == isinstance(audit["os_rev"], str),
               f"{ident}: a performed audit pins os_rev, and only a performed audit does")
        ensure(c["route"] != "audited" or audit["status"] == "performed",
               f"{ident}: route audited requires a performed audit")
    models = policy.get("models", {})
    ensure(isinstance(models, dict), "models must be a table")
    for name, m in models.items():
        ensure(name not in ids, f"{name}: a model id must differ from every contract id")
        ensure(isinstance(m, dict) and set(m) == MODEL_FIELDS, f"{name}: model fields differ from {sorted(MODEL_FIELDS)}")
        ensure(m["route"] in ROUTES and m["route"] not in NOT_PRODUCTION | {"audited"}, f"{name}: invalid model route")
        ensure(all(isinstance(m[k], str) and m[k] for k in ("lean", "module", "theorem", "checker")),
               f"{name}: lean, module, theorem and checker must be names")
        ensure(isinstance(m["implies"], list) and m["implies"] and set(m["implies"]) <= set(ids)
               and len(set(m["implies"])) == len(m["implies"]), f"{name}: implies must list declared contract ids")
        validate_evidence(policy, name, m["evidence"])
    # Every premise is a root: tools/check_trust_policy.lean derives the module pins from the roots.
    roots = policy.get("roots")
    ensure(isinstance(roots, list) and all(isinstance(r, str) and r for r in roots) and len(set(roots)) == len(roots),
           "roots must list distinct Lean names")
    premises = ({c["contract"] for c in contracts} | {m["lean"] for m in models.values()}
                | {x["contract"] for c in contracts for x in c.get("companions", ())})
    ensure(premises <= set(roots), f"roots omit the premises {sorted(premises - set(roots))}")
    for c in contracts:
        unknown = set(c["reduces_to"]) - set(ids) - set(models)
        ensure(not unknown, f"{c['id']}: reduces_to names undeclared {sorted(unknown)}")
        ensure(set(c.get("requires", ())) <= set(ids) - {c["id"]}, f"{c['id']}: requires must name other declared ids")
        ensure(c["route"] != "proved-reduction" or c["reduces_to"], f"{c['id']}: a proved reduction names its premise")
    for name, m in models.items():
        reducing = {c["id"] for c in contracts if name in c["reduces_to"]}
        ensure(reducing == set(m["implies"]), f"{name}: implies {sorted(m['implies'])} differs from the ids "
                                              f"reducing to it {sorted(reducing)}")
    return policy


def validate_evidence(policy, ident, evidence):
    ensure(isinstance(evidence, list), f"{ident}: evidence must be a list")
    for e in evidence:
        ensure(isinstance(e, dict) and EVIDENCE_FIELDS <= set(e)
               and len(set(e) - EVIDENCE_FIELDS) == 1 and (set(e) - EVIDENCE_FIELDS) <= {"theorem", "check"}
               and all(isinstance(v, str) and v for v in e.values()),
               f"{ident}: evidence entries need repo, rev, file, sha256 and one theorem or check")
        ensure(HEX64.fullmatch(e["sha256"]) is not None, f"{ident}: evidence sha256 must be 64 hex digits")
        ensure(e["repo"] == SELF or e["repo"] in policy["repos"], f"{ident}: unknown evidence repo {e['repo']}")


def load(path=POLICY):
    return validate(json.loads(Path(path).read_text(encoding="utf-8")))


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def evidence_path(policy, entry, root=ROOT):
    """The local file an evidence pin names, or None if it is not available."""
    if entry["repo"] == SELF:
        base = root
    else:
        repo = policy["repos"][entry["repo"]]
        local, env = repo.get("local"), repo.get("env")
        if isinstance(local, str):
            base = root / local
        elif isinstance(env, str) and os.environ.get(env, "").startswith("/"):
            base = Path(os.environ[env])
        else:
            return None
    path = (base / entry["file"]).resolve()
    if not path.is_file() or base.resolve() not in path.parents:
        return None
    return path


def pin_ok(policy, entry, root=ROOT):
    """A pin validates when the file is available, its sha256 matches and,
    for a theorem, the file declares it."""
    path = evidence_path(policy, entry, root)
    if path is None or digest(path) != entry["sha256"]:
        return False
    if "theorem" in entry:
        short = entry["theorem"].rpartition(".")[2]
        return re.search(rf"^\s*(private\s+)?theorem {re.escape(short)}\b", path.read_text(encoding="utf-8"),
                         re.M) is not None
    return True


def runtime_ok(ident, qualification):
    """Every 2.22.0 program using the id was checked with zero failures and no
    unexplained skips. A missing report qualifies nothing."""
    if not qualification:
        return False
    row = qualification.get("contracts", {}).get(ident)
    return (isinstance(row, dict) and type(row.get("programs")) is int and row["programs"] > 0
            and row.get("passed") == row["programs"] and row.get("failed") == 0
            and row.get("unexplained_skips") == 0)


def load_qualification(path, coverage_digest):
    """The blocking runtime report, if present and bound to this coverage
    file. Returns (report or None, failures). Failures always block."""
    if path is None or not Path(path).is_file():
        return None, []
    report = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(report, dict) or report.get("format") != QUALIFICATION_FORMAT \
            or report.get("coverage_sha256") != coverage_digest:
        return None, []
    failures = []
    for ident, row in sorted(report.get("contracts", {}).items()):
        if not isinstance(row, dict) or row.get("failed") != 0:
            failures.append(f"contract qualification: runtime check of {ident} failed "
                            f"({row.get('failed') if isinstance(row, dict) else 'malformed'})")
    return report, failures


def own_evidence_ok(policy, ident, entry, qualification, root):
    """The id's own route, pins and (for runtime-checked) report qualify it."""
    if entry["route"] not in QUALIFYING or not entry["evidence"]:
        return False
    if not all(pin_ok(policy, e, root) for e in entry["evidence"]):
        return False
    return entry["route"] != "runtime-checked" or runtime_ok(ident, qualification)


def qualified_models(policy, qualification=None, root=ROOT):
    return frozenset(name for name, m in policy.get("models", {}).items()
                     if own_evidence_ok(policy, name, m, qualification, root))


def qualified(policy, qualification=None, root=ROOT):
    """Production ids that the evidence actually qualifies. A proved reduction
    counts only when every premise it reduces to is itself qualified, and, for
    a runtime-checked model, when the id has its own clean report row."""
    models = qualified_models(policy, qualification, root)
    chosen = set()
    changed = True
    while changed:
        changed = False
        for c in policy["contracts"]:
            if c["id"] in chosen or not c["production"] or c["id"] in NOT_MODELLED:
                continue
            if not own_evidence_ok(policy, c["id"], c, qualification, root):
                continue
            # A model checked at run time covers an id only through runs that
            # reach that id's builtin, which the report records per id.
            if c["route"] == "proved-reduction" and any(
                    policy["models"][m]["route"] == "runtime-checked" and not runtime_ok(c["id"], qualification)
                    for m in c["reduces_to"] if m in policy.get("models", {})):
                continue
            if c["route"] == "proved-reduction" and not (
                    c["reduces_to"] and all(r in models or r in chosen for r in c["reduces_to"])):
                continue
            chosen.add(c["id"])
            changed = True
    return frozenset(chosen)


def views(policy, qualification=None, root=ROOT):
    """The contract sets of the four release views, in VIEWS order."""
    every = frozenset(c["id"] for c in policy["contracts"])
    production = frozenset(c["id"] for c in policy["contracts"] if c["production"])
    return {"off": frozenset(), "qualified": qualified(policy, qualification, root),
            "production": production, "test-host": every}


def production_ids(policy):
    return frozenset(c["id"] for c in policy["contracts"] if c["production"])


def caller_requirements(policy):
    """The ids that whoever calls the entry must meet. Not contracts of any production view."""
    return frozenset(c["id"] for c in policy["contracts"] if c["route"] == CALLER)


def main():
    policy = load()
    view = views(policy)
    routes = {}
    for c in policy["contracts"]:
        routes.setdefault(c["route"], []).append(c["id"])
    for route in ROUTES:
        if route in routes:
            print(f"{route}: {', '.join(sorted(routes[route]))}")
    for name, m in sorted(policy.get("models", {}).items()):
        print(f"model {name} ({m['route']}): implies {', '.join(m['implies'])}")
    print("views: " + ", ".join(f"{name} {len(view[name])}" for name in VIEWS))
    print(f"trust policy {FORMAT}: {len(policy['contracts'])} contracts, none enabled")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, ValueError, OSError) as exc:
        sys.exit(f"invalid trust policy ({exc})")
