"""Audit the REQ-SND-6 source inventory and physical line counts in ADR 0046.

Run python3 -I tools/check_trusted_base.py [--record FILE | --compare FILE].
A release snapshot includes the hash and size of every reviewed file. Ordinary
runs enforce file membership and source integrity without rewriting evidence.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import trust_policy  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LIST = ROOT / "tools/trusted-sources.txt"
PROOFS = Path("spec/HairyCairoSpec/Refine/Libfuncs")
PACKAGES = ("spec", "checker")
POLICY = ROOT / "tools/trust-policy.json"
TRUST_DOC = ROOT / "docs/spec/02-trust-base.md"
ASSURANCE_DOC = ROOT / "docs/spec/18-independent-assurance.md"
LABELS = ROOT / "checker/HairyCairoChecker/Trust/Provenance.lean"
HOST_LABELS = ROOT / "checker/HairyCairoChecker/Trust/Host.lean"
# Where each family's labels and cited theorems live: (file, label def, Lean prefix, namespace),
# with the theorems' file last when it is not the labels' file.
LABEL_SOURCES = (
    (LABELS, "def _root_.HairyCairoSpec.Trust.Kind.contractId", "HairyCairoSpec.Trust.Kind.",
     "HairyCairoChecker.V1.Provenance"),
    (HOST_LABELS, "def HostId.label", "HairyCairoChecker.V1.Host.HostId.", "HairyCairoChecker.V1.Host"),
    (ROOT / "checker/HairyCairoChecker/SierraCasm/RcSound.lean", "def RangeContractId.label",
     "HairyCairoChecker.V1.RangeContractId.", "HairyCairoChecker.V1"),
    (ROOT / "checker/HairyCairoChecker/SierraCasm/OwnershipWrite.lean", "def AllocatorId.label",
     "HairyCairoChecker.V1.Write.AllocatorId.", "HairyCairoChecker.V1.Memory",
     ROOT / "checker/HairyCairoChecker/SierraCasm/OwnershipMemory.lean"),
    (ROOT / "checker/HairyCairoChecker/SierraCasm/OwnershipCallsMemory.lean", "def EntryContractId.label",
     "HairyCairoChecker.V1.Memory.EntryContractId.", "HairyCairoChecker.V1.Memory"),
    (ROOT / "checker/HairyCairoChecker/SierraCasm/Dictionaries.lean", "def ArenaContractId.label",
     "HairyCairoChecker.V1.Dictionaries.ArenaContractId.", "HairyCairoChecker.V1.Dictionaries"),
    (ROOT / "checker/HairyCairoChecker/Gas/Compose.lean", "def GasContractId.label",
     "HairyCairoChecker.Gas.Compose.GasContractId.", "HairyCairoChecker.Gas.Compose.Composed"),
)
CONTRACT_SCOPES = {"external_air", "external_rc96", "external_circuit", "external_system",
                   "external_random", "external_cheatcode", "external_arena", "external_dictionary",
                   "external_squash", "runtime_table", "runtime_return", "external_boxed_guarantee",
                   "deferred", "range_check", "allocation", "array ownership", "gas_metadata"}


def inventory():
    paths = set()
    for i, row in enumerate(LIST.read_text(encoding="utf-8").splitlines(), 1):
        if row.startswith("#") or not row.strip():
            continue
        folder, *modules = row.split()
        if not modules or not re.fullmatch(r"(?:spec|checker)(?:/[A-Za-z0-9]+)*", folder):
            raise ValueError(f"{LIST.name}:{i}: invalid list row")
        for name in modules:
            path = Path(folder) / (name + ".lean")
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name) or path in paths:
                raise ValueError(f"{LIST.name}:{i}: invalid or repeated module {name}")
            paths.add(path)
    return paths


def fail(error):
    raise error


def discover():
    """A new file must be reviewed before it can enter either column."""
    for package in PACKAGES:
        root = ROOT / package
        if root.is_symlink():
            raise ValueError(f"symlinked package {root}")
        for directory, subdirs, files in os.walk(root, onerror=fail):
            if Path(directory) == root and ".lake" in subdirs:
                subdirs.remove(".lake")
            for name in subdirs + files:
                path = Path(directory) / name
                if path.is_symlink():
                    raise ValueError(f"unexpected source tree symlink {path}")
                if name.endswith(".lean"):
                    if not path.is_file():
                        raise ValueError(f"non-file Lean source {path}")
                    yield path.relative_to(ROOT)


def measure():
    listed, actual = inventory(), set(discover())
    if listed != actual:
        raise ValueError(f"review required, unlisted {sorted(map(str, actual - listed))}, "
                         f"missing {sorted(map(str, listed - actual))}")
    groups = {key: {"files": 0, "lines": 0, "bytes": 0}
              for key in (*PACKAGES, "libfunc_proofs", "included", "all")}
    rows = []
    for path in sorted(actual):
        data = (ROOT / path).read_bytes()
        if not data.decode("utf-8").strip() or b"\r" in data:
            raise ValueError(f"{path} must be nonempty UTF-8 with LF line endings")
        lines = data.count(b"\n") + int(not data.endswith(b"\n"))
        exclude = path.parent == PROOFS
        category = "libfunc_proofs" if exclude else path.parts[0]
        for key in (category, "all") if exclude else (category, "all", "included"):
            groups[key]["files"] += 1
            groups[key]["lines"] += lines
            groups[key]["bytes"] += len(data)
        rows.append({"file": path.as_posix(), "category": category, "lines": lines,
                     "bytes": len(data), "sha256": sha256(data).hexdigest()})
    pins = {(ROOT / k / "lean-toolchain").read_text().strip() for k in PACKAGES}
    if len(pins) != 1 or not all(g["files"] for g in groups.values()):
        raise ValueError("different toolchains or empty measurement group")
    return {"format": "hc-trusted-source/v1", "requirement": "REQ-SND-6", "adr": "0046",
            "toolchain": pins.pop(), "limit": None, "totals": groups,
            "inventory_sha256": sha256(LIST.read_bytes()).hexdigest(), "files": rows}


def lean_labels():
    """The public ids exactly as Lean spells them, with the constructor's full
    name, the file of the cited theorems and its namespace."""
    labels = {}
    for path, marker, prefix, namespace, *theorems in LABEL_SOURCES:
        text = path.read_text(encoding="utf-8")
        start = text.index(marker)
        block = text[start:text.index("\n\n", start)]
        pairs = re.findall(r"\| \.(\w+) => \"([a-z0-9_.]+)\"", block)
        if not pairs or len({i for _, i in pairs}) != len(pairs):
            raise ValueError("unreadable or repeated contract labels")
        for ctor, ident in pairs:
            if ident in labels:
                raise ValueError(f"contract label {ident} is declared twice")
            labels[ident] = (prefix + ctor, *(theorems or [path]), namespace)
    return labels


def check_policy():
    """tools/trust-policy.json declares, and never enables, the opt-in contracts.

    The schema is validated by tools/trust_policy.py. Each contract module is
    pinned by hash, every id is a Lean label whose constructor, cited theorem
    and namespace match the entry, and every declared id, contract and theorem
    is named in tools/trusted-sources.txt and in the trust-base and assurance
    docs, so a new trusted assumption cannot enter silently."""
    policy = trust_policy.load(POLICY)
    modules = policy.get("modules")
    if not isinstance(modules, dict) or not modules:
        raise ValueError("trust policy names no contract module")
    for path, digest in modules.items():
        if sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"trusted contract module {path} changed; review it and the policy")
    labels = lean_labels()
    contracts = policy.get("contracts")
    ids = [c.get("id") for c in contracts]
    if not contracts or len(set(ids)) != len(ids):
        raise ValueError("trust policy declares no contract or repeats an id")
    if set(ids) != set(labels):
        raise ValueError(f"policy ids {sorted(map(str, ids))} differ from Lean labels {sorted(labels)}")
    listed = LIST.read_text(encoding="utf-8")
    docs = {path: path.read_text(encoding="utf-8") for path in (TRUST_DOC, ASSURANCE_DOC)}
    doc = docs[TRUST_DOC]
    section = doc[doc.index("## 2.4"):doc.index("## 2.5")]
    for c in contracts:
        ident = c["id"]
        if c.get("module") not in modules or not c.get("scopes") or not c.get("premises"):
            raise ValueError(f"trust policy entry {ident} lacks a pinned module, scopes or premises")
        lean, source, expected_namespace = labels[ident]
        if c.get("lean") != lean:
            raise ValueError(f"{ident}: Lean constructor or module differs from the labels")
        if not set(c["scopes"]) <= CONTRACT_SCOPES:
            raise ValueError(f"{ident}: invalid scopes")
        theorem = c.get("theorem", "")
        namespace, _, short = theorem.rpartition(".")
        if not re.search(rf"^theorem {re.escape(short)}\b", source.read_text(encoding="utf-8"), re.M) \
                or namespace != expected_namespace:
            raise ValueError(f"{ident}: cited theorem {theorem} not found")
        for other in c.get("companions", ()):
            if not set(other["scopes"]) <= CONTRACT_SCOPES:
                raise ValueError(f"{ident}: invalid companion scopes")
            sources = (source, ROOT / "checker/HairyCairoChecker/SierraCasm/RcSound.lean")
            for name, path in zip((other["agreement"], other["theorem"]), sources, strict=True):
                if not re.search(rf"^theorem {re.escape(name.rpartition('.')[2])}\b", path.read_text(encoding="utf-8"),
                                 re.M):
                    raise ValueError(f"{ident}: cited companion theorem {name} not found")
            for text, where in [(listed, LIST), (doc, TRUST_DOC)]:
                if not all(".".join(other[key].rsplit(".", 2)[-1:]) in text for key in ("contract", "agreement")):
                    raise ValueError(f"{where.name} does not name the companion premise of {ident}")
        if not re.search(rf"^\| `{re.escape(ident)}` \|", section, re.M):
            raise ValueError(f"{ident}: missing row in docs/spec/02-trust-base.md section 2.4")
        short_contract = c["contract"].rsplit(".", 2)[-2:]
        for text, where in [(listed, LIST), *[(t, p) for p, t in docs.items()]]:
            if f"`{ident}`" not in text and ident not in text:
                raise ValueError(f"{where.name} does not name trusted contract {ident}")
            if ".".join(short_contract) not in text:
                raise ValueError(f"{where.name} does not name {c['contract']}")
    # A model premise implies exactly the AIR ids `contracts_of_valid` covers:
    # its conclusion is `Contracts`, which quantifies over every `Kind`
    # (checked against the kernel by tools/axiom_audit.lean), so `implies`
    # must equal the Kind labels.
    kind_ids = {i for i, (_, source, _) in labels.items() if source == LABELS}
    for name, m in policy.get("models", {}).items():
        if m["module"] not in modules:
            raise ValueError(f"{name}: model module {m['module']} is not a pinned contract module")
        if set(m["implies"]) != kind_ids:
            raise ValueError(f"{name}: implies {sorted(m['implies'])} differs from the Kind labels {sorted(kind_ids)}")
        for field, path in (("theorem", "spec/HairyCairoSpec/Trust/Qualify.lean"),
                            ("checker", "checker/HairyCairoChecker/Trust/Qualify.lean")):
            short = m[field].rpartition(".")[2]
            if not re.search(rf"^theorem {re.escape(short)}\b", (ROOT / path).read_text(encoding="utf-8"), re.M):
                raise ValueError(f"{name}: cited {field} {m[field]} not found in {path}")
        if not re.search(rf"^\| `{re.escape(name)}` \|", section, re.M):
            raise ValueError(f"{name}: missing row in docs/spec/02-trust-base.md section 2.4")
    print(f"trust policy: {len(ids)} opt-in contracts declared, none enabled; "
          f"{sum(c['route'] == 'test-only' for c in contracts)} test-only, never counted for production; "
          f"caller requirements: {', '.join(sorted(trust_policy.caller_requirements(policy))) or 'none'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    snapshots = parser.add_mutually_exclusive_group()
    snapshots.add_argument("--record", type=Path)
    snapshots.add_argument("--compare", type=Path)
    options = parser.parse_args()
    check_policy()
    measurement = measure()
    for key, counts in measurement["totals"].items():
        print(f"{key} {counts['files']} files, {counts['lines']} physical lines, {counts['bytes']} bytes")
    output = (json.dumps(measurement, sort_keys=True, indent=2) + "\n").encode("utf-8")
    if options.compare and options.compare.read_bytes() != output:
        raise ValueError("source snapshot changed; review source changes before refreshing it")
    if options.record:
        options.record.parent.mkdir(parents=True, exist_ok=True)
        options.record.write_bytes(output)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
