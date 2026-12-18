"""Bind a native conformance row to the exact Lowered, Sierra and CASM artifacts.

The two independent checker receipts must bind one intermediate. Their
theorem assumptions remain distinct, including the typing premise for
composition and the external contracts for Sierra to CASM.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path

from _common import sha256_file


def require(condition, message):
    if not condition:
        raise ValueError(message)


def objects(path):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), f"{path}: duplicate field")
        return result

    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def refusal(source, mode):
    """The sole unavailable API in the native inventory, identified by its call site."""
    data = source.read_bytes()
    token = b"gas_reserve_create(amount)"
    require(mode == "unmetered" and source.parent.name == "boxed_enum_gas"
            and data.count(token) == 1, "unclassified gas refusal")
    start = data.index(token)
    end = start + len(token)
    return {"api": "gas_reserve_create", "native": "FE-SEM-1", "upstream": "E0006",
            "exit": 1, "source_bytes": [start, end],
            "line": data.count(b"\n", 0, start)+1,
            "column": len(data[:start].rsplit(b"\n", 1)[-1].decode())+1}


def bind_lir(work: Path, target, mode):
    """Return the actual emission maps after checking the producer's byte bindings."""
    lir, witness = work / "lir.json", work / "lir-cert.json"
    sierra = work / "native.json"
    doc, cert = objects(lir), objects(witness)
    for artifact, version in [(doc, "hc-lir/placed/v1"), (cert, "hc-cert/lir-sierra/v1")]:
        require(artifact["format"] == version and artifact["upstream"] == "cairo-lang-" + target
                and artifact["metered"] is (mode == "metered"), f"{work}: wrong LIR profile")
    require(cert["lir_sha256"] == sha256_file(lir) and cert["sierra_sha256"] == sha256_file(sierra),
            f"{work}: Lowered witness is not bound to these inputs")
    return doc, cert


def checked_lir(work, target, mode, sierra, digest):
    lir, cert = bind_lir(work, target, mode)
    require(len(lir["functions"]) == len(cert["functions"]) == len(sierra["funcs"]),
            f"{work}: mismatched function counts")
    path = work / "lir-receipt.json"
    verdict = objects(path)
    expected = {
        "format": "hc-check/lir-sierra/v1", "upstream": "cairo-lang-" + target,
        "metered": mode == "metered", "lir_sha256": cert["lir_sha256"], "sierra_sha256": digest,
        "certificate_sha256": sha256_file(work / "lir-cert.json"),
        "functions": len(lir["functions"]), "blocks": sum(len(f["blocks"]) for f in lir["functions"]),
        "statements": len(sierra["statements"]), "fragment": "linear-blocks-v1",
        "theorem": "HairyCairoChecker.LirSierra.backward",
        "composition": "HairyCairoChecker.LirSierra.check_sound_typed",
    }
    # Python equality would also accept 1 for true, and 1.0 for a count.
    require(json.dumps(verdict, sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"{work}: wrong Lowered receipt")
    return {"receipt": verdict, "receipt_sha256": sha256_file(path)}


def lowering(work: Path, target: str, mode: str):
    """Recompute field bindings, counts and both producers' raw output digests."""
    require(mode in ("metered", "unmetered"), "unknown native gas mode")
    files = {"sierra": "native.json", "casm": "local0.casm", "certificate": "local0.cert"}
    if mode == "metered":
        files.update(meta="meta.json", costs="costs.json")
    paths = {k: work / name for k, name in files.items()}
    digests = {k + "_sha256": sha256_file(p) for k, p in paths.items()}
    sizes = {k: p.stat().st_size for k, p in paths.items()}
    for kind in ("certificate", "meta", "costs"):
        if kind in paths:
            data = objects(paths[kind])
            require(data["upstream"] == "cairo-lang-" + target, f"{work}: wrong {kind} target")
            if kind != "certificate":
                require(data["sierra_sha256"] == digests["sierra_sha256"], f"{work}: stale {kind} digest")
    require(sha256_file(work / "local1.cert") == digests["certificate_sha256"],
            f"{work}: different producer certificates")
    if mode == "metered":
        for k in ("local0.meta", "local1.meta"):
            require(sha256_file(work / k) == digests["meta_sha256"], f"{work}: different {k}")
    receipt_path = work / "receipt.json"
    verdict = objects(receipt_path)
    scopes = verdict["proof_scopes"]
    require(isinstance(scopes, dict) and all(k and type(v) is int and v > 0 for k, v in scopes.items()),
            f"{work}: malformed proof scope")
    expected = {"format": "hc-check/sierra-casm/v1", "kernel": True, "mode": mode,
                "scope": "complete", "proof_scopes": scopes, **digests}
    require(verdict == expected and verdict["kernel"] is True, f"{work}: wrong lowering receipt")
    # Hash all three CASM serializations separately. Producer attribution is
    # ignored only in the structural comparison, never in a receipt.
    hashes, artifacts = {}, []
    for producer, filename in (("rust", "local0.casm"), ("haskell", "local1.casm"), ("oracle", "oracle.casm")):
        data = (work / filename).read_bytes()
        hashes[producer] = sha256(data).hexdigest()
        casm = json.loads(data)
        del casm["producer"]
        artifacts.append(casm)
    require(artifacts[0] == artifacts[1] == artifacts[2], f"{work}: differing CASM artifacts")
    joined = checked_lir(work, target, mode, objects(paths["sierra"]), verdict["sierra_sha256"])
    return {"mode": mode, "target": target, "lowering": verdict, "sizes": sizes,
            "receipt_sha256": sha256_file(receipt_path), "casm_sha256": hashes, "lir": joined}
