"""Real OpenZeppelin Falcon account fixtures. Read only the pinned public test vectors."""

from __future__ import annotations

from hashlib import sha256
import re

from falcon_reference import check_vector
from workloads import step

VALID = hex(int.from_bytes(b"VALID", "big"))
PINS = {
    "preset": "378beccd8d0a03df2577714fff5c4b4d8f38b9f853fdbd76d354b5fe4f2c6d92",
    "blake": "317fbe2eeead09d4374576ac8ff8a88a6da4771e87a797de74204e46b116cdcd",
    "shake": "e3320ea5afd644b2cfb89e9c075479b3cf03e8ab86ea2d0e888961e1ee1891fd",
    "poseidon": "3ab9ae4d18b6793197d1f9c25505d233a5f4fadd0101528d3bbe09b083bbe2cd",
}


INTEGRATION = {
    "rotation": ("fd0a11ca8220a9d9587774dd6d92630b3dd3cb668c62f40196b21115d3fb9bef",
                 "new_public_key", ("accept_ownership", "second_accept_ownership", "outside_execution")),
    "migration": ("8962680c31f66b53e3581a37a0c3349529051aaccfcad4d56f90602c4def2194",
                  "public_key", ("accept_ownership", "transaction")),
}


def read_fixture(src, digest):
    raw = src.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"fixture changed in {src}")
    text = raw.decode()

    def body(name):
        return text.split(f"pub fn {name}()", 1)[1].split("{", 1)[1].split("}", 1)[0].strip()

    def array(name):
        return re.findall(r"\b0x[0-9a-fA-F]+\b", body(name))

    return body, array


def vector(root, variant):
    if variant == "preset":
        src = root / "OpenZeppelin__cairo-contracts/packages/test_common/src/falcon_512/fixture.cairo"
    else:
        src = root / "OpenZeppelin__cairo-pq-verifiers/crates/falcon_512/src/fixtures" / f"{variant}.cairo"
    body, array = read_fixture(src, PINS[variant])
    key, signature = array("public_key"), array("signature")
    msg = int(body("msg"))
    if len(key) != 29 or len(signature) != 60 or msg != int.from_bytes(b"BENCH_MSG", "big"):
        raise ValueError(f"unexpected vector layout in {src}")
    return key, signature, msg


def calls(vec, direct, target):
    key, signature, msg = vec
    sig = signature[:31] if direct else signature

    def tx(name, data, *, outcome=None, case="valid", **kwargs):
        return step(name, data, [VALID] if outcome is None else outcome, case=case, caller=0,
                    transaction_hash=str(msg), signature=sig, **kwargs)

    trace = [step("constructor", [len(key), *key], [], caller=0, case="initialize")]
    if target == "bench":
        return trace + [tx("validate", [])]
    trace.append(tx("__validate__", [0]))
    if target == "preset":
        trace += [tx("__validate_declare__", [0]), tx("__validate_deploy__", [0, 0, len(key), *key])]
    for label, message, data, result in [
        ("valid", msg, sig, VALID),
        ("different-message", msg + 1, sig, 0),
        ("short", msg, sig[:-1], 0),
        ("long", msg, [*sig, 0], 0),
        ("oversized-salt", msg, [*sig[:29], hex(1 << 160), *sig[30:]], 0),
    ]:
        trace.append(step("is_valid_signature", [str(message), len(data), *data], [result], case=label))
    if not direct:
        # The supplied polynomial product must be checked, even with a valid message and key.
        data = [*sig[:-1], hex(int(sig[-1], 16) ^ 1)]
        trace.append(step("is_valid_signature", [str(msg), len(data), *data], [0], case="changed-hint"))
    reason = b"Falcon512: invalid signature" if target == "preset" else b"Account: invalid signature"
    trace.append(step("__validate__", [0], [hex(int.from_bytes(reason, "big"))], caller=0, status="panic",
                      transaction_hash=str(msg + 1), signature=sig, case="different-message"))
    return trace


def integration_vectors(root):
    yield "benchmark", vector(root, "preset")
    for source, (digest, pk, cases) in INTEGRATION.items():
        src = root / "OpenZeppelin__cairo-contracts/packages/test_common/src/falcon_512" / f"{source}_fixture.cairo"
        body, array = read_fixture(src, digest)
        key = array(pk)
        for name in cases:
            sig = array(name + "_signature")
            msg = int(body(name + "_hash"), 0)
            if len(key) != 29 or len(sig) != 60:
                raise ValueError(f"unexpected {source} fixture layout")
            yield source + "-" + name.replace("_", "-"), (key, sig, msg)


def rotation_workloads(ecosystem):
    """Exercise storage and account validation under the fixed test address in the public fixture."""
    root = ecosystem / "src"
    fixture = root / "OpenZeppelin__cairo-contracts/packages/test_common/src/falcon_512/rotation_fixture.cairo"
    body, array = read_fixture(fixture, INTEGRATION["rotation"][0])
    if body("account_address") != "'FALCON_ACCOUNT'.try_into().unwrap()":
        raise ValueError("unexpected public rotation test address")
    address = hex(int.from_bytes(b"FALCON_ACCOUNT", "big"))
    current, sig0, msg0 = vector(root, "preset")
    new = array("new_public_key")
    msg1, msg2 = [int(body(n + "accept_ownership_hash"), 0) for n in ("", "second_")]
    sig1, sig2 = [array(n + "accept_ownership_signature") for n in ("", "second_")]
    checks = {tag: check_vector(msg, pk, sig) for tag, msg, pk, sig in (
        ("initial", msg0, current, sig0), ("next-owner", msg1, new, sig1), ("same-owner", msg2, new, sig2))}
    results = {}
    for direct in (False, True):
        size = 31 if direct else 60
        tag = "direct" if direct else "hint"
        first, second = sig1[:size], sig2[:size]

        def rotate(key, signature, label, *, reason=None, caller=address):
            failure = [] if reason is None else [hex(int.from_bytes(("Falcon512: " + reason).encode(), "big"))]
            return step("set_public_key", [len(key), *key, len(signature), *signature], failure,
                        case=label, caller=caller, status="success" if reason is None else "panic")

        def validate(msg, sig, case):
            return step("__validate__", [0], [VALID], caller=0, case=case,
                        transaction_hash=str(msg), signature=sig[:size])

        trace = [
            step("constructor", [len(current), *current], [], caller=0, case="initialize"),
            step("get_public_key", [], [len(current), *current], case="initial-key"),
            validate(msg0, sig0, "initial-owner"),
            rotate(new, first, "caller-guard", reason="unauthorized", caller=0),
            rotate([0] * 29, first, "zero-key", reason="invalid public key"),
            rotate(new[:-1], first, "short-key", reason="invalid public key"),
            rotate(new, first[:-1], "short-signature", reason="invalid signature"),
            step("get_public_key", [], [len(current), *current], case="retained-key"),
            rotate(new, first, "rotate"),
            step("get_public_key", [], [len(new), *new], case="new-key"),
            validate(msg1, sig1, "new-owner"),
            rotate(new, second, "same-key"),
            step("get_public_key", [], [len(new), *new], case="same-key-stored"),
            validate(msg2, sig2, "same-owner"),
        ]
        variant, name = ("_direct", "Direct") if direct else ("", "")
        module = f"openzeppelin_presets::falcon_512_shake{variant}_account::Falcon512Shake{name}AccountUpgradeable"
        results["preset-shake-" + tag] = module, [dict(c, address=address) for c in trace]
    return results, {"fixture_sha256": {"preset": PINS["preset"], "rotation": INTEGRATION["rotation"][0]},
                     "shake": checks}


def vector_workloads(ecosystem):
    """Use a fresh contract address per public example, without actual migrations."""
    vectors = list(integration_vectors(ecosystem / "src"))
    if len({v[2] for _, v in vectors}) != 6 or len({tuple(v[0]) for _, v in vectors}) != 3:
        raise ValueError("expected six distinct SHAKE messages under three keys")
    refs = {k: check_vector(msg, pk, sig) for k, (pk, sig, msg) in vectors}
    reference = {"fixture_sha256": {"preset": PINS["preset"], **{k: v[0] for k, v in INTEGRATION.items()}},
                 "shake": refs}
    result = {}
    for direct in [False, True]:
        name = "preset-shake-" + ("direct" if direct else "hint")
        suffix = "_direct" if direct else ""
        contract = "Falcon512Shake" + ("Direct" if direct else "") + "AccountUpgradeable"
        module = f"openzeppelin_presets::falcon_512_shake{suffix}_account::{contract}"
        trace = []
        for i, (tag, vec) in enumerate(vectors):
            for call in calls(vec, direct, "preset"):
                trace.append(dict(call, vector=tag, address=12345 + i))
        result[name] = module, trace
    return result, reference


def workloads(ecosystem):
    vectors = {k: vector(ecosystem / "src", k) for k in PINS}
    if vectors["preset"] != vectors["shake"]:
        raise ValueError("SHAKE comparison requires the same public vector")
    key, signature, message = vectors["preset"]
    reference = {"fixture_sha256": PINS, "shake": check_vector(message, key, signature)}
    result = {}
    for variant, direct in (("shake", False), ("shake", True), ("blake", False),
                            ("blake", True), ("poseidon", False)):
        tag = "" if variant == "blake" else "_" + variant
        if direct:
            tag += "_direct"
        contract = f"Falcon512{tag.title().replace('_', '')}Account"
        name = variant + ("-direct" if direct else "-hint")
        if variant == "shake":
            module = f"openzeppelin_presets::falcon_512{tag}_account::{contract}Upgradeable"
            result["preset-" + name] = module, calls(vectors["preset"], direct, "preset")
        for group, module in [
            ("account", f"pq_accounts::accounts::falcon_512{tag}::{contract}"),
            ("bench", f"pqbench_targets::falcon_512::{contract}"),
        ]:
            result[group + "-" + name] = module, calls(vectors[variant], direct, group)
    return result, reference
