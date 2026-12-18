"""Check the program and result that the official verifier actually authenticated."""

from hashlib import sha256
import json
from pathlib import Path

PRIME = 2**251 + 17 * 2**192 + 1
BASE = "4febd104be00159e8cab001f6492aaf824feb7e32216911f6bfe1979aa1faea4"
PREVIOUS = "366c12c942d267940e3b85376873fc3624684be4416d98c244ddcfc25ce1af63"
TOPOLOGY = "763e2ad61cd1d0824c240b8af481efb23b01c327058ae9131ee868ab8f1a5361"
PROFILE = "4fc5522aa836070fb79c5667850e74c2765d4e7aeef9dc1b8e85fcb47b6d1317"


def prepare_profile(root: Path, output: Path) -> Path:
    """Match the manifest to the topology pin compiled into the specified Stwo checkout.

    98a1d626 moved the generator and updated the Zig pin. The installed JSON
    still names the digest from before that move. Bind the new file only if
    it reproduces the old digest on reversal of the generator metadata change.
    Preserve the checkout and installed product.
    """
    source = root / "vectors/cairo/official"
    manifest = (source / "all_opcodes.params.json").read_bytes()
    pin = (root / "src/frontends/cairo/witness/feed_topology.zig").read_text()
    if (sha256(manifest).hexdigest() != BASE or
            f'pub const expected_sha256 = "{TOPOLOGY}";' not in pin):
        raise ValueError("unrecognized Stwo profile or compiled topology pin")
    topology = (source / "witness_feed_topology_v1.json").read_bytes()
    generator = "scripts/cairo/generate_cairo_witness_topology.py"
    current = sha256((root / generator).read_bytes()).hexdigest()
    prior = topology.replace(generator.encode(), b"scripts/generate_cairo_witness_topology.py")
    prior = prior.replace(current.encode(), b"5530c7d57d5c858e6eb8b5300ece64c8e431190ab59f23483ad1478d7f70615b")
    if sha256(prior).hexdigest() != PREVIOUS or sha256(topology).hexdigest() != TOPOLOGY:
        raise ValueError("unexpected witness topology changes")
    checked = manifest.replace(PREVIOUS.encode(), TOPOLOGY.encode())
    if sha256(checked).hexdigest() != PROFILE:
        raise ValueError("profile differs from the reviewed manifest")
    dest = output / "official"
    dest.mkdir(parents=True, exist_ok=False)
    for ref in json.loads(checked)["assets"].values():
        asset = (source / ref["path"]).read_bytes()
        if sha256(asset).hexdigest() != ref["sha256"]:
            raise ValueError("asset digest mismatch")
        (dest / ref["path"]).write_bytes(asset)
    # The authenticated AIR template index references these by relative name.
    for path in source.glob("*.air_programs_v1.bin"):
        (dest / path.name).write_bytes(path.read_bytes())
    target = dest / "all_opcodes.params.json"
    target.write_bytes(checked)
    return target


def decode(item):
    _, limbs = item
    if len(limbs) != 8 or any(type(x) is not int or not 0 <= x < 2**32 for x in limbs):
        raise ValueError("invalid public memory word")
    result = sum(limb << (32 * n) for n, limb in enumerate(limbs))
    if result >= PRIME:
        raise ValueError("noncanonical public memory word")
    return result


def check_public(proof, executable, expected):
    """A valid proof of a different program is not evidence for this sample."""
    public = proof["claim"]["public_data"]
    memory = public["public_memory"]
    code = [int(n, 0) % PRIME for n in executable["program"]["bytecode"]]
    ap = len(code) + 3
    end = public["final_state"]
    if (public["initial_state"] != {"pc": 1, "ap": ap, "fp": ap}
            or end["pc"] != 5 or end["fp"] != ap
            or [decode(entry) for entry in memory["program"]] != code):
        raise ValueError("the proof is for a different program or entry")
    segment = memory["public_segments"]["output"]
    if (segment["stop_ptr"]["value"] != segment["start_ptr"]["value"] + 1
            or [decode(entry) for entry in memory["output"]] != [int(expected)]):
        raise ValueError("the proof exposes a different public return")
