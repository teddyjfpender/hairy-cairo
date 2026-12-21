"""Replay symbolic reads, sweeps and panics on the pinned upstream token classes."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_class_binding as binding  # noqa: E402
from erc20_image import Image  # noqa: E402

ROOT = binding.REPO
SELECTORS = {
    "balance_of": 1516754014369808875012295842270199525215452866521012470027807093200784961331,
    "transfer": 232670485425082704932579856502088130646006032362877466777181098476241604910,
}
# Public external Pedersen tuples for balances[11] and balances[22].
# Reproduce with starknet_crypto::pedersen_hash(domain, owner).
DOMAIN = 1065622543624526936256554561967983185612257046533136611876836524258158810564
SLOTS = {11: 1118994648577487846009015800113346904264199550682836122339826182666443777326,
         22: 1632080829842339107731745306002228038552842356843646059685476685594605025747}
TOPIC = 271746229759260285552388728919865295615886751538523744128730118297934206697
COMPONENT = [1315179652631394294064859285368582092817875666364334119489007832181357818971]
EMBEDDED = [1190150164469695256489056864806728873972977054475874954637603409982778368090]
# Consumer policy for each pinned artifact. Columns give the counter before
# GetExecutionInfo and at a failed subtraction for each version, then the event prefix.
POLICIES = {
    "erc20__erc_20": ((1099511473346, 1099511564256), (1099511473346, 1099511564256), []),
    "mintable__mintable_erc20_ownable": ((1099511472946, 1099511564236), (1099511472846, 1099511564226), COMPONENT),
    "multi_component__contract_with_4_components": ((1099511472946, 1099511564236), (1099511471446, 1099511564086), COMPONENT),
    "ownable_erc20__ownable_erc20_contract": ((1099511472946, 1099511564236), (1099511472946, 1099511564236), COMPONENT),
    "with_erc20__erc20_contract": ((1099511473046, 1099511564236), (1099511473046, 1099511564236), EMBEDDED),
}


def hash_answer(name, cells):
    domain, owner = cells
    binding.require(name == "pedersen" and domain == DOMAIN, "unexpected hash domain")
    return [SLOTS[owner]]


def witness(program, gas, prefix, owner, transfer, partial=False):
    # The two values only mark the cells to abstract. They do not survive
    # in the statement, whose read values and output are symbolic.
    lo, hi = 314159265358979, 271828182845904
    call = dict(caller=11, address=12345, name="transfer" if transfer else "balance_of",
                calldata=[owner, lo, hi] if transfer else [owner])
    effects = []

    def pair(g, who, x, y, write=False):
        for j, v in enumerate([x, y]):
            header = [g, 0, SLOTS[who]+j]
            if write:
                effects.append(["StorageWrite", *header, v, g-5000, 0])
            else:
                effects.append(["StorageRead", *header, g-5000, 0, v])
            g -= 5000

    if transfer:
        effects.append(["GetExecutionInfo", gas, gas-1000, 0])
        a, b = (161803398874989, 141421356237309) if partial else (0, 0)
        x, y = (173205080756887, 223606797749978) if partial and owner != 11 else (a, b)
        pair(gas-1000, 11, lo+a, hi+b)
        pair(gas-8830, 11, a, b, True)
        pair(gas-18830, owner, x, y)
        pair(gas-26570, owner, lo+x, hi+y, True)
        effects.append(["EmitEvent", gas-36570, prefix+[TOPIC], [11, owner, lo, hi], gas-37570, 0])
    else:
        pair(1099511592156, owner, lo, hi)
    row = dict(effects=effects, builtins=dict(pedersen_builtin=4 if transfer else 1,
               range_check_builtin=26 if transfer else 9), status="success",
               gas_counter=gas-37560 if transfer else 1099511584236, values=[] if transfer else [lo, hi])
    return Image(program, call, row, hash_answer).run()


def insufficient(program, gas, panic_gas):
    call = dict(caller=11, address=12345, name="transfer", calldata=[22, 0, 1])
    effects = [["GetExecutionInfo", gas, gas-1000, 0],
               ["StorageRead", gas-1000, 0, SLOTS[11], gas-6000, 0, 314159265358979],
               ["StorageRead", gas-6000, 0, SLOTS[11]+1, gas-11000, 0, 0]]
    row = dict(effects=effects, builtins=dict(pedersen_builtin=1, range_check_builtin=13),
               status="panic", gas_counter=panic_gas, values=[int.from_bytes(b"u256_sub Overflow", "big")])
    return Image(program, call, row, hash_answer).run()


def batch(version, pins):
    root = binding.fixture_root(version)
    for name, (legacy, current, prefix) in POLICIES.items():
        gas, panic_gas = legacy if version == "2.19.6" else current
        path = root / (name + ".compiled_contract_class.json")
        raw = path.read_bytes()
        binding.require(binding.digest(raw) == pins[name]["compiled_sha256"], "class pin")
        c = binding.decode(raw)
        entries = {}
        for method, selector in SELECTORS.items():
            entry, = [e for e in c["entry_points_by_type"]["EXTERNAL"] if int(e["selector"], 16) == selector]
            entries[method] = [selector, entry["offset"], entry["builtins"]]
        p = dict(hints=c["hints"], words=[int(x, 16) for x in c["bytecode"]], entries=entries)
        program = dict(words=p["words"], entries=[dict(name=m, selector=s, offset=o, builtins=b)
                       for m, (s, o, b) in entries.items()])
        yield dict(program=program, gas=gas, panicGas=panic_gas, tag=prefix, topic=TOPIC,
                   answers=[[DOMAIN, x, slot] for x, slot in SLOTS.items()],
                   calls=[witness(p, gas, prefix, owner, transfer)
                          for transfer in [False, True] for owner in [11, 22]] + [insufficient(p, gas, panic_gas)] +
                         [witness(p, gas, prefix, owner, True, partial=True) for owner in [11, 22]])


def main():
    pins = binding.decode((ROOT / "docs/spec/class-binding-fixtures.json").read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        for version in ["2.19.6", "2.22.0"]:
            path = Path(tmp) / (version + ".json")
            path.write_text(json.dumps(list(batch(version, pins[version]))))
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                            "../tools/check_token_components.lean", version, path],
                           cwd=ROOT / "checker", check=True)


if __name__ == "__main__":
    main()
