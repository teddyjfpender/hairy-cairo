"""Reproduce one registration, public main page and Core update in docs/spec/os-binding.md.

Use the cairo-lang environment of check_os_snapshot.py. The RPCs are read-only.
Only the observed layout, one-page tasks and KZG update are supported. No proof verification.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from importlib.metadata import version
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_os_snapshot import SNAPSHOT, lean_words, rpc, same  # noqa: E402

BINDING = SNAPSHOT.with_name("os-binding.json")
P = 2**251 + 17 * 2**192 + 1
# CPU layout 7 (recursive_large_output), in GPS slot order. None marks an inactive slot.
SLOTS = ["output", "pedersen", "range_check", None, "bitwise", None, None, "poseidon", None, None, None]
# (cells per instance, ratio in steps)
RATIOS = {"pedersen": (3, 128), "range_check": (1, 8), "bitwise": (5, 8), "poseidon": (6, 8)}
OFFSET = 21
MASK = sum(1 << i for i, name in enumerate(SLOTS) if name)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    from Crypto.Hash import keccak
    return "0x" + keccak.new(digest_bits=256, data=data).hexdigest()


def packed(values):
    return b"".join(v.to_bytes(32, "big") for v in values)


def words(payload):
    require(payload.startswith("0x") and (len(payload) - 2) % 64 == 0, "malformed ABI words")
    return [int(payload[i:i+64], 16) for i in range(2, len(payload), 64)]


def calldata(tx, signature):
    data = tx["input"]
    same("transaction selector", data[:10], digest(signature.encode())[:10])
    return words("0x" + data[10:])


def array(data, index, head):
    start = data[index] // 32
    require(data[index] % 32 == 0 and head <= start < len(data), "invalid array offset")
    end = start + 1 + data[start]
    require(end <= len(data), "short array")
    return data[start+1:end]


def layout(aux):
    """Check both the deployed layout's pointer tests and stronger properties of this sample."""
    require(len(aux) >= OFFSET + 1, "missing public input")
    same("layout", aux[4], int.from_bytes(b"recursive_large_output", "big"))
    same("PCs", aux[5:7], [1, 5])
    require(aux[1] < 50 and aux[2] <= aux[3] < 2**16, "invalid step count or range limits")
    require(2 <= aux[7] <= aux[8] - 11 < 2**64 - 11, "execution bounds")
    steps = 2**aux[1]
    starts, stops = [], []
    j = 9
    for name in SLOTS:
        if name is None:
            starts.append(0)
            stops.append(0)
            continue
        lo, hi = aux[j:j+2]
        j += 2
        require(0 <= lo <= hi < 2**64, f"{name} order or 64-bit bounds")
        if name in RATIOS:
            width, ratio = RATIOS[name]
            require(steps % ratio == 0 and hi - lo <= width * (steps // ratio), f"{name} capacity")
            require((hi - lo) % width == 0, f"{name} alignment")
        starts.append(lo)
        stops.append(hi)
    return starts, stops


def main_page(program, config, tasks, aux):
    """GPS registerPublicMemoryMainPage plus one-page task bookkeeping in registerGpsFacts."""
    starts, stops = layout(aux)
    count = tasks[0]
    require(0 < count < 10000 and len(tasks) == 1 + 5 * count, "task count or metadata shape")
    pages = count + 1
    require(aux[OFFSET] == pages and len(aux) == OFFSET + 4 * pages + 2, "page count or length")
    fp, ap, out = aux[7:10]
    pairs = [*enumerate(program, 1), (fp - 2, fp), (fp - 1, 0)]
    pairs.extend(enumerate(starts, fp))
    pairs.extend(enumerate(stops, ap - 11))
    pairs.extend([(out, config), (out + 1, count)])
    out += 2
    for i in range(count):
        size, program_hash, tree_pairs, leaves, nodes = tasks[1+5*i:6+5*i]
        same("one-page tree", (tree_pairs, leaves, nodes), (1, 1, 0))
        require(2 <= size < 2**30, "invalid output size")
        pos = OFFSET + 3 * (1 + i)
        same("task output page", aux[pos:pos+2], [out + 2, size - 2])
        pairs.extend([(out, size), (out + 1, program_hash)])
        out += size
    same("output stop", out, aux[10])
    same("main page length", len(pairs), aux[OFFSET + 1])
    return pairs


def check_loader_fragments(pin, program=None):
    """Compare every instruction in the loader proofs, even in the offline controls."""
    sites = [(58, 85, "OsValidate", "words"), (752, 757, "OsLoader", "beginWords"),
             (769, 785, "OsLoader", "testWords")]
    saved = pin["loader_fragments"]
    same("loader sites", sorted(saved), sorted(str(i) for i, *_ in sites))
    for start, stop, module, name in sites:
        expected = [int(x, 16) for x in saved[str(start)]]
        same(f"loader length at {start}", len(expected), stop-start)
        same(f"loader {module}.{name}", lean_words(module, name), expected)
        if program is not None:
            same(f"loader word sequence at {start}", program[start:stop], expected)


def validate(pin, core, program):
    def read(key):
        return [int(x, 16) for x in pin[key]]

    tasks, aux, output = map(read, ("task_metadata", "aux_input", "output"))
    same("checkpoint", pin["checkpoint"], core["block_hash"])
    same("Core", pin["addresses"]["core"], core["proxy"])
    same("implementation", pin["addresses"]["impl"], core["implementation"])
    same("registered program size", len(program), 1182)
    same("registered program", digest(packed(program)), pin["loader_words_keccak"])
    check_loader_fragments(pin, program)
    pairs = main_page(program, int(pin["loader_config"], 16), tasks, aux)
    page_hash = int(digest(packed(x for pair in pairs for x in pair)), 16)
    same("main page hash", page_hash, aux[OFFSET + 2])
    z, alpha = aux[-2:]
    prod = 1
    for addr, val in pairs:
        prod = (prod * (z - addr - alpha * val)) % P
    same("main page product", prod, aux[OFFSET + 3 * aux[OFFSET]])
    fact = int(digest(packed([0, P, len(pairs), z, alpha, prod, page_hash, 0])), 16)
    same("OS, config and flags", output[6:10], [int(core["os"], 16), int(pin["core_config"], 16), 1, 0])
    same("last unpacked task", tasks[-5:-3], [len(output) + 2, int(core["aggregator_with_prefix"], 16)])
    transition = digest(packed(output))
    same("transition", transition, pin["transition"])
    same("last output page", aux[OFFSET + 3 * tasks[0] + 2], int(transition, 16))
    same("SHARP fact", digest(packed([tasks[-4], int(transition, 16)])), pin["sharp"])
    return [fact, page_hash, prod]


def check_rpc(pin, core, url):
    addresses = pin["addresses"]

    def get(method, *args):
        return rpc(url, "eth_" + method, list(args))

    def transaction(key, to):
        stamp = pin[key]
        tx = get("getTransactionByHash", stamp["hash"])
        receipt = get("getTransactionReceipt", stamp["hash"])
        block = get("getBlockByNumber", stamp["blockNumber"], False)
        for field, expected in stamp.items():
            same(key, tx[field], expected)
            same(key, receipt["transactionHash" if field == "hash" else field], expected)
        same("canonical block", block["hash"], stamp["blockHash"])
        same("included transaction", block["transactions"][int(tx["transactionIndex"], 16)], tx["hash"])
        same(key, tx["to"].lower(), addresses[to].lower())
        same(key, receipt["status"], "0x1")
        return tx, receipt["logs"], block["parentHash"]

    def events(logs, emitter, signature):
        return [words(row["data"]) for row in logs if row["address"].lower() == addresses[emitter].lower()
                and row["topics"] == [digest(signature.encode())]]

    same("chain", int(get("chainId"), 16), core["chain_id"])
    proof, registrations, parent = transaction("registration", "proxy")
    update, changes, _ = transaction("update", "core")
    data = calldata(proof, "verifyProofAndRegister(uint256[],uint256[],uint256[],uint256[],uint256)")
    same("CPU ID", data[4], pin["cpu_index"])
    tasks, aux = array(data, 2, 5), array(data, 3, 5)
    output = array(calldata(update, "updateStateKzgDA(uint256[],bytes[])"), 0, 2)
    for name, values in [("task_metadata", tasks), ("aux_input", aux), ("output", output)]:
        same(name, list(map(hex, values)), pin[name])

    def ref(block):
        return {"blockHash": block, "requireCanonical": True}

    def call(key, signature, block, arg=""):
        tx = {"to": addresses[key], "data": digest(signature.encode())[:10] + arg}
        return words(get("call", tx, ref(block)))

    def slot(key, pos, block):
        return int(get("getStorageAt", addresses[key], hex(pos), ref(block)), 16)

    at = proof["blockHash"]
    program = call("boot", "getCompiledProgram()", at)
    expected_page = validate(pin, core, program)
    same("page event", events(registrations, "page", "LogMemoryPageFactRegular(bytes32,uint256,uint256)"),
         [expected_page])
    hashes = [aux[OFFSET + 3*i + 2] for i in range(1, aux[OFFSET])]
    same("GPS outputs", events(registrations, "gps", "LogMemoryPagesHashes(bytes32,bytes32[])"),
         [[value, 64, 1, value] for value in hashes])
    same("Core transition", events(changes, "core", "LogStateTransitionFact(bytes32)"), [[hashes[-1]]])
    same("Core update", events(changes, "core", "LogStateUpdate(uint256,int256,uint256)"),
         [[output[1], output[3], output[5]]])

    def check_code(name):
        code = get("getCode", addresses[name], ref(at))
        same(name, digest(bytes.fromhex(code[2:])), pin["keccak_runtime"][name])

    def addr(name):
        return int(addresses[name], 16)

    sharp = pin["sharp"][2:]

    def routing(block):
        same("SHARP logic", call("proxy", "implementation()", block), [addr("callproxy")])
        same("GPS target", call("proxy", "callProxyImplementation()", block), [addr("gps")])
        if block != at:
            pos = int(digest(b"STARKNET_1.0_INIT_VERIFIER_ADDRESS"), 16)
            same("Core verifier", slot("core", pos, block), addr("proxy"))
            for fn, expected in [("implementation()", addr("impl")), ("programHash()", int(core["os"], 16)),
                                 ("aggregatorProgramHash()", int(core["aggregator_with_prefix"], 16)),
                                 ("configHash()", int(pin["core_config"], 16)), ("stateBlockNumber()", output[3])]:
                same(fn, call("core", fn, block), [expected])
            same("Core registry query", call("proxy", "isValid(bytes32)", block, sharp), [1])

    def registry():
        same("prior registration", call("gps", "localIsValid(bytes32)", parent, sharp), [0])
        same("local registration", call("gps", "localIsValid(bytes32)", at, sharp), [1])
        same("bootloader", slot("gps", 3, at), addr("boot"))
        same("memory pages", slot("gps", 4, at), addr("page"))
        require(data[4] < slot("gps", 5, at), "CPU ID outside registry")
        same("selected CPU", slot("gps", int(digest(packed([5])), 16) + data[4], at), addr("cpu"))
        same("layout", call("cpu", "getLayoutInfo()", at), [OFFSET, MASK])
        same("loader config", call("gps", "getBootloaderConfigHash()", at), [int(pin["loader_config"], 16)])

    with ThreadPoolExecutor(5) as pool:
        checks = [pool.submit(check_code, name) for name in addresses] + [pool.submit(registry)]
        checks.extend(pool.submit(routing, block) for block in [at, update["blockHash"], pin["checkpoint"]])
        for check in checks:
            check.result()
    print(f"Verified registration, main page and update through Starknet block {output[3]} against RPC.")
    return program


def rebuild(pin, core, repo):
    """Rebuild the outer program and all four components of the config at a pinned revision."""
    same("cairo-lang", version("cairo-lang"), core["cairo_lang"])
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.common.cairo_blake2s.blake2s_utils import calculate_blake2s_hash_from_felt252s
    from starkware.cairo.common.hash_state import compute_hash_on_elements as fold
    from starkware.cairo.lang.compiler.program import Program
    from starkware.cairo.lang.vm.crypto import poseidon_hash_many

    tree = subprocess.check_output(["git", "--no-replace-objects", "-C", repo, "archive",
                                    pin["loader_source"], "src/starkware/cairo"])
    with tempfile.TemporaryDirectory() as tmp:
        with tarfile.open(fileobj=io.BytesIO(tree)) as archive:
            archive.extractall(tmp, filter="data")
        src = Path(tmp) / "src"
        boot = src / "starkware/cairo/bootloaders"
        circuit = boot / "circuit_applicative_bootloader"

        def build(name):
            raw = subprocess.check_output([sys.executable, "-I", "-m", "starkware.cairo.lang.compiler.cairo_compile",
                                           boot / (name + ".cairo"), "--proof_mode", "--cairo_path", src],
                                          cwd=tmp, env={**os.environ, "CAIRO_PATH": ""})
            return Program.Schema().loads(raw.decode())

        loader = build("bootloader/bootloader")
        validate(pin, core, loader.data)
        supported = json.loads((boot / "bootloader/supported_program_hashes.json").read_text())
        simple = []
        for name in ["simple_bootloader", "no_builtin_simulation_simple_bootloader"]:
            program = build("simple_bootloader/" + name)
            simple.extend([poseidon_hash_many(program.data), calculate_blake2s_hash_from_felt252s(
                data=program.data, encode=True, prime=program.prime, little_endian=False)])
        same("simple loaders", list(map(hex, simple)), supported["supported_simple_bootloader_hash_list"])
        app = build("circuit_applicative_bootloader/circuit_applicative_bootloader")
        app_hash = compute_program_hash_chain(app, HashFunction.BLAKE)
        same("circuit applicative loader", hex(app_hash), supported["circuit_applicative_bootloader_program_hash"])
        registry = json.loads((circuit / "production_circuit_registry.json").read_text())
        verifier = json.loads((circuit / "circuit_verifier_program_hash.json").read_text())

        def circuit_hash(key):
            return fold([int(w, 16) for row in registry[key] for w in row["circuit_hash"]])

        commitment = fold([int(verifier["circuit_verifier_program_hash"], 16), circuit_hash("multiverifiers"),
                           circuit_hash("leaf_verifiers")])
        same("applicative config", hex(commitment), supported["circuit_applicative_config_commitment"])
        verifiers = [int(x, 16) for x in supported["supported_cairo_verifier_program_hashes"]]
        config = fold([fold(simple), app_hash, commitment, fold(verifiers)])
        same("combined config", config, int(pin["loader_config"], 16))
        print(f"Rebuilt {len(loader.data)} outer words, two simple loaders, applicative loader, config and main page.")
        return loader.data


def compare_runtime(bytecode, chain):
    """Compare all bytes except declared immutable data and the compiler's IPFS metadata digest."""
    obj = bytearray.fromhex(bytecode["object"])
    same("runtime length", len(obj), len(chain))
    for refs in bytecode["immutableReferences"].values():
        value = None
        for ref in refs:
            i = ref["start"]
            require(ref["length"] == 32 and 0 < i <= len(obj) - 85 and obj[i-1] == 0x7f
                    and not any(obj[i:i+32]), "expected an empty immutable PUSH32 operand")
            if value is not None:
                same("repeated immutable", value, chain[i:i+32])
            value = chain[i:i+32]
            obj[i:i+32] = value
    require(obj[-53:-43] == bytes.fromhex("a2646970667358221220") and obj[-2:] == b"\x00\x33",
            "unrecognized solc metadata")
    obj[-43:-11] = chain[-43:-11]
    require(obj == chain, "Solidity executable byte mismatch")


def solidity(pin, directory):
    """Recompile eight pinned standard JSON inputs. Use only user-supplied local compilers."""
    for key, address in pin["addresses"].items():
        record = json.loads((directory / (address + ".json")).read_text())
        same(key, record["address"].lower(), address.lower())
        chain = bytes.fromhex(record["runtimeBytecode"]["onchainBytecode"][2:])
        same(key + " deployed code", digest(chain), pin["keccak_runtime"][key])
        source = record["stdJsonInput"]
        same(key + " inputs", digest(json.dumps(source, sort_keys=True).encode()), pin["solidity_inputs"][key])
        file, name = record["compilation"]["fullyQualifiedName"].split(":")
        compiler = "0.8.24" if key in ("impl", "callproxy") else "0.6.12"
        source["settings"]["outputSelection"] = {file: {name: ["evm.deployedBytecode"]}}
        with tempfile.TemporaryDirectory() as tmp:
            out = subprocess.check_output([directory.resolve() / compiler, "--standard-json"],
                                          cwd=tmp, input=json.dumps(source).encode())
        result = json.loads(out)["contracts"][file][name]["evm"]["deployedBytecode"]
        compare_runtime(result, chain)
        print(f"{key}: {name} ({len(chain)} bytes) matches with immutable values and metadata digest supplied.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cairo-lang", type=Path, help="local cairo-lang repository with the pinned commit")
    parser.add_argument("--solc-dir", type=Path, help="local compilers and Sourcify records (see docs)")
    parser.add_argument("--rpc", action="append", help="Ethereum archive RPC URL, repeat for another source")
    args = parser.parse_args()
    if not (args.cairo_lang or args.rpc or args.solc_dir):
        parser.error("give --cairo-lang, --rpc or --solc-dir")
    pin = json.loads(BINDING.read_text())
    core = json.loads(SNAPSHOT.read_text())
    if args.solc_dir:
        solidity(pin, args.solc_dir)
    first = rebuild(pin, core, args.cairo_lang) if args.cairo_lang else None
    for url in args.rpc or []:
        program = check_rpc(pin, core, url)
        if first is not None:
            same("outer program words", first == program, True)
        first = program
    print("Historical outer binding only. Inner task intervals, OS behavior and proof soundness remain open.")


if __name__ == "__main__":
    main()
