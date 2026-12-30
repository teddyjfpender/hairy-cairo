"""Offline controls on the historical outer-page mapping. Extra signed checks use the OS environment."""
from importlib.util import find_spec
import hashlib
import io
import json
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
import sys
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_binding as binding  # noqa: E402
import check_os_columns as columns  # noqa: E402
import check_os_loader_cut as cuts  # noqa: E402


class OuterPage(unittest.TestCase):
    def setUp(self):
        self.pin = pin = json.loads(binding.BINDING.read_text())
        self.core = json.loads(binding.SNAPSHOT.read_text())
        self.output = [int(x, 16) for x in pin["output"]]
        self.tasks = [int(x, 16) for x in pin["task_metadata"]]
        self.aux = [int(x, 16) for x in pin["aux_input"]]
        self.config = int(pin["loader_config"], 16)
        self.program = list(range(1182))  # Distinguishable stand-ins for address-order tests.

    def page(self):
        return binding.main_page(self.program, self.config, self.tasks, self.aux)

    def test_inclusion_fixture_without_trie(self):
        data = binding.BINDING.with_name("os-inclusion.json").read_bytes()
        witness = json.loads(data)
        self.assertEqual((len(witness["headers"]), len(witness["nodes"])), (20, 398))
        self.assertEqual(witness["nodes"], sorted(set(witness["nodes"])))
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         "30dac2c83820cf66486d5540b5ef0715f3047e12fa927f6735588c008779ee3b")
        paths = binding.BINDING.with_name("os-receipts.json").read_bytes()
        self.assertEqual([row["index"] for row in json.loads(paths)], [44, 32, 22, 28, 87])
        self.assertEqual(hashlib.sha256(paths).hexdigest(),
                         "a5b2953f9c4cb9f33bc6f770b45c874153383110cbc425af007ebc357d8bb8a2")

    def test_compiled_loader_words(self):
        pin = json.loads(binding.BINDING.read_text())
        fragments = pin["loader_fragments"]
        for offset, data in fragments.items():
            start = int(offset)
            self.program[start:start+len(data)] = [int(x, 16) for x in data]
        binding.check_loader_fragments(pin, self.program)
        for offset, data in fragments.items():
            for i in range(int(offset), int(offset)+len(data)):
                with self.subTest(pc=i):
                    self.program[i] += 1
                    with self.assertRaisesRegex(ValueError, "loader word sequence"):
                        binding.check_loader_fragments(pin, self.program)
                    self.program[i] -= 1

    def test_joined_fixture_cuts(self):
        doc = json.loads(cuts.JOINED.read_text())
        source = json.loads(binding.BINDING.with_name("os-20217068.json").read_text())["replay"]
        self.assertEqual(doc["os_steps"], source["steps"])
        self.assertEqual(doc["loader_steps"], 1339 + 8*doc["pedersen_instances"])
        self.assertEqual(doc["steps"], doc["loader_steps"]+doc["os_steps"])
        self.assertEqual(doc["steps"], 491128)
        obs = doc["cuts"]
        self.assertEqual(obs["loader_resume_step"]-obs["os_entry_step"], doc["os_steps"])
        self.assertEqual(obs["os_start"]-obs["loader_start"], len(binding.MAIN_BUILTINS))
        self.assertEqual(obs["os_stop"]-obs["loader_start"], obs["range_cells_present"])
        self.assertEqual(obs["os_stop"]-obs["os_split"], 542)

        self.assertEqual(cuts.loader_report(obs),
                         "LOADER_TASKS 1 131453 490097 569036 584979 490122 569025 585521 16496")

    def test_repeated_fixture_cuts(self):
        single = json.loads(cuts.JOINED.read_text())
        pair = json.loads(cuts.PAIRED.read_text())
        self.assertEqual(pair["block"], single["block"])
        self.assertEqual(pair["program_hash_pedersen"], single["program_hash_pedersen"])
        self.assertEqual(pair["pedersen_instances"], 2*single["pedersen_instances"])
        self.assertEqual(pair["os_steps"], 2*single["os_steps"])
        self.assertEqual(pair["loader_steps"], 2*single["loader_steps"]-658)
        self.assertEqual(pair["steps"], pair["os_steps"]+pair["loader_steps"])
        obs = pair["cuts"]
        first, last = obs["tasks"]
        self.assertEqual(first["os_start"]-obs["loader_start"], 2*len(binding.MAIN_BUILTINS))
        self.assertEqual(first["os_stop"], last["os_start"])
        self.assertEqual(last["os_stop"]-obs["loader_start"], obs["range_cells_present"])
        self.assertLess(first["loader_resume_step"], last["os_entry_step"])
        self.assertLess(last["loader_resume_step"], obs["bit_check_step"])
        for task in obs["tasks"]:
            self.assertEqual(task["loader_resume_step"]-task["os_entry_step"], single["os_steps"])
            self.assertEqual(task["os_stop"]-task["os_split"], 542)
        self.assertEqual(cuts.loader_report(obs),
                         "LOADER_TASKS 2 131453 490097 1121680 1137623 980591 1121658 1154650 32992")

    def test_loader_controls_require_specific_refusals(self):
        def cell(seg, index, value):
            return cuts.CELL.pack((1 << 63) + (seg << 47) + index, value.to_bytes(32, "little"))

        with TemporaryDirectory() as tmp:
            memory, trace = (Path(tmp) / name for name in ("memory", "trace"))
            memory.write_bytes(cell(0, 23, 42) + cell(1, 2, 1186) + cell(1, 3, 11) + cell(1, 4, 1))
            trace.write_bytes(cuts.replay.REGS.pack(0, 665, 9, 10))
            for status, error in [(1, "VM step failed"),
                                  (0, "direct loader image, task cuts or range interval failed")]:
                result = CompletedProcess([], status, "", error)
                with self.subTest(status=status), patch.object(cuts.subprocess, "run", return_value=result):
                    with self.assertRaisesRegex(ValueError, "loader control did not reject"):
                        cuts.check_controls(Path("checker"), memory, trace, 1, [1182, 5],
                                            {"loader_start": 1186, "os_exit_step": 0}, 1187)

    def test_public_memory_order(self):
        pairs = self.page()
        self.assertEqual((len(pairs), binding.MASK), (1218, 0x97))
        self.assertEqual(pairs[:1182], list(enumerate(self.program, 1)))
        self.assertEqual(pairs[1182:1184], [(1183, 1185), (1184, 0)])
        inputs = [3286802, 3286966, 3385270, 0, 3909558, 0, 0, 6530998, 0, 0, 0]
        outputs = [3286966, 3292156, 3531800, 0, 5000218, 0, 0, 6715888, 0, 0, 0]
        self.assertEqual(pairs[1184:1195], list(enumerate(inputs, 1185)))
        self.assertEqual(pairs[1195:1206], list(enumerate(outputs, 3286791)))
        self.assertEqual(pairs[1206:1208], [(3286802, self.config), (3286803, 5)])
        self.assertEqual(pairs[-2:], [(3286942, 24), (3286943, self.tasks[-4])])

    def test_pointer_checks(self):
        for index, value, issue in [(14, self.aux[13] - 1, "order"), (11, 2**64, "bounds"),
                                    (16, self.aux[16] - 1, "alignment"), (18, self.aux[17] + 6 * 2**20, "capacity"),
                                    (10, self.aux[10] - 1, "output stop")]:
            with self.subTest(index=index):
                old = self.aux[index]
                self.aux[index] = value
                with self.assertRaisesRegex(ValueError, issue):
                    self.page()
                self.aux[index] = old

    def test_non_output_stop_bound_is_additional(self):
        # Ordered and comfortably within layout 7's step budget. The stronger bound still matters.
        self.aux[13:15] = [2**64 - 1, 2**64]
        with self.assertRaisesRegex(ValueError, "64-bit"):
            self.page()

    def test_complete_outer_reservations(self):
        self.assertEqual(binding.reservations(self.aux), {
            "output": (3286802, 3286966, 3286966),
            "pedersen": (3286966, 3292156, 3385270),
            "range_check": (3385270, 3531800, 3909558),
            "bitwise": (3909558, 5000218, 6530998),
            "poseidon": (6530998, 6715888, 9676726),
        })
        # The visible intervals alone still fit and are disjoint, even if the reservation
        # for an unused tail overlaps the next base or leaves an unexpected gap.
        for i in (13, 15, 17):
            for d in (-1, 1):
                changed = self.aux.copy()
                changed[i] += d
                changed[i+1] += d
                binding.layout(changed)
                with self.subTest(i=i, delta=d), self.assertRaisesRegex(ValueError, "reservation start"):
                    binding.reservations(changed)
        self.aux[1] = 48
        binding.layout(self.aux)
        with self.assertRaisesRegex(ValueError, "initial fp"):
            binding.reservations(self.aux)

    def test_public_memory_capacity(self):
        self.assertEqual(binding.padding_count(self.aux), 4192934)
        for size in (0, 2**22, 2**30):
            self.aux[22] = size
            with self.subTest(size=size), self.assertRaisesRegex(ValueError, "capacity"):
                binding.padding_count(self.aux)

    def test_observed_registration_tails(self):
        batch, proof, updates = binding.call_preimages(self.pin)
        self.assertEqual(len(binding.words("0x"+batch["input"][10:])), 189)
        self.assertEqual(sorted(updates), [2, 3, 5])
        data = binding.words("0x"+proof["input"][10:])
        binding.registration_input(data, self.pin)
        for i in (0, 1, 2, 3, 4, 5, 19, 449, 476, 523):
            changed = data.copy()
            changed[i] ^= 1
            with self.subTest(i=i), self.assertRaises(ValueError):
                binding.registration_input(changed, self.pin)
        for changed in (data[:4], data[:-1], data+[0]):
            with self.assertRaises(ValueError):
                binding.registration_input(changed, self.pin)

    @unittest.skipUnless(find_spec("eth_account") and find_spec("Crypto"), "use the OS rebuild environment")
    def test_signed_calls(self):
        batch, proof, updates = binding.call_preimages(self.pin)

        def replay():
            return binding.check_calls(self.pin, self.core, batch, proof, updates)

        keys, _, outputs, continuous = replay()
        self.assertEqual(keys[5], self.pin["sharp"])
        self.assertEqual([len(row) for row in outputs.values()], [26, 32, 30, 42, 22])
        self.assertEqual(len(continuous), 5)
        self.assertEqual([outputs[i][2:4] for i in updates],
                         [[20213428, 20214928], [20214928, 20216428], [20216428, 20217928]])
        for tx in (batch, proof, *updates.values()):
            data = tx["input"]
            tx["input"] = data[:-1] + ("1" if data[-1] == "0" else "0")
            with self.assertRaisesRegex(ValueError, "transaction identifier"):
                replay()
            tx["input"] = data
        updates[2]["blobVersionedHashes"].reverse()
        with self.assertRaisesRegex(ValueError, "transaction identifier"):
            replay()

    def test_page_boundaries(self):
        for index in [5, 7, 21, 22, 24, 25, 36, 37]:
            with self.subTest(index=index):
                old = self.aux[index]
                self.aux[index] = 0
                with self.assertRaises(ValueError):
                    self.page()
                self.aux[index] = old

    def test_only_observed_tree_shape(self):
        for index in [0, 1, 3, 4, 5, 24, 25]:
            with self.subTest(index=index):
                self.tasks[index] += 1
                with self.assertRaises(ValueError):
                    self.page()
                self.tasks[index] -= 1

    def test_core_program_selection(self):
        os_hash = int(self.core["os"], 16)
        prefixed = int(self.core["aggregator_with_prefix"], 16)
        unprefixed = int(self.core["aggregator"], 16)
        self.assertEqual(binding.fact_program(self.core, 0), os_hash)
        self.assertEqual(binding.fact_program(self.core, self.output[6]), prefixed)
        for marker in (os_hash+1, prefixed, unprefixed):
            with self.assertRaisesRegex(ValueError, "embedded OS"):
                binding.fact_program(self.core, marker)
        transition = self.aux[38]
        self.assertEqual(binding.match_task(self.tasks, self.aux, prefixed, 22, transition), 5)
        for wrong in (os_hash, unprefixed):
            with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
                binding.match_task(self.tasks, self.aux, wrong, 22, transition)
        with self.assertRaisesRegex(ValueError, "unpacked size"):
            binding.match_task(self.tasks, self.aux, prefixed, 24, transition)
        # Synthetic direct-OS metadata exercises the branch absent in the observations.
        self.tasks[22] = os_hash
        self.assertEqual(binding.match_task(self.tasks, self.aux, os_hash, 22, transition), 5)
        self.tasks[12] = os_hash
        self.aux[32] = transition
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            binding.match_task(self.tasks, self.aux, os_hash, 22, transition)

    def test_continuous_product(self):
        start = self.aux[36]
        z, alpha = self.aux[-2:]
        product = self.aux[44]
        self.assertEqual(binding.page_product(enumerate(self.output, start), z, alpha), product)
        self.assertNotEqual(binding.page_product(enumerate(self.output, start+1), z, alpha), product)
        for i in range(len(self.output)):
            values = self.output.copy()
            values[i] ^= 1
            self.assertNotEqual(binding.page_product(enumerate(values, start), z, alpha), product)
        for addr, val in ((2**64, 0), (0, binding.P), (0, -1)):
            with self.assertRaisesRegex(ValueError, "noncanonical"):
                binding.page_product([(addr, val)], z, alpha)
        with self.assertRaisesRegex(ValueError, "challenge"):
            binding.page_product([], binding.P, alpha)

    def test_observed_route_requires_both_layers(self):
        pin = json.loads(binding.BINDING.read_text())
        program = int(self.core["aggregator_with_prefix"], 16)
        expected = {binding.packed(self.output): pin["transition"],
                    binding.packed([program, self.aux[38]]): pin["sharp"]}
        with patch.object(binding, "digest", side_effect=expected.__getitem__):
            def check(i=5):
                return binding.check_output(pin, self.core, self.tasks, self.aux, i, self.output)

            self.assertEqual(check(), pin["sharp"])
            with self.assertRaisesRegex(ValueError, "unique unpacked task"):
                check(3)
            self.aux[44] += 1
            with self.assertRaisesRegex(ValueError, "page product"):
                check()
            self.aux[44] -= 1
            self.output[6] = 0
            self.tasks[22] = int(self.core["os"], 16)
            expected[binding.packed(self.output)] = pin["transition"]
            with self.assertRaisesRegex(ValueError, "observed route"):
                check()

    def test_batch_abi(self):
        # Project the last observed page into a one-entry batch. The two known Keccaks
        # are fixtures here. --task-facts and --rpc recompute them with actual Keccak.
        z, alpha = self.aux[-2:]
        start, size, transition = self.aux[36:39]
        prod = self.aux[44]
        page_key = 0x4da745b4489e61cbb2c13525fe64c09e169d5a406bbbfcffe375a26e269f0952
        aux = self.aux[:21]+[2, 0, 0, start, size, transition, 0, prod, z, alpha]
        data = [32, 1, 32, start, 160, z, alpha, binding.P, size]+self.output
        known = {binding.packed(self.output): hex(transition),
                 binding.packed([1, binding.P, size, z, alpha, prod, transition, start]): hex(page_key)}
        with patch.object(binding, "digest", side_effect=known.__getitem__):
            self.assertEqual(binding.continuous_pages(data, aux),
                             ({1: self.output}, [[page_key, transition, prod]]))
            for i in range(len(data)):
                bad = data.copy()
                bad[i] ^= 1
                with self.subTest(i=i), self.assertRaises(ValueError):
                    binding.continuous_pages(bad, aux)
            for bad in [data[:-1], data+[0]]:
                with self.assertRaises(ValueError):
                    binding.continuous_pages(bad, aux)

    def test_kzg_envelope(self):
        hashes = ["0x012e0f173da68da6d5dc033737f1b0d4e0c20dfc8e01c3e7d62e094dec394f6c",
                  "0x015d85703cba7287b7afdcdcc8bb81e63af87596058d89573568bcf2455b055b"]
        self.assertEqual(binding.blob_hashes(self.output), hashes)
        for i, value in ((11, 0), (12, 2**192), (17, 2**128), (20, 1), (21, 1)):
            bad = self.output.copy()
            bad[i] = value
            with self.subTest(i=i), self.assertRaises(ValueError):
                binding.blob_hashes(bad)
        tx = dict(blobVersionedHashes=hashes)
        data = [64, 800, 22]+self.output+[2, 64, 160, 48, 0, 0, 48, 0, 0]
        with patch.object(binding, "calldata", return_value=data):
            self.assertEqual(binding.update_output(tx), self.output)
            for i in [1, 15, 25, 26, 27, 28, 30, 31, 33]:
                data[i] ^= 1
                with self.subTest(i=i), self.assertRaises(ValueError):
                    binding.update_output(tx)
                data[i] ^= 1

    def test_receipt_boundaries(self):
        fields = dict(blockHash="A", blockNumber="0x1", transactionIndex="0x2", transactionHash="B")
        logs = [dict(fields, logIndex=hex(i), removed=False) for i in [6, 7]]
        binding.check_log_context(fields, dict(fields, logs=logs))
        for field, value in [("removed", True), ("logIndex", "0x6"), *[(key, "other") for key in fields]]:
            altered = [logs[0], {**logs[1], field: value}]
            with self.subTest(field=field), self.assertRaises(ValueError):
                binding.check_log_context(fields, dict(fields, logs=altered))

    def test_segment_separation(self):
        self.aux[11] -= 3
        with self.assertRaisesRegex(ValueError, "overlaps"):
            self.page()
        self.aux[11] += 3
        self.aux[7] -= 1
        with self.assertRaisesRegex(ValueError, "program overlaps"):
            self.page()

    def test_bad_abi_offsets_and_lengths(self):
        for start, length in [(0, 1), (33, 1), (64, 9), (128, 0)]:
            with self.assertRaises(ValueError):
                binding.array([start, 0, length], 0, 2)
        self.assertEqual(binding.array([64, 0, 1, 3], 0, 2), [3])
        with self.assertRaises(ValueError):
            binding.words("0x01")

    def test_metadata_exception_cannot_mask_instruction_changes(self):
        trailer = bytes.fromhex("a2646970667358221220") + bytes(32) + bytes.fromhex("64736f6c634300060c0033")
        obj = (b"\x7f" + bytes(32)) * 2 + trailer
        compiled = {"object": obj.hex(), "immutableReferences": {
            "1": [{"start": 1, "length": 32}, {"start": 34, "length": 32}]}}
        chain = bytearray(obj)
        chain[32] = chain[65] = 99
        chain[-43:-11] = b"c" * 32
        binding.compare_runtime(compiled, chain, {"1": 99})
        for immutables in ({}, {"1": 98}, {"2": 99}):
            with self.subTest(immutables=immutables), self.assertRaises(ValueError):
                binding.compare_runtime(compiled, chain, immutables)
        for i in [0, 32, 33, 65, -44, -11, -2]:
            with self.subTest(i=i):
                changed = chain.copy()
                changed[i] ^= 1
                with self.assertRaises(ValueError):
                    binding.compare_runtime(compiled, changed, {"1": 99})

        # A proxy has constructor code both before and after the embedded runtime.
        # The checked metadata digest must agree between the two images.
        init = b"prefix" + obj + b"tail"
        evm = {"bytecode": {"object": init.hex()}, "deployedBytecode": compiled}
        observed = bytearray(init + bytes(32))
        observed[6+len(obj)-43:6+len(obj)-11] = chain[-43:-11]
        self.assertEqual(binding.creation_args(evm, observed, chain), [0])
        for i in range(len(init)):
            with self.subTest(i=i):
                changed = observed.copy()
                changed[i] ^= 1
                with self.assertRaises(ValueError):
                    binding.creation_args(evm, changed, chain)
        with self.assertRaisesRegex(ValueError, "ABI words"):
            binding.creation_args(evm, observed[:-1], chain)

    def test_constructor_wiring(self):
        addrs = {name: int(x, 16) for name, x in self.pin["addresses"].items()}
        gps = [addrs["boot"], addrs["page"], 192, self.config, 123, 2592000, 8] + [1]*7 + [addrs["cpu"]]
        self.assertEqual(binding.constructor(self.pin, "gps", gps), {"bootloaderConfigHash_": self.config})
        target = [int(self.pin["cpu_contracts"][name]["address"], 16) for name in binding.CPU_SLOTS]
        cpu = [224, target[0], addrs["page"], *target[10:], 96, 30, 8, target[8], *target[1:8]]
        self.assertEqual(binding.constructor(self.pin, "cpu", cpu),
                         {"numSecurityBits": 96, "minProofOfWorkBits": 30})
        for name, args, fields in [("gps", gps, [0, 1, 2, 3, 6, 14]), ("cpu", cpu, range(16))]:
            for i in fields:
                changed = args.copy()
                changed[i] ^= 1
                with self.subTest(name=name, i=i), self.assertRaises(ValueError):
                    binding.constructor(self.pin, name, changed)
        self.pin["cpu_contracts"]["memoryPageFactRegistry"]["keccak_runtime"] = "0x0"
        with self.assertRaisesRegex(ValueError, "shared registry code"):
            binding.constructor(self.pin, "cpu", cpu)

    def test_column_slots(self):
        self.assertEqual(tuple(columns.COLUMNS), binding.CPU_SLOTS[1:8])
        records = self.pin["cpu_contracts"]
        self.assertEqual([records[name]["column"]["terms"] for name in columns.COLUMNS],
                         [512, 512, 8, 8, 8, 64, 32])
        for field in ("address", "keccak_runtime"):
            self.assertEqual(len({records[k][field] for k in columns.COLUMNS}), 7)

    def test_pie_boundary_stream(self):
        def cell(segment, offset, value):
            return cuts.CELL.pack((1 << 63) + (segment << 47) + offset, value.to_bytes(32, "little"))

        def read(data):
            with zipfile.ZipFile(io.BytesIO(), "w") as archive:
                archive.writestr("memory.bin", data)
                return cuts.boundary_cells(archive, 24, [42])

        code = cell(0, 0, 42)
        args = b"".join(cell(1, i, (1 << 255) + (2 << 47) + i) for i in range(24))
        heights = cell(2, 2, 34) + cell(2, 3, 35)
        found = read(code + args + heights)
        self.assertEqual(found[1, 23], cuts.replay.Ptr(2, 23))
        self.assertEqual(found[2, 3], 35)
        for data in (args + heights, code + args, code + code + args + heights, code + args + args + heights,
                     cell(0, 0, 43) + args + heights, code + args + heights[:-1]):
            with self.assertRaises(ValueError):
                read(data)

    @unittest.skipUnless(find_spec("starkware"), "use the OS rebuild environment")
    def test_vm_loader_cuts(self):
        for mask in (0, 1, binding.MASK, 1 << 9, 1 << 10, 2047):
            subset = tuple(i for i in range(cuts.N) if mask & (1 << i))
            counts = [i+2 if i in subset else 0 for i in range(cuts.N)]
            sizes = [v*w for v, w in zip(counts, binding.WIDTHS, strict=True)]
            with self.subTest(mask=mask):
                self.assertEqual(cuts.execute(self.pin, 0, [0], 112, sizes, subset), counts)

    @unittest.skipUnless(find_spec("starkware"), "use the OS rebuild environment")
    def test_full_loader_path(self):
        from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
        from starkware.cairo.lang.compiler.program import StrippedProgram

        program = StrippedProgram(prime=binding.P, data=[23], builtins=binding.MAIN_BUILTINS, main=0)
        value = compute_program_hash_chain(program, HashFunction.PEDERSEN)
        sizes = [2*w for w in binding.WIDTHS]
        self.assertEqual(cuts.direct(self.pin, 0, [23], 112, sizes), (1459, 15, value))
        self.assertEqual(cuts.direct(self.pin, 0, [23], 112, sizes, copies=2), (2260, 30, value))

    @unittest.skipUnless(find_spec("starkware"), "use the OS rebuild environment")
    def test_snapshot_boundary(self):
        path = binding.BINDING.with_name("os-20217068.zip")
        first, last, main, program, length, sizes = cuts.read_boundary(path, historical=False)
        self.assertEqual((first, last, main, len(program), length), (20217068, 20217068, 16090, 16376, 279648))
        self.assertEqual(sizes, [74, 3387, 16485, 0, 20, 126, 0, 1176, 0, 0, 0])
        with self.assertRaisesRegex(ValueError, "historical OS"):
            cuts.read_boundary(path)

    def test_column_execution_order(self):
        source = """func eval_example(point: felt) -> (res: felt) {
    let res = 0;
    tempvar res = res * point + (0x3);
    tempvar res = res * point + (0x5);
    tempvar res = res * point + (0x7);
    return (res=res);
}"""
        self.assertEqual(columns.cairo_coefficients(source, "example"), [3, 5, 7])
        for other in (source+source, source.replace("point +", "point -"), source.replace("= 0;", "= 1;")):
            with self.assertRaises(ValueError):
                columns.cairo_coefficients(other, "example")

        def var(name):
            return dict(nodeType="YulIdentifier", name=name)

        def call(name, *args):
            return dict(nodeType="YulFunctionCall", functionName=var(name), arguments=list(args))

        def row(coefficients):
            expr = var("result")
            for c in coefficients:
                expr = call("add", dict(nodeType="YulLiteral", kind="number", value=hex(c)),
                            call("mulmod", expr, var("x"), var("PRIME")))
            return dict(nodeType="YulAssignment", variableNames=[var("result")], value=expr)

        tree = dict(statements=[row([3, 5]), row([7])])
        terms = columns.yul_coefficients(tree)
        self.assertEqual(terms, [3, 5, 7])
        self.assertEqual([columns.evaluate(terms, x) for x in columns.POINTS], [7, 15, 29, 5])
        mul = tree["statements"][0]["value"]["arguments"][1]
        mul["arguments"][2] = var("x")
        with self.assertRaisesRegex(ValueError, "operand"):
            columns.yul_coefficients(tree)
        mul["functionName"] = var("mul")
        with self.assertRaisesRegex(ValueError, "operation"):
            columns.yul_coefficients(tree)


@unittest.skipUnless(find_spec("trie") and find_spec("eth_account"), "use the OS environment with trie")
class Inclusion(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import check_os_inclusion
        import check_os_receipts
        cls.proof = check_os_inclusion
        cls.receipts = check_os_receipts
        cls.pin = json.loads(binding.BINDING.read_text())
        cls.core = json.loads(binding.SNAPSHOT.read_text())
        cls.calls = binding.check_calls(cls.pin, cls.core, *binding.call_preimages(cls.pin))
        cls.witness = json.loads(cls.proof.WITNESS.read_text())
        cls.paths = json.loads(cls.receipts.WITNESS.read_text())
        cls.blocks = cls.proof.headers(cls.pin, cls.core, cls.witness["headers"])

    def setUp(self):
        self.wanted = self.proof.claims(self.pin, self.core, self.calls)

    def verify(self, **replace):
        return self.proof.verify(self.pin, self.core, self.wanted, self.witness | replace)

    def test_registration_and_core(self):
        self.assertEqual(self.verify(), (20, 32, 111))

    def test_call_and_receipt_inclusion(self):
        self.assertEqual(self.receipts.verify(self.pin, self.core, self.blocks, self.paths), 19)

    def test_receipt_index_and_root(self):
        paths = self.paths.copy()
        paths[1] = paths[1] | {"index": paths[1]["index"]+1}
        with self.assertRaises(ValueError):
            self.receipts.verify(self.pin, self.core, self.blocks, paths)
        blocks = self.blocks.copy()
        number = self.proof.height(self.pin["registration"])
        blocks[number] = blocks[number] | {"receiptsRoot": blocks[number-1]["receiptsRoot"]}
        with self.assertRaisesRegex(ValueError, "missing trie"):
            self.receipts.verify(self.pin, self.core, blocks, self.paths)

    def test_intervening_header(self):
        headers = self.witness["headers"].copy()
        headers[2] = headers[2][:-2] + ("00" if headers[2][-2:] != "00" else "ff")
        with self.assertRaisesRegex(ValueError, "parent hash"):
            self.verify(headers=headers)

    def test_missing_and_unused_nodes(self):
        nodes = self.witness["nodes"]
        with self.assertRaisesRegex(ValueError, "missing trie"):
            self.verify(nodes=nodes[1:])
        with self.assertRaisesRegex(ValueError, "unused trie"):
            self.verify(nodes=nodes + ["00"])

    def test_previous_registry(self):
        block = self.proof.height(binding.PAGES)
        _, _, slots = self.wanted[block, self.pin["addresses"]["gps"]]
        self.assertEqual(slots, dict.fromkeys(slots, 0))
        slots[next(iter(slots))] = 1
        with self.assertRaisesRegex(ValueError, "gps at"):
            self.verify()

    def test_cpu_dependency(self):
        block = self.proof.height(self.pin["registration"])
        key = block, self.pin["addresses"]["cpu"]
        name, _, slots = self.wanted[key]
        self.wanted[key] = name, bytes(32), slots
        with self.assertRaisesRegex(ValueError, "cpu code"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
