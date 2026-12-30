# Modular batches inside an OS call

The local question is whether the actual evaluator fragment consumed
the recorded instance pointers, took its success exit and produced the
equations of its Sierra circuit. A later revert of the enclosing call
does not determine the evaluator branch.

## What the proofs check

* `Trust.OsBatchVisit.records` reads a complete descriptor, the constant
  one, the four modulus limbs and the headers from one sparse memory.
  It compares the full descriptor with the layout. Both the start and
  the end of each nonempty advance must lie inside the corresponding
  aligned call slice. The whole-segment scanner still checks the data
  for **every** header, including continuations and unselected rows.
* `Trust.OsBatchVisit.executed_success` takes an actual VM run in that
  fragment. The code words, entry references and unique destination
  are checked against `circuitEvalImpl`. Its implementation theorem
  gives the output values in the exit registers. The observed rows
  supply all addition and multiplication equations in the same heap.
* `OsCircuitVisit.evaluated` obtains this run from the CPU trace and a
  check that the execution stayed inside the code up to the last step.
  The trace may use a total field-addressed completion. Headers, gate
  data and descriptor words must exist before any holes are filled.
* `OsCircuitVisit.in_call` additionally takes the complete trace,
  partition, dispatch and vector checks. It requires every projected
  cell to agree with the full sparse image. `OsBatchVisit.site_mono`
  preserves successful code and reference reads when the other cells
  are added. The theorem derives the input and returned stack values
  for both selected modular ports from the compiled call and ten-row
  update. Every evaluator transition lies inside that very call.
  The full-trace hypotheses are stronger than those of the isolated
  fragment checker below.

The failed branch has separate evidence. A shorter multiplication
count gives a token only. `Trust.OsBatchVisit.failure` also checks the
original failed gate, the extra multiplication header, four zero
cells, the two range-checked counts and a strict comparison of the
nullifier with the modulus. The first unequal limb must have a
recorded nonzero 96-bit difference. These premises give
non-invertibility at the failed gate. `executed_token` additionally
identifies the actual count in a failed exit frame with the recorded
seventh header cell, even when the two addresses have different base
pointers. `executed_failure` combines these results. The executable
failure control uses a synthetic zero input modulo 17.

## Replaying an observed class

Use the pinned Python environment and secure replay binary from the
[replay guide](os-replay.md). Set `oracle` to the 2.22.0 `hc-oracle`
binary and `class_cache` to the [Sierra cache](os-class-identity.md).
It must contain the original compressed getClass response for the
class hash below, named `$class_hash.json.gz`. The ABI is still a
string at the point where the Sierra hash is recomputed.

```sh
(cd spec && lake build --wfail HairyCairoSpec.Trust.OsBatchExecutedFailure)
(cd checker && lake build --wfail HairyCairoChecker.Starknet.OsCircuitVisit \
  HairyCairoChecker.SierraCasm.Sierra)
os_python="$work/env/bin/python"
class_hash=0x6d56db9771759b984ccac52e737641c9d670b10787d1835cbd6bc6f860ce72e
"$os_python" -IB tools/check_os_circuits.py --lean --class-hash "$class_hash" \
  --sierra "$class_cache" --oracle "$oracle" --runner "$runner" \
  conformance/starknet-host/os-20217010.zip
```

The driver rebuilds the class, starts a fresh secure replay and checks
the original segmented memory. It matches the runtime entry, selector
and loaded class words, including the used portions of segmented code.
The reader compares every projected cell with the indexed replay
memory, including code, descriptor tables and arithmetic operands.
Static evaluator hints are paired with the Sierra invocations in
emission order. For each execution Lean reconstructs the circuit
from the Sierra type, emits the 25 words from the proposed references,
checks all 22 CPU transitions on the sparse and completed memories
and verifies the original descriptor and modular rows.

Each nonempty selected pair of modular slices must be exhausted by
consecutive advances in trace order. The current reader supports
direct buffers, two nonempty tables and the success exit. If the
class uses an unsupported shape or leaves rows unattributed the
command fails. Python extracts the class and trace projection,
relocates the addresses and attributes the slices to calls.

With `--lean` the command runs two Lean checks on evidence from the
same secure VM invocation.

1. `hc-os-trace` checks every CPU transition on the sparse PIE, the
   complete call partition, December setup and exit, compiled dispatch
   and validation, the pointer chains and both modular segments. The
   segmented reader compares all returned `OS_FRAME` records, including
   each call's ten validation rows and both pointer vectors.
2. `check_os_circuits.lean` checks the projected evaluator steps, code,
   arguments and equations for the named class. The full trace check
   alone does not identify any Sierra statement. Agreement of the two
   inputs is checked by the driver and is a hypothesis of `in_call`.

Omit `--lean` to skip the first check. The evaluator check always runs.
This command uses no reference table for missing ordinary builtin outputs.
It leaves class certification and the proof system's obligations open.

## Evidence for block 20,217,010

In the December block 20,217,010 replay, zero-based call 7 of 49
contained all 45 pairs of batches. The 45 evaluator fragments visited
18 distinct Sierra statements and 11 circuit types. Their 990 steps
used 2,419 AddMod and 2,286 MulMod rows, including 55,238 cells in
the arithmetic projection. Adding the code and execution cells gave
56,451 distinct observations. The full check covered 1,989,722
transitions (`lean_steps = all_steps`) and all 49 dispatches. The
990 local transitions (`steps`) are included in this total.

The integrated run's projection matched a separate extraction from
an earlier secure replay byte for byte. The archive, raw trace and
frame hashes agree with the [saved block evidence](../../conformance/starknet-host/os-20217010.json).
The [circuit driver](../../tools/check_os_circuits.py) hashes the files
passed between stages. JSON uses sorted keys, compact separators and
no trailing newline. The [replay reader](../../tools/check_os_replay.py)
computes the frame digest after matching each line.

| Report field | Bytes hashed with SHA-256 | Digest |
| --- | --- | --- |
| `sha256` | Input PIE ZIP before replay | `ec4c45263ee30224ef58c19d41c5018a130e670a331083ca1464bd9c6818412e` |
| `casm_sha256` | Rebuilt class in compact JSON, including hints | `860f5913f358c5a5a371021fe761a06fd43f646f6589207f6bbfc9ad204d5f76` |
| `trace_sha256` | VM output before relocation, four little-endian u64 words per row for PC segment, PC offset, AP and FP | `3bdf781e9a0ae0acf89852cb01e015500a4edf941e32cf474a0f45a154f33ebc` |
| `lean_frames_sha256` | Matched ASCII `OS_FRAME` lines in call order, each ending in LF | `4457bfb93ae2151e32c6a4ae8f0224f3f70d47a40d53e7bae3fde333e202c74c` |
| `observations_sha256` | Four segment endpoints followed by address and value pairs in increasing address order, space-separated decimal fields with LF per line | `c0083e7177e03310033b6f16d83c6834342260a790e7774e96930ca708482357` |
| `visits_sha256` | Call slices and sampled fragments in compact JSON, including references, statement and type IDs, branch targets and all registers | `dc5e70856792d4dfd81e5b244bd02beb614192a4da6eae2b2bf24661bcb1099e` |

## Negative controls

```sh
python3 -IB tools/test_os_batch.py
python3 -IB tools/test_os_circuits.py
(cd checker && lake --wfail exe hc-os-batch --self-test)
```

The Python controls perturb every state register, hint operands,
site order, class identity, pointer progression and call pairing.
The Lean controls cover success, a failed inverse, absent observations,
wrong comparison data and truncated slices. The replay checker also
deletes individual cells from the first real fragment, shortens each
slice and changes the recorded exit. Acceptance of any such mutation
fails the run.

These checks give local execution evidence. They leave finished
contract coverage, public commitment to these bytes and correspondence
with deployed AIR constraints open. The circuit exclusions in the
contract checker remain in force.
