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
"$os_python" -IB tools/check_os_circuits.py --class-hash "$class_hash" \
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
command fails. The class and trace projection, relocation and call
attribution in this command are Python checks. Its Lean phase consumes
only the projected records. The parent call's full dispatch proof is
a separate conditional theorem.

Add `--lean` for the complete CPU and dispatch checks on the same
replay. In this mode the Lean frame records must match the segmented
reader, including the ten validation rows and both pointer vectors.
The report separates the local evaluator step count (`steps`) from
the entire run (`all_steps`) and the full trace check (`lean_steps`,
zero in the default mode).

In the December block 20,217,010 replay, zero-based call 7 of 49
contained all 45 pairs of batches. The 45 evaluator fragments visited
18 distinct Sierra statements and 11 circuit types. Their 990 steps
used 2,419 AddMod and 2,286 MulMod rows, including 55,238 cells in
the arithmetic projection. Adding the code and execution cells gave
56,451 distinct observations. The unrelocated trace contained
1,989,722 steps and had SHA-256
`3bdf781e9a0ae0acf89852cb01e015500a4edf941e32cf474a0f45a154f33ebc`.

## Negative controls

```sh
python3 -IB tools/test_os_batch.py
python3 -IB tools/test_os_circuits.py
(cd spec && lake env lean --run ../tools/check_os_batch.lean --self-test)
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
