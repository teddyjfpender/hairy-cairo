# Recovering the calls in a December OS trace

Use the [replay checks](os-replay.md) to test a proposed schedule against the
relocated registers and memory. A replay concerns one supplied CPU trace.
It does not identify that trace with a deployed proof. Matching a specific
class entry takes an additional check.

## Which rows belong to a call

A window starts on the first contract instruction. Its length counts the
transitions through the return. The first row back in the OS is outside the
window. Program counters (PCs) here include the relocation by one. The OS
occupies addresses 1 through 16376.

[OsWindows.check](../../checker/HairyCairoChecker/Starknet/OsWindows.lean)
checks that the windows are nonempty, ordered and separated by OS instructions.
It scans the gaps and checks the registers on both sides of each boundary.
`coverage` says that every instruction row outside the OS belongs to
some window. It excludes the terminal register state.
`valid` gives each window's actual first registers and first return.
[OsWindows.unique](../../checker/HairyCairoChecker/Starknet/OsDispatchUnique.lean)
then fixes the whole list. The first uncovered contract instruction forces
the first start. The first return to the OS forces its end. Apply the same
argument to the rest of the list, including the case of no calls.

The common premises are a CPU trace, the
[setup check](../../checker/HairyCairoChecker/Starknet/OsDispatch.lean),
the window check and
[validCalls](../../checker/HairyCairoChecker/Starknet/OsDispatchCalls.lean).
Setup checks the relevant program fragments and the initialization and
closing rows. Every window must pass its own dispatch check. These checks
do not filter on the result of the call.

## Which slots belong to a call

Let `s` be the number of selected names and `j` a zero-based position in
that list. FP means the frame pointer at contract entry. AP means the
allocation pointer just after the contract returns. Each offset below is
a signed cell offset. The Cairo 0 context pointer is read from the caller
frame and passed in the slot at FP minus five.

| Path | Input selector PC | Dispatch PC | Return PC | Input address | Output address |
| --- | ---: | ---: | ---: | --- | --- |
| [Cairo 1](../../spec/HairyCairoSpec/Trust/OsInvocation.lean) | 6906 | 6919 | 6920 | `FP + j - s - 6` | `AP + j - s - 5` |
| [Cairo 0](../../spec/HairyCairoSpec/Trust/OsLegacyDispatch.lean) | 8890 | 8907 | 8908 | `context + 1 + j` | `AP + j - s - 2` |

The [Cairo 0 entry proof](../../spec/HairyCairoSpec/Trust/OsLegacy.lean)
places the syscall pointer in the first context cell. Selection fills the
following cells. Both branches use the same initialized name table.
[OsDispatch.all_shapes](../../checker/HairyCairoChecker/Starknet/OsDispatchShape.lean)
gives a strictly increasing sequence of indices into its ten rows. This
excludes repeated or reordered labels. A tracked port is present exactly
when its row occurs. Its two offsets are forced by that unique position.
The tracked ports are range check, Pedersen, bitwise, EC op, Poseidon,
range check 96, AddMod and MulMod. ECDSA and segment arena take part in
the order check but have no tracked port here.

The selector determines the places to read. The compiled return and
update proofs relate those reads to the input and output pointer vectors.
A label and offset match alone would not establish the pointer equalities.

For a Cairo 1 entry,
[OsDispatchAbi.identified](../../checker/HairyCairoChecker/Starknet/OsDispatchAbi.lean)
adds a separate `matchesEntry` check against the expected Sierra ports and
start registers. It gives the class theorem's entry condition. This step
still needs the chosen class and its placement. It does not certify a
Cairo 0 entry.

## How many CPU rows each call occupies

[OsDispatch.budget](../../checker/HairyCairoChecker/Starknet/OsDispatchBudget.lean)
counts the following transitions. Let `k` be the length of the contract
window. The continuation column charges one instruction at the caller.

| Path | Input through dispatch | Contract | Return to update | Update at PC 1502 | Continuation |
| --- | ---: | ---: | ---: | ---: | --- |
| Cairo 1 | `167 + s` | `k` | 16 | `347 + s` | 1 at PC 6936 |
| Cairo 0 | `166 + s` | `k` | 17 | `347 + s` | 1 at PC 8924 |

The return and update proofs locate the actual registers at both cuts and
give all ten validation rows. The first later contract instruction must be
past the preceding continuation. Its selector starts at most 177 steps
earlier. The preceding update takes at least 347 steps and never visits
either selector entry PC. The later selector therefore starts after the
preceding continuation. This is why summing the charges cannot count a row
twice.

Each charge is `k + 531 + 2*s`. The initialization index plus one plus the
sum of all charges is at most the closing index. Since `k ≥ 1`,
`OsDispatch.call_limit` gives a strict lower bound on the closing index
of `init + 532 * number_of_calls + 2 * sum_of_selected_counts`. These are
CPU rows. The argument supplies neither gas prices nor a public step bound.

## What an alternative parse can change

[OsDispatch.unique_visits](../../checker/HairyCairoChecker/Starknet/OsDispatchUnique.lean)
compares two accepted parses of the same memory and registers, even when
their proposed setup cuts differ. Reconstructing a frame uses just its
window and memory. It searches at most ten names per tracked port. The
result agrees on the entire call, both register triples, all tracked ports,
the starting row and the number of transitions.

The dispatch comparisons interpret the input vector, output vector and
count addresses as Cairo field elements. Thus the basic result compares
these three addresses modulo the field prime. With the
[cursor order check](../../checker/HairyCairoChecker/Starknet/OsDispatchChain.lean),
`unique_at` gives equality of the natural count addresses too. When both
vector addresses in each parse are below the prime, `unique_frame` gives
equality of the raw frames.

With the chain checks on both parses,
[OsDispatch.schedule_unique](../../checker/HairyCairoChecker/Starknet/OsDispatchAgreement.lean)
also fixes the assigned endpoints, the range split, every in-bounds
handoff and every count address. For each tracked segment, consecutive
pointers determine the count of whole OS instances because the width is
positive and the gap check compares natural addresses. This includes the
first and last gaps. In the absence of calls, there is just one gap.

This is agreement on a finite record. It gives no information about
schedule functions at unused indices, the individual operations inside a
gap, or the correctness of builtin outputs. No whole-instance AIR premise
is used to prove uniqueness.

## Checking the Sierra comparison with compiled labels

Run `make test-contract-class` to reproduce the host test. The
[local caller](../../bench/host/runner/src/chain.rs) executes six calls to
[balances.cairo](../../conformance/contract-class/balances.cairo) in one
memory. They run the constructor, a transfer, a digest, a transfer that
panics, a balance read and a bitwise mask.

The [class harness](../../tools/check_contract_class.py) reads the ordered
builtin names from the upstream compiler's CASM entry table by entry type
and selector. It encodes the ASCII bytes of each name as a big-endian
integer. The [Lean test](../../tools/check_contract_class.lean) reconstructs
the entry registers from the frame and code offset and replays each call to
its return. It passes these registers and the compiler's labels to
`OsDispatchAbi.signature`. All six comparisons passed, including the panic.
The test rejected 25 changes, each made separately.

| Change | Rejections |
| --- | ---: |
| Remove the class entry tables for one call | 6 |
| Increase the entry PC by one | 6 |
| Replace one compiled builtin label with zero | 13 |

Separate pointer tests rejected 8 changed boundaries, the base and stop
of each of four active segments. Those segments were range check, Pedersen,
Poseidon and bitwise. The tests also rejected 26 changed pointers, one
argument and one return for each of the 13 selected slots across the six
calls. The harness checks the changed slots against the upstream list in
order.

This fixture exercises the signature comparison on a custom caller.
It does not execute the December OS or supply the OS return PC and
caller frame that `matchesEntry` checks on a replay.
