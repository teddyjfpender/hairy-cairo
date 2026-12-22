# 0018 Certify the caller side of Starknet System records

- Status: Proposed
- Date: 2026-12-18

## Context

Starknet system calls have a CASM implementation and an external handler.
A proof that the caller supplies a particular selector does not establish
what the handler does with it. Previous checks on unclaimed statements
only verified necessary structural conditions. There are 27 syscall IDs
in the pinned Sierra version.

## Decision

Use the distinct registry implementation syscall_frame. The checker derives
the selector, argument widths and result widths from the concrete generic ID.
Reject unexpected generic parameters, invalid reference shapes and offsets
that exceed a signed 16-bit operand. The checker requires the complete
word sequence and the exact SystemCall hint at the computed instruction,
including its shifted System argument. Each hint citation belongs to the
statement containing that instruction. Duplicate and misplaced citations
are rejected.

The unconditional Lean theorem syscallFrameImpl_sound has a memory-backed
Sierra relation. It proves that the CASM caller establishes the exact request
in contiguous cells starting at the supplied System pointer. The request
contains the big-endian ASCII selector, the incoming gas and every argument
cell in order. The proof covers the updated gas read, the failure flag,
the response grouped into Sierra values and the advanced pointer. The
flag chooses the branch. A successful call reads its ABI-specific response.
A failed call reads a two-cell revert span. Either branch advances only by
the corresponding record length.

SystemCall.Contract is a separate premise for a particular external handler
at a given System pointer and external state. It requires that the segment
following a valid request stores that handler's response to the same gas
and arguments. Under this premise, syscall_result proves exact agreement
with the handler, including the branch, returned gas and data. The premise
is explicit in this theorem and absent from the unconditional record proof.
Starknet execution, gas policy, cryptographic operations inside the handler,
state transitions and the validity of referenced response segments all
remain external. This proof grants no authority to run a syscall on-chain.

## Reporting and verification

An ID's status of certified refers to its stated refinement. The optional
proof_scope field records these additional limits in libfunc.toml.

| Scope | Established | External or separate obligation |
| --- | --- | --- |
| external_system | Starknet call frame | Handler response and effects |
| external_debug | Trace flag or print buffers and a VM step with no results | Logging, host output and validity of the referenced span |
| external_air | Builtin record | Computation performed by the builtin |
| external_random | Finite initial EC point and its offset box | Sampling distribution and allocation freshness |
| external_circuit | Exact modular builtin records, branches and tokens | Modular equations and limb bounds require the corresponding segment contracts. Non-invertibility also requires strict comparison under ADR 0026. |
| external_rc96 | The addressed 96-bit range-check record | A valid RangeCheck96 segment |
| comparison_token | Actual shorter token or difference | Follow the v1 token to its final range check, with the equality limitation in ADR 0026 |
| external_arena | Arena counter update and indexed start | Bounded counters, address bounds, and only empty segments share a start with a later one |
| external_squash | Recursive finalization, grouped records, ordering and refund | Address and gas bounds, arena registration and actual range-check cells for the map theorem |
| external_dictionary | Key, adjacent heap cell, final value and pointer positions | Aligned, contiguous and consistent dictionary history |
| allocation | Shape or contents at the chosen pointer | Freshness and allocation policy |
| gas_metadata | Counter update at the supplied amount | Pricing inputs from ADR 0012 |
| deferred | Exact output after a checked consumer | Immediate discharge under ADR 0013 or returned group under ADR 0034 |
| external_boxed_guarantee | Word groups in a returned block | Direct entry needs a checked returned block for canonical bounds. A successful in-program caller supplies this proof under ADR 0034. |

The checker computes the counts for the actual implementations it checked,
independently of the producer and these metadata files. It also counts uses
of the standard range-check premise separately. A statement can contribute
to more than one count. The summary reports hint sites checked, as the
value of a hint can be immaterial or intentionally nondeterministic. A
complete scope means that the whole program passed the refinement kernel
for its stated relations, including the memory-backed ones. The common
premises on well-typed inputs, memory, range checks and code placement still
apply. Partial scope has the additional obligations described in ADR 0012.

Run tools/check_proof_scopes.py with hc-oracle, hc-check, hc and hc-hs. It checks
the reported scopes of genuine registry certificates against the metadata
on the corpus, then rejects changes to words, branches, argument cells,
selector, gas, segment references, response layout, hints and citations.
The older forgery recipes and baseline certificate bytes stay unchanged.

## Dictionary records

A new dictionary reads the three preceding arena cells. The code must
preserve the info pointer and finalization count, increment the allocation
count and return the start at the indexed info slot. The unconditional
theorem proves the equations as field operations. Dictionary.ArenaContract
states when they are exact natural computations. In the relocated heap an
empty segment has the base of the next one, so two info slots may hold the
same start, but only if the earlier segment is empty. This leaves arena management external.

A get checks the key at the actual effective address, returns the next
cell and advances past the third cell. A finalize checks the new value
in the cell immediately before its argument and returns the pointer
unchanged. The proof records the natural addresses and their relationship
to the field pointers. Canonical in-range addresses force the finalization
to line up with the third cell.

A history starts with zero at every key. Its inductive step requires a
contiguous three-cell record with the correct previous value and updates
only that key. Dictionary.Contract requires two adjacent prefixes of this
same history at the actual addresses of the get and finalize. Under this
assumption dict_result proves lookup and update. History.unique proves
that a prefix determines the abstract map. The no_skip, no_stale and
consecutive theorems rule out skipped or duplicated positions and stale
reads. The separate [squash theorem](0032-dictionary-squash.md)
derives these prefixes for every index of its registered input segment.
A standalone entry operation still requires its history contract.

Negative controls change the arena stride, segment pointer, key,
previous and new values, and final entry pointer. They remove or repeat
each dictionary hint and replay the first access at the second position.
These test the record checks independently of the consistency premise.

## Diagnostics

For a trace or print operation, the checker regenerates the exact hint
from the specialized declaration and input references. Evaluating the
arguments yields the declared trace flag or the supplied array's two
endpoints, including static pointer offsets. The single VM instruction
advances the PC by two words, leaves the registers unchanged otherwise
and supplies no return values. The checker reports external_debug. No
claim is made about a host log, whether printing terminates for arbitrary
pointers or what an operator sees. A cheatcode may supply unconstrained
values back to the VM and remains unclaimed.
