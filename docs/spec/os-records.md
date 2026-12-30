# Numeric builtin records on the December and historical OS runs

All **75,309 recorded output cells** matched cairo-lang on the [two disjoint
historical runs](os-replay.md). The PIEs omitted **20,029 output cells**. The
missing values matter when applying the [OS assumptions](os-assumptions.md)
to a complete memory. Each record had all of its inputs. The observations cover
36 blocks under the September 29 OS. The December 28 OS has a different hash.

## Historical results

The [checker](../../tools/check_os_records.py) reads the entire extent of each
of six segments, including gaps between call advances and cells used by the OS.
It attributes no individual row to a caller. The table counts records, including
one cell per range check. A zero is an empty segment.

| Segment | 15,627,902–907 | 15,630,654–683 | Complete across both | Partially assigned across both |
| --- | ---: | ---: | ---: | ---: |
| RangeCheck | 83,322 | 706,798 | 790,120 | 0 |
| RangeCheck96 | 0 | 44,430 | 44,430 | 0 |
| Pedersen | 4,766 | 51,680 | 56,446 | 0 |
| Poseidon | 740 | 9,282 | 2,836 | 7,186 |
| Bitwise | 60 | 2,770 | 0 | 2,830 |
| EC-op | 33 | 135 | 168 | 0 |
| **Total** | **88,921** | **815,095** | **894,000** | **10,016** |

Output coverage differs by lane. For example, only three of the 2,770 bitwise
records in the longer run contain even two outputs. Dropping sparse records
would discard all the bitwise comparisons.

| Outputs in memory order | Recorded in 6 blocks | Recorded in 30 blocks | Missing across both |
| --- | ---: | ---: | ---: |
| Poseidon lanes 0, 1, 2 | 740 / 206 / 206 | 9,282 / 2,630 / 2,630 | 0 / 7,186 / 7,186 |
| Bitwise AND, XOR, OR | 56 / 0 / 4 | 2,534 / 182 / 57 | 240 / 2,648 / 2,769 |

## What the checker establishes

The input is a trusted local PIE. Match its SHA-256, program hash, heights and
step count to the [secure replay](os-replay.md#reproduction). The reader checks
the stripped program hash, selected instructions, ordered segment metadata and
instance counts. The historical profile also requires a pinned archive digest,
height pair and step count. Snapshot mode verifies the pinned program identity.
The first and last heights come from output cells 2 and 3. The first cell of
that pair gives the preceding height.

The reader streams segmented memory and checks address uniqueness and field
encoding for all tracked slots. Each segment size must equal its reported count
times its width. A missing input, missing range cell, pointer in a numeric slot
or disagreement at any present output fails the check. Missing outputs remain
distinguishable from observed zeroes. The report separates complete, partially
assigned and input-only records and counts each output lane separately.

The reference computations use cairo-lang 0.14.3a3 independently of the Rust
VM used for replay. Python assertions must be enabled.

| Lean obligation | Finite comparison |
| --- | --- |
| Range checks and [`Contract96`](../../spec/HairyCairoSpec/Sierra/Libfuncs/Limbs.lean) | Run the range validation rules with eight or six 16-bit parts and check the corresponding strict upper bound. |
| [`bitwiseOutputs`](../../spec/HairyCairoSpec/Sierra/Libfuncs/Segments.lean) | Run the 251-bit deduction rule on both inputs. Also compare its three outputs with integer AND, XOR and OR in that order. |
| [`AirFns`](../../spec/HairyCairoSpec/Trust/Contracts.lean) | Evaluate `fast_pedersen_hash.pedersen_hash` on the pair and `poseidon_perm` on all three input lanes. For EC-op, check both points and the scalar bound and run `ec_op_impl` at the reference height for both output coordinates. |

For every absent output the corresponding reference result is a proposed field
value. Aligned fixed-width rows, distinct segments and separate input and output
slots give disjoint locations for these proposals. Each segment's
`candidate_fills_sha256` hashes just those proposed PIE words in increasing
offset order, with the tagged 8-byte address followed by the 32-byte value,
both little-endian. A complete segment has a null digest. The checker leaves the
archive untouched. This gives a candidate completion of the six numeric tables.
It provides no observation of those missing cells or guarantee of consistency with
all other trace, padding, memory or AIR constraints.

The comparison does not bind a concrete function to every Lean `AirFns`, prove
the natural-address lifts of every `Record`, authenticate an inner task of a
deployed proof or discharge the whole-segment premises of the OS chain.
AddMod and MulMod remain excluded. Their referenced batches have a
[separate checker](../../tools/check_os_batch.py).

## Reproduction

Use the pinned Python environment and the same archives as in the
[replay instructions](os-replay.md#reproduction). Run from the repository root.

```sh
python3 -I tools/test_os_records.py
"$work/env/bin/python" -I tools/test_os_records.py --reference
"$work/env/bin/python" -I tools/check_os_records.py --historical \
  "$work/15627902-15627907.zip" "$work/15630654-15630683.zip"
```

The [offline controls](../../tools/test_os_records.py) cover malformed addresses,
duplicates, holes, counts, fill order and every input and output position.
`--reference` also checks actual records at offset zero from the six-block PIE,
single-lane changes, range and bitwidth boundaries and invalid EC-op inputs.
For a matching December PIE omit `--historical`. The six-block archive fails
that program check. Adding `--require-complete` in historical mode rejects the
same archive at missing Poseidon offset 10. This stricter option requires every
output cell to be present.

## Which memory the checker uses

`hc os replay --lean` checks the sparse memory, including holes.
`hc os verify` additionally computes a finite table using the pinned
reference functions. The table carries segment indices, offsets and expected
outputs. The [Lean reader](../../tools/check_os_trace.lean) reads inputs from
the CPU memory, rejects conflicting entries for identical inputs, compares
every observed output and fills only missing builtin outputs in a separate
array. It rejects a missing input, duplicate or misplaced row, incorrect
arity, noncanonical value or trailing data. The report names the number
of fills and the SHA-256 of this reference file.

The CPU check, frame recovery and modular references use the **original**
sparse array even with `--records`. A second check compares every cell
of the proposed array with the original. Its extent must be unchanged
and below the field modulus. An absent cell may become present only at
an output offset inside a complete Pedersen, Poseidon, bitwise or EC-op
record. Deletion, replacing an observed zero, filling an input and filling
an unrelated hole all fail. This check restricts *where* a change may be
made. The ordinary instance checks separately test its value.

[OsOutputCompletion.changed](../../checker/HairyCairoChecker/Starknet/OsOutputCompletion.lean)
proves this restriction for every field address. `extendsSparse` gives
agreement on all observed values and `total` gives agreement after a
default is chosen. [OsTraceExtension.replay](../../checker/HairyCairoChecker/Starknet/OsTraceExtension.lean)
transports the successful executable step check across that extension,
including the Blake word reads. This is how the same CPU rows are justified
on the proposed array without decoding every instruction twice. The
[controls](../../tools/OsOutputControls.lean) try every offset in adjacent
records, endpoints, changes in extent and changes to observed cells.

The reader also checks the pointers, modular batches and ordinary instances
on the proposed array with field-address aliasing. The
[allSegments theorem](../../checker/HairyCairoChecker/Starknet/OsObserved.lean)
combines the checks for the five ordinary kinds and the two modular ones.
Lean computes bitwise and range bounds directly. Pedersen, Poseidon and EC-op
use the finite table on the observed inputs. Neither the table nor the kernel
theorem establishes that the deployed AIR enforces those functions or that
an accepted proof admits this completion. Other memory holes remain absent.

### Existence and uniqueness on the observed segment intervals

A conditional per-pointer contract says what a matching record must
compute. It may be true when there is no record to read. In verification
mode the [numeric row check](../../checker/HairyCairoChecker/Starknet/OsNumericRows.lean)
also requires the following evidence.

* `ranges` gives an actual value below the appropriate bound at every
  original RangeCheck and RangeCheck96 address.
* `extent` proves that the ordinary segment stops at a complete record
  boundary. `instance_at` gives the unwrapped address, original input tuple
  and a concrete `Builtin.Record` with the required outputs at that address.
* `unique` compares two candidate arrays on the same original memory,
  schedule and functions. For a changed address the output position fixes
  its record. Both checks read the same original inputs there, so the output
  tuples coincide. The resulting sparse memories agree at every address,
  including addresses reduced modulo the field prime.

This comparison fixes the four functions, including the supplied tables.
Changing the tables can change a proposed value. The result does not
identify a table with the deployed prover or select a value for a hole
outside those output lanes.

### Does the upstream VM accept the same execution after filling the outputs?

Yes, for [all ten December archives](os-replay.md#december-replay).
The [comparison](../../tools/check_os_completion.py) appends exactly the
proposed output cells to a temporary copy. It checks the six ordinary
record families again with every output required. It then runs the pinned
VM on both files and compares the unrelocated PC segment, PC offset, AP and
FP at every step. All 9,493,650 rows matched byte for byte.

| Segment | Records | Observed outputs checked | Proposed fills |
| --- | ---: | ---: | ---: |
| RangeCheck | 495,564 | 0 | 0 |
| RangeCheck96 | 20,865 | 0 | 0 |
| Pedersen | 20,060 | 20,060 | 0 |
| Poseidon | 2,593 | 3,791 | 3,988 |
| Bitwise | 1,893 | 1,893 | 3,786 |
| EC-op | 84 | 168 | 0 |
| **Total** | **541,059** | **25,912** | **7,774** |

Both range families have inputs only. The proposed fills cover every
missing output of 1,994 partial Poseidon and 1,893 partial bitwise records.
Each report pins the original archive, runner, proposed bytes and common
trace digest under `local_completion`. The copies are discarded. The original
archives all fail the complete-output requirement. The prover's memory
remains unknown. Run the [offline regression](os-replay.md#offline-check)
with both binaries to repeat the ten comparisons, or check one file.

```sh
"$work/env/bin/python" -I tools/check_os_completion.py --runner "$runner" \
  conformance/starknet-host/os-20217068.zip
```

### A separate total memory for the class theorem

The [finished-call theorem](../../checker/HairyCairoChecker/Starknet/OsCalls.lean)
requires every address to have a value. After the checks above, `hc os verify`
also tests the range, pointer and ordinary segment predicates with zero at
every remaining hole. This extra choice is recorded in
`lean_memory.additional_chain_check_default`. It leaves the observations,
the candidate reference outputs and the missing-output counts unchanged.
Modular checks still use the array before this default. A missing header,
offset or limb therefore cannot pass by reading a default zero.

In [OsObserved](../../checker/HairyCairoChecker/Starknet/OsObserved.lean),
`extendsImage` proves the total memory agrees with every present cell.
`runToHalt` uses `Casm.Step.mono` to lift a checked CPU interval to that
memory. `totalSegments` transports both modular contracts and supplies the
ordinary rules there. Given the other call premises, `sound` applies
`Certified.sound_in_chain` with the same memory, call, start and end.
The default is a choice for a local execution witness. It says nothing
about what a prover placed in missing cells.
