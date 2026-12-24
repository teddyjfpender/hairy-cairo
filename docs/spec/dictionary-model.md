# Dictionary lifecycle and write-once memory v1

The [Quint model](../../conformance/dictionary-model/dictionary.qnt) generates
two dictionaries whose entries can be open at the same time. Each history
allocates both dictionaries, opens and closes six entries, then squashes
both dictionaries. Allocation address order and finalization order vary
independently. Keys range from 0 to 2 and stored values from 0 to 5.

The [Lean adapter](../../tools/check_dictionary_model.lean) checks each
history against the existing Sierra definitions. It computes the expected
return data and compares the native and upstream results separately.
The adapter lives outside the trusted checker.

## Reproduce

Run the offline test from the repository root after building the spec
library. The recorded run uses Python, Lean and the checked-in fixtures.

```sh
python3 -I tools/check_dictionary_model.py
```

For a fresh replay, use the [pinned Quint installation](host-assurance.md#reproduce),
the Cairo 2.22.0 corelib and the built compiler and runner executables.

```sh
python3 -I tools/check_dictionary_model.py \
  --quint build/host-assurance/node_modules/.bin/quint \
  --hc rs/target/release/hc \
  --hs "$(cd hs && cabal list-bin --offline hc-hs)" \
  --oracle rs/target/release/hc-oracle \
  --runner build/runners/release/o2-run
```

The `--quint` option works independently of the four compiler and runner
options. It typechecks the model and regenerates 12 ITF traces with Quint
0.35.0, the TypeScript backend, invariant `safe`, seed 120 and 16 transitions
per trace. The [driver](../../tools/check_dictionary_model.py) checks each
projected event against [the recording](../../conformance/dictionary-model/traces.json).
The recording binds the model and generated source bytes by SHA-256. The
driver separately pins the complete recording.

## Checked obligations

| Stage | Evidence |
| --- | --- |
| Allocation | [Allocation and ArenaContract](../../spec/HairyCairoSpec/Sierra/Libfuncs/Dictionary.lean) check arena snapshots and starts. The contract lets an empty segment share its start; the adapter reserves separate intervals, so it requires distinct starts. It also tests non-overlap of the two reserved 18-cell intervals. |
| Access | Each pending entry carries its actual `Open` observation and `dictGet` relation. Its dictionary becomes available again only after `Close` and `dictFinalize`. Address continuity and the previous value are checked against the chronological `History`. |
| Finalization | [Finalize](../../spec/HairyCairoSpec/Sierra/Libfuncs/Squash.lean) binds the arena counter, index and gap, dictionary start, terminal pointer and closing ordinal. The adapter separately enforces one-time handle consumption. |
| Regrouping | [Replay.complete](../../spec/HairyCairoSpec/Sierra/Dictionary/Replay.lean) reconstructs chronological history from the proposed index permutation. Every index is in range and occurs once. Accesses within a key retain their order. `History.unique` identifies the resulting map with the chronological one. |
| Summary | [Summary](../../spec/HairyCairoSpec/Sierra/Dictionary/Summary.lean) checks strictly increasing keys, exact coverage, untouched keys and records containing the key, zero and its final value. A touched key whose final value is zero still needs an output entry. |

The adapter builds a single [CASM memory](../../spec/HairyCairoSpec/Casm/Memory.lean)
for the entire history. The initial header occupies cells 10–12. Four
arena snapshots occupy 13–24, the registration records 40–45, the
finalization index and gap witnesses 60–63, the dictionary regions
100–135 and the summary regions 200–217. All access and summary records
are three cells wide. A fresh allocation log cannot assign an address
twice, even with identical contents. Repeated reads and consistent
assertions about an existing cell remain legal in Cairo.

## Observations and limits

The 12 histories cover 72 accesses, including 26 repeated keys, 24
openings while the other dictionary has a pending entry and four
resets from a nonzero value to zero. The 24 squashes include four
empty dictionaries and produce 46 summary records.

The live driver generates a Cairo program per history using only operation
order, keys and new values. The program returns all previous values, both
lengths and every cell of both summaries, 234 observed values across the
suite. The driver checks the order of Sierra dictionary calls in both
programs, following the shared squash helper. It reassembles the native
VM input and compares it to the Rust CASM artifact, including hints.
It runs the native Haskell frontend and Rust CASM output through
`o2-run run --casm` and the upstream compiler through the runner's stock
lowering. Both execute on the same upstream VM with a budget of
`2^40`. The driver requires matching return values, gas consumed,
steps, builtin counts, memory holes and bytecode length.

Every run includes 396 negative controls, 33 per history. They cover
overlapping allocations, conflicting or repeated fresh writes, stale
entries and pointers, use after squash, double finalization, changed
arena witnesses, missing or reordered accesses, incorrect summaries,
and the same wrong answer from both compilers. Each control must fail
at its designated check.

The model uses a small, explicit relocated layout. VM comparison observes
the returned values and reported resources. It does not extract VM heap
addresses, prove the full squash range-check trace, validate arbitrary
hint witnesses or establish execution completeness. This is bounded
conformance evidence, with no change to production certificate scope.
