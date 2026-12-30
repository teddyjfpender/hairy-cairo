# Check the counter reader on literal bytes

Use this check to bind the original 2,652 Cairo bytes and the nine name
calculations to the typed four-entry counter. The v2 driver requires the
actual reader on those bytes in both Lean kernels. The separate compiler
checks still bind the JSON artifacts.

## Run the check

Prepare the tools and original inputs as in
[Check the original stateful counter](metered-counter-source.md).
Run from the Hairy-Cairo checkout.

```sh
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
export HC_CAIRO_VM_LEAN=/path/to/cairo-vm-lean
HC_CHECK_JOBS=1 LEAN_NUM_THREADS=1 \
  python3 -IB tools/metered_counter_literal.py >counter-literal.json
```

The command takes the same path options as
[`check_metered_counter_source.py`](../../tools/check_metered_counter_source.py).
It performs the original builds and compiler checks in a new temporary
directory. An old receipt cannot satisfy the command. The original check's
worker and stack limits apply. Reader jobs have a 900-second timeout per module. The literal input module and the
reader reduction use a recursion limit of 32,768. The reduction has a
3,000,000-heartbeat elaboration budget.

To isolate the source work, build the HC specification and install both
Lean toolchains. The following commands do not require a VM checkout or a
compiler build and cannot issue a class certificate.

```sh
python3 -IB tools/check_counter_reader.py --names-only
python3 -IB tools/check_counter_reader.py
```

Both commands check the actions, the actual selector calculation and
eight source mutations in each toolchain. Only the second command also
reduces the reader at the literal byte list. Each requires the original
Cairo 2.22.0 Cargo fixture. For fast input and report controls alone, run
`python3 -IB tools/test_metered_counter_literal.py` with the pinned
Cargo fixtures installed.

Check the exit status. A successful result has format
`hc-counter-literal/v2`. The nested `composition` is the original counter
report. The additional fields separate the following evidence.

| Field | Meaning |
| --- | --- |
| `source_sha256` | Digests of the generated Lean byte list and seven additional modules. The original Cairo and class hashes are in `composition.sha256`. |
| `theorems` | Fourteen additional VM kernel audits. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| `native_theorems` | Ten native kernel audits including the nine equations and acceptance of the literal bytes. |
| `reader_with_supplied_names_kernel_checked` | Lean reduced the complete source reader with the nine supplied values. |
| `executable_name_values` | The existing checker evaluated those nine names and checked all equations. Values are decimal strings. |
| `original_reader_kernel_closed` | A successful v2 run requires `closed`, with no remaining reader premise. The v1 conditional result cannot serve as this evidence. |
| `serialized_artifact_binding` | The compiler and artifact checks that connect JSON files to Lean values run outside the kernel. |

## Use the theorem

The driver generates `CounterLiteralBytes.lean` from the 2,652 original
bytes as a list of unsigned decimal byte literals. It never generates
a proof from host execution. To limit memory, the kernel checks
[the 474 tokens](../../tools/MeteredCounterTokens.lean) against those bytes
and [the syntax tree](../../tools/MeteredCounterTree.lean) against both
the parser and the round-trip printer. These are intermediate proof
targets. Changing either breaks the corresponding equation.
The [elaboration proof](../../tools/MeteredCounterElaborated.lean) checks
the name, program, length and absence of unread components before
combining four individual action equalities.
In the VM toolchain import `MeteredCounterLiteralClass` and open
`MeteredCounter.Source.Literal` in the prepared proof directory.

* [`read_named`](../../tools/MeteredCounterLiteral.lean) reduces
  `Contract.readContract` to the exact four actions. It checks conversion from bytes to characters,
  tokenization, parsing, round-trip printing and elaboration, including
  the callback branch that cannot succeed in the empty registry.
* [`linked`](../../tools/MeteredCounterLiteralClass.lean) binds those actions
  to the exact typed class, including bytecode, dispatch and system sites.
  `dispatch` shows that every entry kind and selector occurs in reverse
  source order. The result includes admission, successful receipts,
  rollback, preservation and command histories under the
  [original restrictions](metered-counter-source.md). In particular,
  decrease assumes an empty deployment registry.
* `original` gives the original `Correspondence bytes` theorem under just
  `Names HairyCairoChecker.Keccak.starknet`.
* [`names`](../../tools/MeteredCounterNameProof.lean) proves those equalities
  by kernel computation. `reader` supplies them to `accepted`. Finally
  `closed` applies `original` to `names` in the VM kernel.

The four entry names are `constructor`, `get_counter`, `increase_counter`
and `decrease_counter`. The other names are `counter`, `other_contract`,
`CounterIncreased`, `CounterDecreased` and `decrease_allowed`. The proof
quantifies over **every** function for all other names. No unknown name
receives a trusted default.

The [checker](../../checker/HairyCairoChecker/SierraCasm/Keccak.lean)
uses total folds for padding, absorption and permutation. The nine
computations use the checker's own UTF-8 conversion, 24 rounds and
250-bit truncation. Each equality is checked separately to limit the
memory needed by conversion. The
[executable cross-check](../../tools/MeteredCounterLiteralNames.lean)
evaluates the same calculations. Its output never enters a proof.
The literal theorem uses Lean 4.23.0-rc2 with the same compatibility
extraction as the original composition. The original source lemmas are
also checked against the full HC specification under Lean 4.37.1.
Both builds first compile the same bytes of `Keccak.lean` into their
private import directories. A previously built checker can contain a
selector definition that runs but cannot reduce in the kernel. The
driver uses the fresh module for the source lemmas and all nine name
equations. The remaining imported HC and upstream libraries still
require a prepared build.
This additional check does not establish general compiler correctness,
raw JSON decoding in the kernel, network deployment or mainnet gas.

## Reference run

A resumed kernel build of the original example checked
`MeteredCounter.Source.Literal.closed` with `propext`, `Classical.choice`
and `Quot.sound`. The source and class composition recorded 19 source
declarations and 38 VM declarations. The literal step recorded 10 and
14 more, respectively. All nine names were computed on both toolchains.

The canonical v2 JSON, without the terminal newline, had SHA-256
`230948603b7a5b8a225bd48ed21fa2a2a8b1d74ef6630f2842653f88a6e9e827`.
Use this value to compare an independently generated result.

The run reused source-matched objects after an interrupted build,
recompiled the typed class and checked the source composition. It then
rebuilt the selector privately, rechecked the native actions and eight
source refusals, and ran the literal proofs. The class instance, costs
and eight artifact digests matched two compiler preflights. Reproducing
the complete command and policy verdict in two fresh worktrees remains
a separate acceptance test.
