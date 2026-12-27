# Check the counter reader on literal bytes

Use this additional check when a proof consumer needs Lean to reduce the
source reader on the original counter. The proof supplies nine named
values. It leaves the existing checker's calculation of those values as
an explicit obligation.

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
worker, timeout and stack limits apply. The literal input module and the
reader reduction use a recursion limit of 32,768. The reduction has a
3,000,000-heartbeat elaboration budget.

For fast input and report controls alone, run
`python3 -IB tools/test_metered_counter_literal.py` with the pinned
Cargo fixtures installed.

Check the exit status. A successful result has format
`hc-counter-literal/v1`. The nested `composition` is the original counter
report. The additional fields separate the following evidence.

| Field | Meaning |
| --- | --- |
| `source_sha256` | Digests of the generated Lean byte list and three additional modules. The original Cairo and class hashes are in `composition.sha256`. |
| `theorems` | Seven additional kernel audits. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| `reader_with_supplied_names_kernel_checked` | Lean reduced the complete source reader with the nine supplied values. |
| `executable_name_values` | The existing checker evaluated those nine names and checked all equations. Values are decimal strings. |
| `original_reader_kernel_closed` | Always false for this format. A policy that requires a closed theorem for the original name function must refuse this report. |
| `serialized_artifact_binding` | The compiler and artifact checks that connect JSON files to Lean values run outside the kernel. |

## Use the theorem

The driver generates `CounterLiteralBytes.lean` from the 2,652 original
bytes as a list of unsigned decimal byte literals. It never generates
tokens, an intermediate tree or a proof from host execution.
In the VM toolchain import `MeteredCounterLiteralClass` and open
`MeteredCounter.Source.Literal` in the prepared proof directory.

* [`read_named`](../../tools/MeteredCounterLiteral.lean) reduces
  `Contract.readContract` to the exact four actions. It checks ASCII decoding,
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
  `Names HairyCairoChecker.Keccak.starknet`. This replaces an assumption
  about a complete reader run with nine explicit word equalities.

The four entry names are `constructor`, `get_counter`, `increase_counter`
and `decrease_counter`. The other names are `counter`, `other_contract`,
`CounterIncreased`, `CounterDecreased` and `decrease_allowed`. The proof
quantifies over **every** function for all other names. No unknown name
receives a trusted default.

The existing [checker](../../checker/HairyCairoChecker/SierraCasm/Keccak.lean)
uses a `while` loop for padding. In the VM Lean toolchain this expands to
a partial loop whose body the kernel cannot reduce. The
[executable check](../../tools/MeteredCounterLiteralNames.lean) evaluates
the nine equations separately. Its output never enters the proof.
The literal theorem uses Lean 4.23.0-rc2 with the same compatibility
extraction as the original composition. The original source lemmas are
also checked against the full HC specification under Lean 4.37.1.
This additional check does not establish general compiler correctness,
raw JSON decoding in the kernel, network deployment or mainnet gas.
