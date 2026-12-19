# Binding serialized Starknet classes to checked artifacts

[The offline class check](../../tools/check_class_binding.py) compares a
submitted Sierra class and compiled class with a separately selected
original, then runs the Lean verifier on the selected metered lowering.
The resulting `hc-class-binding/v1` report binds the exact serialized
class bytes to the fresh verification inputs. The class comparison is a
Python check. The Lean theorem covers the conditional Sierra lowering.

## Approved inputs and replay

For an individual pair, select an approved original independently of the
candidate. Approval of its ABI, contract identity and intended functions
is a caller responsibility. Supply the original bytes, both submitted
classes and the directory of selected evidence.

```sh
python3 -I tools/check_class_binding.py \
  --oracle rs/target/release/hc-oracle \
  --checker checker/.lake/build/bin/hc-check \
  --target-cairo 2.22.0 \
  --approved-class reviewed/contract_class.json \
  --candidate-class candidate/contract_class.json \
  --compiled-class candidate/compiled_contract_class.json \
  --evidence selected \
  --report build/class-binding.json
```

The selected directory must contain all six files.

| File | Role |
| --- | --- |
| `input.sierra.json` | Exact versioned program from decoding the approved class |
| `input.entries.json` | Entry statement to budget map |
| `gas-costs.json` | Pinned local costs and entry budgets |
| `gas-meta.json` | Gas amounts for the selected program |
| `casm.json` | Instruction descriptions, rendered hints and signed words |
| `cert.json` | Sierra-to-CASM certificate for those artifacts |

To replay, repeat the same command with `--replay build/class-binding.json`
in place of `--report build/class-binding.json`. The verifier must run
again and the whole recomputed report must agree. A supplied compiler
receipt has no authority here. The report includes SHA-256 digests of
both executables, so updating either executable requires review of a
fresh report. A failed check produces no replacement report. Only use
a report after a successful check of the current inputs.

## What is compared

1. The checker snapshots the approved and submitted bytes. It refuses
   duplicate JSON keys, non-integral numbers and unknown envelope fields.
   It requires the submitted Sierra class to equal the approved bytes,
   including debug data, ABI and entry tables.
2. The pinned `hc-oracle` decodes and repacks the approved class.
   The Sierra field stream, class version, ABI and entry tables must
   survive this round trip. Repacking explicitly clears debug information,
   which remains bound by the original byte comparison.
3. For each external, constructor and L1 handler entry, the check obtains
   the selector from the ABI name through the Sierra assembler's named
   user type ID encoding. Both use the low 250 bits of Keccak-256.
   This is a separate path through the same pinned oracle. Entry selectors
   must be ordered, unique within their kind and cover the ABI entries.
4. Each selector must map through the original function index and Sierra
   entry statement to the same PC in the certificate's function table,
   statement table and compiled entry. The offset must identify an
   instruction. Builtin names and order must agree with the Sierra
   signature. Entry statements must carry the pinned 10,000-unit budget.
5. The fresh class wrapper must match the compiled prime, compiler
   version, all bytecode, segment lengths, entry data and complete
   structured hints. Every signed word of the selected CASM must reduce
   to the corresponding canonical field word. Each function PC must
   begin a segment. If the submitted class carries Python hints, their
   full strings including multiline whitespace must match the hint blocks
   in the selected instruction text. The checker never executes hint text.
6. The selected instructions and words must match a fresh pinned lowering.
   The selected inputs are passed to `hc-check sierra-casm-complete`
   with `--meta`, `--costs` and `--json`. Success requires a complete
   metered kernel result, proof scopes and matching input digests for
   Sierra, CASM, certificate, costs and metadata.

The output also records the original, submitted and compiled byte digests,
the ABI and structured hint digests, the entry mapping, the field-word
digest and the complete checker receipt. The field digest uses the
concatenation of 32-byte big-endian words. Digests of JSON substructures
use sorted keys and compact JSON. These SHA-256 identifiers are local
evidence identifiers. They do not establish a Starknet class hash.

## Pinned offline controls

Run from the repository root with the oracle and checker binaries built
and the locked crates in the local Cargo cache.

```sh
python3 -I tools/check_class_binding.py \
  --oracle rs/target/release/hc-oracle \
  --checker checker/.lake/build/bin/hc-check \
  --report build/class-binding-222.json
python3 -I tools/check_class_binding.py --target-cairo 2.19.6 \
  --oracle rs/oracle-219/target/release/hc-oracle-219 \
  --checker checker/.lake/build/bin/hc-check \
  --report build/class-binding-219.json
```

With no individual class arguments, the check locates the release's
`cairo-lang-starknet` fixtures using locked offline Cargo metadata.
[The checked-in serialized byte digests](class-binding-fixtures.json)
pin both files in every pair. The existing
[2.22.0](../../bench/backend/profiles/2.22.0/starknet.json) and
[2.19.6](../../bench/backend/starknet.json) inventories independently
pin the decoded Sierra and field words. This mode regenerates the
metered evidence from the approved original using the pinned oracle.

| Cairo | Pairs | Entries | Sierra statements | Words | Hint PCs | Rejections |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2.22.0 | 17 | 116 | 39,637 | 63,276 | 2,246 | 26 |
| 2.19.6 | 17 | 116 | 40,071 | 62,556 | 1,944 | 26 |

Controls include swapped packages and evidence, changed ABI and function
indices, altered selectors, shifted offsets, corrupted hint payloads at
unchanged PCs, and a changed certificate implementation that must fail at
the verifier. One test changes the wrapper and submitted word together.
The separate check against the selected field words must still fail.

## Remaining assumptions

The reviewed original, selected tools and local dependency cache are
trusted inputs. The binder supports the pinned class format, flat positive
segment lengths and ordinary ABI entry names. It leaves ABI serialization
semantics, behavior of the original functions, system calls and external
builtin contracts outside its guarantee. Every proof scope from the
underlying receipt remains in effect. The local binder establishes neither
total execution nor source equivalence. No network request, deployment,
on-chain identity verification or production authorization occurs.
