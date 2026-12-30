# Metered contract evidence

The [dispatch inventory](../../conformance/contract-coverage.json) covers 17 original
Cairo 2.22.0 contract classes and 116 constructors, L1 handlers and external entry points.
Each entry has its ABI name, selector, Sierra function and statement, implicit parameter
types, input and result layouts, CASM offset and builtins. The hashes identify the exact
files in [the pinned class pairs](class-binding-fixtures.json).

The default class certificate establishes conditional Sierra-to-CASM lowering.
All 17 classes refuse unique raw returns. The [minimal class](#exact-metered-return-family)
also passes a separate outcome check. It covers the empty return span and the
one-cell panic span. Decoding the word of that panic requires memory evidence.

## What the required claim returned

The [default CLI report](../../conformance/contract-checks.json) records the actual checks,
assumptions, digests of the six proof inputs and a digest of `class-entries.json`. Its inventory
digest identifies the exact 116 entry points. Each request included the original
compiled class. All 17 passed the bytecode, structured hint, segmentation,
version and entry checks and retained conditional lowering.

| Requested result | Accepted classes | First obstacle |
| --- | ---: | --- |
| Typed Sierra-to-CASM | 0/17 | `OBL-AUTO-TYPE` at statement 0 |
| Outcome Sierra-to-CASM | 1/17 | The other 16 refuse `OBL-AUTO-OUTCOME` at statement 0 |
| Whole contract | 0/17 | No whole-class prover installed in this build |

Without a class prover, the CLI grants zero whole-call proofs across the 116 entries. The first wrapper in
13 classes has a System pointer outside the inventory's scalar list. Two first encounter
Pedersen, one EcOp and one RangeCheck96. These observations locate the first
non-scalar implicit. They do not determine the compiler verdict.

There is another and weaker claim, [`finished-calls`](../certify.md#calls-of-a-contract). It covers only calls that end, says
nothing about whether a call ends, takes the replies of Starknet as given, and covers no message from L1. `hc certify` checks
it only on request, so this report does not have it. On request, `hc-check` accepts it for all entry points of 11 of these
classes, and for 99 of the 116 entry points ([the record](../../conformance/certify-coverage.json)). These are no whole-call
proofs. None of this counts for the table above or for `make require-contract-proofs`.

## Reproduce

With the [normal build prerequisites](../../README.md) and pinned dependencies ready,
run from the checkout root.

```sh
make test-contract-coverage
make test-contract-vm HC_CAIRO_VM_LEAN=/path/to/cairo-vm-lean
make require-contract-proofs
```

The first command runs the actual `hc certify CLASS --casm IMAGE --require contract-class --json`
for every class. It checks the reported identity and dispatch against the inventory. It writes
`contract-checks.json` under the Makefile scratch directory, with the class checks, input
digests, assumptions and separate fields for source, deployment and properties. A correctly
reported refusal passes this regression test. The last command requires typed, outcome and
whole-class acceptance on every class. **It should fail today.** Even a green result would
leave the separate source, deployment and application obligations.

The middle command consumes the interface from [Cairo VM Lean #235](https://github.com/starknet-innovation/cairo-vm-lean/pull/235),
failed storage requests from [#238](https://github.com/starknet-innovation/cairo-vm-lean/pull/238) and
failed events and the explicit deployment policy from [#243](https://github.com/starknet-innovation/cairo-vm-lean/pull/243).
Use [the tested VM revision](https://github.com/starknet-innovation/cairo-vm-lean/commit/b593422b1ea40b77bf76edc5851f33b8a2499483)
or a checkout with the same source closure. The [earlier tested VM revision](https://github.com/starknet-innovation/cairo-vm-lean/commit/476aef720e958770ad52decc80134d40c7382894)
had a different source pin.
It needs the pinned Scarb archive and executable from `make setup` and the external VM checkout with the pinned packages, upstream
formal proofs and Lean toolchain prepared as for `make test-cairo-vm-lean`. It rebuilds
the selected dependency closure and the shared ABI and journal modules into a temporary
directory using the VM's own toolchain. The VM source pin in
[check_contract_vm.py](../../tools/check_contract_vm.py) covers the transitive VM imports,
toolchain and Lake metadata. The comparison never grants a certification claim.
`make conform` runs the coverage gate by default. Setting `HC_CAIRO_VM_LEAN`
also runs the differential suite.

## Require a call proof

To relate the original counter source to exact VM receipts and arbitrary histories,
[check the composed counter theorem](metered-counter-source.md).

Use the original class and compiled class from the 2.22.0
`cairo-lang-starknet` crate and the prepared VM checkout described above.
Set `HC_ROOT` to the Hairy-Cairo checkout, `DATA` to the crate's `test_data`
directory, and put this build of `hc`, `hc-oracle`, `hc-hs` and `hc-check`
together on your path. The first run can take several minutes.

```sh
export HC_CLASS_CHECK="$HC_ROOT/tools/check_metered_class.py"
export HC_CAIRO_VM_LEAN="$VM_ROOT"
P="$DATA/minimal_contract__minimal_contract"
hc certify "$P.contract_class.json" --casm "$P.compiled_contract_class.json" \
  --require contract-class --timeout 1200 --json
```

This opt-in request requires the whole class. Keep `--casm` to bind a
supplied artifact. Omitting it checks only the generated image. The sole
entry is `empty`.
[The instantiated call theorem](../../tools/MeteredClass.lean) covers
every representable caller, address, storage state, budget and calldata
array under the Cairo 2.22.0 testing schedule. It characterizes the exact
receipt at **any** step limit, including nonexistence under the precharge.
[The history theorem](../../tools/MeteredHistory.lean) gives runs for
every finite list of funded calls at limit 4096 and world preservation
for any accepted history. Neither a trace nor honest hint execution is
a premise. Run `make test-metered-class HC_CAIRO_VM_LEAN="$VM_ROOT"` to
compare a fresh check against the [record](../../conformance/contract-minimal.json)
and exercise the six input mutations.

For the stateful class, require the [whole counter](../../tools/MeteredCounterClass.lean)
and select the getter independently by dispatch kind and canonical lowercase
hex selector. Supply both artifacts. The counter modules and shared HC
sources are pinned by their aggregate SHA-256 in
[metered_instance.py](../../tools/metered_instance.py). A changed or
missing dependency refuses the claim.

```sh
P="$DATA/new_syntax_test_contract__counter_contract"
S=external:0x3370263ab53343580e77063a719a5865004caff7f367ec136a6cdd34b6786ca
hc certify "$P.contract_class.json" --casm "$P.compiled_contract_class.json" \
  --require contract-class,contract-entry --entry "$S" --timeout 1200 --json
```

This requests `get_counter` with empty calldata, a u128 counter value and
any representable budget. There is no admission below 10,000. Otherwise the
unique receipt exists exactly when its step count fits the limit.

| Budget | Steps | Result | Gas charged |
| --- | ---: | --- | ---: |
| 10,000–14,479 | 20 | Out of gas before the read | 10,000 |
| 14,480–19,479 | 22 | Syscall out of gas at the read | 14,480 |
| 19,480 and above | 28 | Initial value, one read and two range checks | 17,840 |

Every getter receipt leaves the world unchanged. The other three methods
have separate proofs. Each admits calls starting at 10,000 and requires
enough steps for its precise outcome.

| Method | Semantics under the testing schedule |
| --- | --- |
| `constructor` | Withdrawal fails below 25,750. The first write fails below 30,750. The second fails below 35,750 and undoes the first. Otherwise both slots commit. |
| `increase_counter` | Withdrawal fails below 38,990. Reading fails below 43,990. Overflow panics before writing. A fitting sum needs 48,990 to write and 49,990 to emit. A failed event cancels the write. |
| `decrease_counter` | The deployment registry must be empty. Below 63,400 the withdrawal fails, below 68,400 the read fails, below 129,400 the call runs out of gas. Otherwise the callee is missing. All four cases restore the initial world. |

The [whole theorem](../../tools/MeteredCounterProgram.lean) covers dispatch
and arbitrary finite lists of typed commands at one address. The counter is
a u128 and the other address is below 2^251. All keys and values, including
shadowed ones, must be representable. Each prefix preserves these conditions.
The model predicts when a complete execution exists, constructs witnesses
when it does, and determines the public receipts for every accepted witness.
Panic discards writes and events. A second constructor is a legal model command.
Deployment ordering, malformed ABI inputs and a live callback are outside the claim.
Run
`make test-metered-getter HC_CAIRO_VM_LEAN="$VM_ROOT"` to reproduce
the [class and entry record](../../conformance/contract-getter.json).

For a concrete example, set `HC_COUNTER_CASE` to the absolute path of a
JSON file containing the following array before invoking the command above.
The adapter additionally runs the checked class in the private build.

```json
[{"address":"77","counter":"7","other":"42","calls":[
  {"entry":"constructor","caller":"33","calldata":["11","42"],"budget":"35749","step_limit":4096},
  {"entry":"get_counter","caller":"33","calldata":[],"budget":"19480","step_limit":4096}
]}]
```

The `contract-class` receipt adds `session`. Look for a tentative 11, a
panic, a restored 7 and a readback of 7. At 35,750 the readback is 11.
Requests are independent, with at most 8 scenarios, 32 calls in total and
64 KiB. Use canonical unsigned decimal strings for words and u64 gas,
and a u64 integer step limit. A `blocked` result identifies the first
call lacking admission or steps. The remaining suffix has no receipts.
The class theorem is independent of these examples.

Check exit zero, `required[].reached` and the matching check under
`units[0].checks`. The `contract-entry` receipt uses `hc-entry-check/v1`.
Its sole `entries` row names the function ID, statement, offset, theorem,
input domain and premises. The image digest is `image_sha256`. The
`contract-class` receipt retains the other rows, the six input digests,
the history decision, the VM source pin and the Lean source digests and
assumption lists under `proof`. A partial result has a nonempty
`together` or an uncovered row. A top-level adapter `ok` alone is never
a class claim.

The recorded opt-in examples together cover five scoped entry theorems
out of 116. Both classes have joint model theorems. Neither
example changes the compiler counts. No class has all three required
checks. No source, deployment or named application property is counted.
`tools/test_contract_proofs.py` checks the recorded scope and denominators.
Use `make require-contract-proofs` with both environment variables above
to measure the full inventory afresh. Read the `coverage` section of
`contract-checks.json` even when that command exits nonzero. The field
`scoped_vm_entry_theorems` counts individually named domains in bound
receipts. `all_three_classes` requires typed, outcomes and class-model
acceptance for the same class. `entries_in_those_classes` counts only the
entries of such classes.

The adapter rebuilds the pinned VM source closure in a private directory
and checks an instance against every bytecode word, dispatch row, nominal
wrapper signature and normalized system site. Lean checks the exact
class literal and audits the exported theorems. A wrapper signature
check (`CheckedClass.typed`) concerns the dispatch ABI. The baseline
lowering check still permits an ill-typed Sierra operation. The external reader,
build and testing-model assumptions are [explicit](../assumptions.md#metered-call-prover).
`--reject-external` refuses these claims. Only a separate Sierra check
can add a `typed` or `typed-family` result. Lowering and VM execution are separate
checks, with no proved compiler refinement between them. The source,
deployment, network gas schedule and application intent remain outside
these claims. [ADR 0074](../adr/0074-checked-class-claims.md) explains
the acceptance boundary.

### Pair a counter with a Boolean policy

The separate [callback theorem](../../tools/MeteredCounterPolicyProgress.lean)
checks the original decrease entry with either of two fixed 70-word
policies. `MeteredCounter.Callback.exact_funded` gives both directions of
the claim. `Ready` suffices to construct a pair. Every accepted pair has
the predicted parent and child receipts and leaves the policy world
unchanged. The caller supplies distinct contract addresses, representable
worlds, a u128 counter and amount, enough steps for both frames, and an
initial u64 budget of at least 129,400. The child receives the initial
budget less 119,400 and spends 1,570 in 16 steps.

The [source adapter](../../tools/MeteredCounterPolicySource.lean) adds
`MeteredCounter.Source.Live.source_pair`. It connects the original bytes
and both selectors to the paired theorem. It maps the complete parent
journal to the exchanges consumed by the source action. No bit is
supplied as evidence of a reply. The policy choice selects a concrete
callee image and the child must execute it. This checks the original
caller and two specific deployments in the testing ABI. It does not
derive the registry from authenticated state or make the general SDK
counter policy accept a nonempty registry. The driver now needs both
Lean toolchains and the source setup in [the reader guide](metered-counter-source.md).

The [schedule](../../tools/MeteredCounterPolicySchedule.lean) takes a list
of callers, amounts, gas budgets and two step limits per call. The initial
worlds, counter address and Boolean policy stay fixed at the start of the
test. Each subsequent request uses the worlds published by the previous
pair. `admitCalls` needs only the initial count and public data.

A caller can checkpoint after any prefix. `simulate_append` proves that
resuming at the published count preserves the final count, event order,
branch decisions, gas and CPU totals. `admitted_append` and
`admitCalls_append` give the same split for the specification and its
executable check. In particular, a failed event leaves the original count
available. The next debit may need 129 steps where an underflow after a
successful debit would need only 101.

For a given `Initial` the [history proof](../../tools/MeteredCounterPolicyHistory.lean)
states that this check succeeds exactly when a linked list of verified
pairs exists. `exact_history` fixes every receipt and the final worlds.
`source_history` relates each parent journal to the original source and
gives the exact event suffix, remaining gas and both CPU counts.
`balance_and_cost` bounds total steps by 145 per pair and accounts for
the initial count as the final count plus all emitted amounts. A debit
of zero still emits one event. Storage outside the counter slot and the
policy world must be preserved.

The six-call control starts at seven. Two failed events, one failed write,
one successful debit of seven, one underflow and one zero debit end at
zero with event payloads `[7, 0]`. The total is 777,200 testing gas and
812 exclusive steps across both frames. Denying the same calls leaves
seven and emits nothing. The driver checks the schedule in both kernels
and requires a separate import audit of the history in the VM kernel.

The Rust testing runner also executes the schedule with a fresh registry
for each policy. A single constructor precedes the six pairs. A getter
reads back the final count. The totals above exclude these two direct
calls. The test checks the individual charges, panic words, dispatch
selectors and complete journals against the public inputs. A failed
write and an underflow have the same gas cost and step count, so totals
alone would miss a change of branch. It also changes fields on the
actual reports, including the policy target, the attempted and committed
event keys, the storage writes and the getter slot. Each change must
fail for the expected reason.

The successful policy permits a debit only when the amount fits the
balance. At 130,870 through 131,869 gas a fitting debit reaches the
event, fails and rolls back the write. At 131,870 the event and debit
commit together. A denial, underflow or insufficient gas preserves the
original world. Parent gas includes the child charge. Report the
child's steps separately. Reproduce with the prepared VM and Scarb 2.22.0.

```sh
python3 -I tools/test_metered_policy.py --vm-root "$VM_ROOT" \
  --oracle "$PWD/rs/target/release/hc-oracle" \
  --runner "$PWD/build/runners/release/o2-run" --scarb "$(command -v scarb)"
```

The driver also checks a panicking and a non-Boolean policy as controls.
The joint proof does not attach either one to the Boolean theorem. A
lower budget can stop the parent before a child enters. Such calls in a
nonempty registry are outside this paired profile. The original empty
registry class claim is unchanged.

To compare longer sequences with the Rust testing runner, run the
[history test](../../tools/test_metered_policy_histories.py). It uses
both policy images and a real getter after every decrease. The generated
cases avoid the fixed boundary budgets. The default seed is `165319`.
Pass `--seed` to repeat a different set. The result counts each branch
and hashes the parent call summaries. This command exercises the Rust runner
independently of the Lean proofs.

```sh
python3 -IB tools/test_metered_policy_histories.py \
  --oracle "$PWD/rs/target/release/hc-oracle" \
  --runner "$PWD/build/runners/release/o2-run" --scarb "$(command -v scarb)"
```

### Exercise late counter failures

The differential suite runs a second 19-call history on the original
counter. The driver selects `--empty-deployments` for the Rust runner and
`"empty_deployments": true` once at the root of the Lean plan. Every request
in that history carries this assumption. A paired call with a live peer
cannot use it. Without the option an unbound child is an error.

The constructor sets the value to 7 and the owner to 42. A decrease by
one meets a missing target with 0, 60,999, 61,000 or more gas at the call.
The suite checks the charge, exact failure words, absent child and fresh
readback. An increase by one reaches the event with 0 or 999 gas after a
tentative write of 8. Each failing call leaves 7 visible. At 1,000 gas the
event succeeds and the next read sees 8. These extra probes exercise
specific VM traces outside the selector counts. They make no assertion
about an actual deployment or other inputs.

## Try another class

Use the [minimal case](../guide/examples/minimal-case.json) with the original
`minimal_contract__minimal_contract` pair, or supply a case for a new class.
Use a fresh working directory for each Scarb build. Keep the exact files, including
whitespace. Set `CLASS`, `CASM`, `CASE`, `VM_ROOT`, `HC_ORACLE` and `RUNNER` to the
two JSON artifacts, the case file, the prepared VM checkout and the built
`hc-oracle` and `o2-run` executables.

```sh
python3 -I tools/check_contract_case.py --class "$CLASS" --casm "$CASM" --case "$CASE" \
  --vm-root "$VM_ROOT" --oracle "$HC_ORACLE" --runner "$RUNNER"
```

Name the property and pin both SHA-256 file digests. The initial storage is empty.
Every entry must appear in the history and have a unique ABI name. The case fixes
one address and specifies each caller, calldata, gas budget, exact outcome,
remaining gas, result words and ordered syscall transcript. Use canonical decimal
strings for felt words. An empty effects array forbids even a provisional write.
For the full syscall representations see the [recorded calls](../../conformance/contract-vm.json).
Unknown fields and malformed numbers are rejected. A changed dispatch, incorrect
expectation or disagreement fails the command. A successful report covers just
this history and has an empty claim list. See the [minimal receipt](../../conformance/minimal-call.json).

## Delegated payment control

`make test-contract-vm` also builds [a Scarb contract](../guide/examples/allowance/src/lib.cairo)
and a second copy with just the allowance assertion removed. Both use metered
Sierra and CASM. The recipient starts at zero. The payer starts with 100 and grants
20 to caller 33. The rule `transfer_from.requires_allowance` checks the same history
for both copies.

| Request | Original | Without the check |
| --- | --- | --- |
| Caller 33 spends 5 | Balances 95 and 5, allowance 15 | Same |
| Caller 44 spends 1 | Panic with `wrong spender`, state unchanged | Same |
| Caller 33 spends 16 | Panic with `allowance`, state unchanged | Balances 79 and 21, allowance 0 |

The last request reaches two tentative writes and an event before it reaches the guard.
The Python expectation uses only the initial grant, callers, amounts and subsequent
readbacks. The [Lean monitor](../../spec/HairyCairoSpec/Host/Spending.lean) checks
the prestate, actual committed cells and publication list. Keys are derived from
names by the Sierra assembler. Neither decision uses the variant name. The test
requires both VMs to agree on both programs and both decisions to identify the
overdraw. It also checks the exact panic words. See the [joint observations](../../conformance/allowance-vm.json) for each program.
The monitor alone allows any panic with rollback. It cannot establish that a permitted transfer succeeds.

## Caught child failure and failed parent

The same test pairs the original payment class with a [separate vault](../guide/examples/payment-vault/src/lib.cairo).
It reuses the addresses, registry pins and call builder of the [larger vault scenario](../../bench/contracts/vault_scenario.py).
These two small contracts can be compiled offline with the pinned Scarb distribution.
Each account starts with empty storage. The constructor makes the vault the authorized spender.

| Amount | Child | Parent | Attempts after call | Balances and remaining allowance |
| ---: | --- | --- | ---: | --- |
| 5 | Success | Returns true | 1 | 95, 5, 15 |
| 16 | Panics after two writes and an event | Catches the panic and returns false | 2 | 95, 5, 15 |
| 2 | Success | Panics after the child returns | 2 | 95, 5, 15 |
| 15 | Success | Returns true | 3 | 80, 20, 0 |

The driver checks 13 outer calls and four child frames. A child runs the bound
image in a fresh VM under the vault's address as caller. The local testing host
passes the syscall budget less 51,000 to the child, which pays its own 10,000
entry charge. A child panic adds `ENTRYPOINT_FAILED` to the response seen by the
vault. The final parent journal is read back from the checked VM store. The
comparison checks ordered effects and **exclusive** steps and range checks in
both frames to avoid double counting. See [the paired observations](../../conformance/vault-vm.json).

This profile supports one immediate call to a distinct class with a fixed external
selector. Recursive calls, insufficient budget to enter the child and unbound
requests stop the run. The child and parent each have their own publication list.
The local settlement theorems apply after the two frame checks. This does not prove
an arbitrary class registry, transaction semantics or a global ordering across
reentrant frames.

## Cross-repository application checks

The optional external client uses the Cairo VM Lean SDK interfaces at revision
`f97cd73a4472a634a6373bd135d19794d2e7d04a`. Prepare that trusted checkout, its
sequencer dependency, the matching Lean toolchain and an installed Hairy Cairo
checkout. Supply the original ERC20Upgradeable and ERC4626Mock class pairs from
[OpenZeppelin Cairo Contracts 4.0.1](https://github.com/OpenZeppelin/cairo-contracts/tree/bba6a71b15b2cd9b9a215b145aa49af8a6043a45).
These files are external test inputs.

```sh
make test-contract-applications HC_CAIRO_VM_LEAN="$VM_ROOT" \
  ASSET_CLASS="$ASSET_CLASS" ASSET_CASM="$ASSET_CASM" \
  VAULT_CLASS="$VAULT_CLASS" VAULT_CASM="$VAULT_CASM"
```

On the first run the driver builds the pinned native comparison binaries
before starting the timed profiles. This can take several minutes and needs
the Rust dependencies for the VM checkout. To isolate a build failure, run
`python3 -B tools/oracle/build.py commitment contracts` in that checkout.
Subsequent runs reuse matching binaries. A failed build stops both profiles.

The driver freezes the four files and requires the SDK's token replay and vault
settlement to identify the same token. It checks both class digests for each
contract and rejects an incomplete or descriptive report. It then calls the SDK's
delegated-spending test against the same asset image and the separate atomic
escrow example with native comparisons. Each SDK test runs its own controls.
The test writes `contract-applications.json` only after every step passes. Use
the original reports for the supported path and assumptions. A successful run is
evidence for those profiles only. It contributes zero to the release proof count.

## Read a multiplication by a saved constant

The [multisig preset](../reference/storage-layout.md#review-a-multisig-rotation)
packs two integers into a storage word. Its getter and setter multiply by a
power of two from an earlier stack cell. The equations are in the Cairo
field. A consumer must still prove the integer bounds before interpreting
the result as a packed storage value.

Import [`MeteredStackScale`](../../tools/MeteredStackScale.lean) and call
`MeteredPayment.Flow.stackScale k next pc ap fp ks fs` in a path reader.
Both operands must be direct stack reads. The rule checks that one of their
slots carries `Fact.lit slot k` in the current path facts. It passes
`Fact.scale destination otherSlot k` and the updated registers to `next`.
For a coefficient embedded in the instruction stream, use the original
`MeteredPayment.scaled` rule.

`MeteredPayment.Flow.stackScale_sound` proves the continuation goal under
`Flow.Bound` for any successful execution satisfying the incoming facts.
Those facts must already hold in that same memory. The untrusted witness
may assign the second factor arbitrarily subject to the CPU constraints.
The rule adds no assumption about how a hint computes that factor.

To check the original `MultisigAccountUpgradeable` pair, use the VM checkout
prepared for the metered calls above and the exact external release files
pinned by [the multisig profile](../../tools/oz_multisig.py).

```sh
python3 -IB tools/test_metered_stack_scale.py --vm-root "$VM_ROOT" \
  --class "$CLASS" --casm "$CASM"
```

The report gives the instruction positions and the transitive assumptions.
The [controls](../../tools/MeteredStackScaleCheck.lean) check both operand
orders, changed multipliers, moved operands, missing literals, the AP update,
an FP-relative input and the immediate rule. The short continuation tests
use an isolated instruction followed by the VM return sentinel. These local
tests establish neither reachability in the original program nor the
multisig permission policy.

## What a replay checks

The pinned Rust runner reconstructs the metered image from Sierra and checks it against
the stock class. The Lean client starts at each original CASM entry offset. It executes
with Cairo VM Lean's deduction step and checks the resulting immutable trace and range
checks a second time. The 17-class profile fixes address 77 and caller 9. The runner takes 10,000
gas on entry. The local host supplies storage reads, writes and events. Storage costs 5,000
and an event costs 1,000 under this test schedule. The payment example also uses
`GetExecutionInfo` at cost 1,000. Only the caller, contract address and selector
are supplied by the Lean host. The wrapper may redeposit gas.

Every selector gets two calls with 32 zero words, at budgets of 10,000 and 2^40.
All 232 calls panic. These are dispatch and refusal probes. The second budget
allows the CPU to reach loads that would otherwise be dormant. There are also two minimal calls and ten counter calls. After
`constructor(7,42)` the counter reads 7. Increasing it by 5 must read the same cell, write
12 and emit the event with data 5. Overflow, missing input, an out-of-range u128 and
an exhausted budget must panic. The next reads must still return 12. The comparison
checks the status, every result word, ordered attempted effects, remaining gas, steps
and range checks. It also checks independently specified results and panic messages.
Unexpected effects, mismatches and missing cases fail the run.

## The first gas withdrawal across the corpus

The [first withdrawal report](../../conformance/contract-initial-gas.json)
contains one decision per selector, separately from the full certification
gate. [MeteredPrice](../../tools/MeteredPrice.lean) starts at the actual CASM
offset. It follows the footer call and return, locates the table pointer
and checks each arithmetic instruction used to compute a charge. It also
handles fixed prices and a stack reservation before the comparison.
An unsupported instruction or unbound operand stops this proof.

Independently, the [Sierra reader](../../tools/metered_gas.py) resolves the
original selector and function, checks the prefix up to `withdraw_gas`,
and requires the range-check and gas parameters in that order. It checks
both result arities and both branch targets. The pinned compiler computes
the constant and token counts from the decoded Sierra program and entry
costs. Each report row records the statement, the constant and the seven
counts. The class records the digest of that metadata. `typed_dispatch`
joins each accepted ABI call to its entry in this ordered list. Removing
a row must fail the class-wide check. The proof checks
agreement with the CASM charge. It leaves the gas solver and the external
artifact readers in the trust boundary.

[MeteredSierra.exact_withdrawal](../../tools/MeteredSierra.lean) proves
totality and uniqueness of the Sierra operation on every 64-bit gas input.
`agrees` uses the actual VM price segment and the registry's
[price order](../../spec/HairyCairoSpec/Sierra/Libfuncs/Prices.lean).
`fixedCost` applies to the 68 fixed charges. For the other 48, `priced`
relates the flat Sierra heap to VM memory at the charged slots. It requires
agreement only at those slots. In both forms, any accepted execution must
take the unique Sierra branch and produce its gas value. This is a local
statement about the withdrawal, with the Sierra range-check pointer as a
parameter. Code before and after the statement still needs composition.

[MeteredGuard.all_witnesses](../../tools/MeteredGuard.lean) quantifies over
all requests and all accepted VM memories for that class and entry. It
binds the comparison flag, continuation and first range-check cell. After
precharging 10,000, let `g` be the residual gas and `c` the first charge.
The checked cell is below 2^128. On the funded branch the cell plus `c`
equals `g`. On the other branch it equals `g + 2^128`. The two cases force
the choice even if the hint supplies an adversarial flag.

[MeteredExit.typed_class](../../tools/MeteredExit.lean) requires this check
and the entire low-gas return path for every entry in the typed class.
It quantifies over accepted calls. Below the withdrawal threshold, the
CASM jumps to the failure code, constructs the one-word panic `Out of gas`
and returns `g` with an empty syscall journal and unchanged state. This
also holds when private pointers alias. At or above the threshold, the
first range-check cell contains `g - c`. The theorem leaves the rest of
the funded path and the existence of a trace open. It supplies no Sierra
body proof. A budget below precharge cannot produce an accepted frame.

All 116 entries pass recognition. Of these, 68 use a fixed charge and 48
compute it using the price table. Each control changes the jump displacement,
an instruction on just one arm, or the panic word. The last change must
pass the comparison check and fail the exit check. A fifth control changes
only the Sierra constant and requires rejection. The check needs no sample
caller, storage, gas or proposed trace.

The [boundary suite](../../tools/metered_gas.py) separately compares the
two runners on 32 zero words at each exact threshold and one gas below.
Seven entries have charge zero, so the lower case cannot enter CASM and
there are 225 calls. Passing this withdrawal permits later failures. For
example, the account's `__validate__` consumes the remaining gas later.
The proxy's `get_counter` can fail in the storage syscall.

The suite also checks ten minimized proxy calls, five for the empty getter
and five for `constructor(9)`. At 24,230 gas the getter attempts its read
with no gas. At 29,230 the read succeeds and the later library lookup
fails. At 18,879 the constructor attempts a write with 4,999 gas. At
18,880 it commits. The two failed storage responses have different record
lengths and publish no effects. See [VM issue #237](https://github.com/starknet-innovation/cairo-vm-lean/issues/237).

## A funded continuation that still needs a host proof

In the original upgradable counter, `upgrade` starts at Sierra statement
245, withdraws at 246 and starts at CASM offset 344. Its initial budget
threshold is 74,010. A fresh default testing state has caller zero and no
owner stored, so the owner check passes. The call can then reach
`ReplaceClass`. The [eight reference cases](../../tools/check_metered_upgrade.py)
run with `hc-oracle class-run` as part of `make test-contract-coverage`.
The testing runner declares the original class under `0x68632d626f756e64`.

| Argument | Budget | Official result | Gas consumed |
| --- | ---: | --- | ---: |
| Unknown class 0 | 96,010 | Panic | 85,010 |
| Declared class | 96,009 | Panic | 91,010 |
| Declared class | 96,010 | Success | 96,000 |

The effective charge on success is ten below the observed minimum budget.
The official reference cases are excluded from joint coverage. With
argument zero the effect recorder and Lean adapter both refuse the
replacement syscall. Their host model needs a public registry, account
class mapping and a rule for rolling back changes after a later panic.
See [Cairo VM Lean #239](https://github.com/starknet-innovation/cairo-vm-lean/issues/239).

## One proved program instance

`MeteredABI.minimal_progress` in the [bridge](../../tools/MeteredABI.lean)
applies to the original `minimal_contract__minimal_contract`. The target
comparison binds all 66 words, the sole external dispatch row and exact
entry, selector, absence of system sites and the default trace allowance.
The reader separately checks the full class artifacts and typed argument and
result trees. The CLI's Sierra lowering and contract claims are separate.

For all 251-bit callers and addresses, valid initial storage and event logs,
64-bit budgets and calldata of length below 2^64, the upstream
`Minimal.total` theorem splits the behavior at the 10,000 precharge.
Lower budgets never enter CASM. For every funded request the theorem
constructs a complete immutable memory and proves every CPU edge. It uses
the VM's actual range-check binding, program footer and public input/output
rules. The caller supplies no trace, no local progress hypothesis and no
result oracle.

| Input to `empty` | Proved execution | Remaining gas | Steps |
| --- | --- | ---: | ---: |
| Empty calldata | Success, no return words | Budget − 1,370 | 14 |
| Any nonempty calldata | Panic with `Input too long for arguments` | Budget − 10,000 | 21 |

[MeteredResult.unique](../../tools/MeteredResult.lean) proves the entire
receipt above for **every** accepted private witness. Exactly one range-check
cell is used, the journal is empty and the world is unchanged. The proof
recovers the operand and control-flow constraints from each instruction
using [MeteredTrace](../../tools/MeteredTrace.lean). A false gas comparison
would put a value of at least 2^128 in a 128-bit range-check cell. The
calldata pointers force the second branch. The panic path must write the
error word at the returned address and the result span must have length
one. The witness may choose a different valid allocation.

`MeteredResult.possible_iff` combines existence with uniqueness. Fix the
matched target, validated signature table and a well-formed request in the
domain above. For **any** public step limit and proposed receipt, a typed
witness exists exactly when the budget covers the precharge, the exact step
count fits and the receipt equals the public specification. A limit of 13
cannot certify the empty call. A limit of 20 cannot certify the panic.

The driver checks the theorem target, constructed witness, independently
produced receipt and exact limit. Controls change the image, offset, dispatch,
precharge, reported gas and limit. This is a VM theorem for one original
entry. Source refinement, body-level Sierra compilation and deployment
identity remain separate. The release denominator does not change.

## What holds across a history

[MeteredHistory](../../tools/MeteredHistory.lean) rechecks the single-owner
case as one sequence. The class, typed dispatch, address and initial state are
fixed once. Each action supplies its caller, input, entry and witness. It cannot
supply an independent prestate. The interpreter threads the actual checked
post-state into the next VM statement. This also applies after a failed call.

* `atIndex` identifies the checked prefix ending immediately before an action.
  `reached` recovers a typed VM certificate and excludes unresolved child edges.
* `settlement` proves that writes from successful calls appear newest first in
  storage. Events from successful calls follow their original order. A failed
  frame contributes neither, including when it attempted both.
* `readback` proves that every key reads its last committed value, falling back
  to the starting world if all writes to that key failed or there were none.
* `preserves` reduces a state invariant to initialization and preservation by
  successful actions. The VM discharges the panic case. For an authenticated
  empty system-site list, `inert` proves unchanged state across every accepted
  history, including histories with noncanonical private witnesses.
* `minimal` constructs an accepted history for any finite list of funded,
  representable calls to the exact minimal class at the default step limit,
  provided the typed dispatch matches. Starting storage and events are arbitrary
  within the VM profile and the whole world is unchanged.

The counter regression drops the constructor and keeps the original readback
witnesses. Acceptance in that case would indicate a broken link between frames.
The vault has two owners and continues to use the separate checked child rule.
The general history implication needs each call to check. It does not promise
an execution for every possible input to each of the other wrappers.

## Cost and signature controls

The testing runner uses the seven prices 4,050, 583, 4,085, 491, 230, 604 and 3,334,
in Sierra token offset order. The VM binds the footer and the full cost segment to
the selected image. The comparison also rechecks the original trace with an actually
read price zeroed and checks that assigning an eighth cell fails.

| Original wrapper | Arguments | Last out-of-gas budget | First budget past the check | Result at threshold and one higher |
| --- | --- | ---: | ---: | --- |
| Circuit | Empty | 25,573 | 25,574 | Success, 0 then 1 gas |
| Circuit | One word | — | 25,574 | Input too long, 0 then 1 gas |
| Maximal entry point | 32 zero words | 87,154 | 87,155 | Invalid input, 0 then 1 gas |

The account deserialization regressions use the original `__validate__` with a
length followed by N triples of 77, 41 and 0 (address, selector, empty calldata)
and one extra zero. At 56 calls the wrapper takes 4,087 class steps. At 57
calls it needs 4,159. Both runs reject the trailing word before a syscall.
The latter supplies a public trace allowance of 4,159. Every call is also
rechecked against a limit one below its actual length and must be refused.
The upstream `frame_limit` theorem proves this condition for any accepted
trace without changing gas, results, instructions or the world.

The nine price boundaries and two account cases bring the original-class
total to 255 calls and 16,795 instructions. The allowance pair and vault add
27 outer calls and four children, for 286 frames and 19,776 instructions overall. The separate user case is excluded.
The empty registry rejects a library lookup with `CLASS_HASH_NOT_DECLARED`.
It does not supply a library implementation.

[MeteredABI](../../tools/MeteredABI.lean) matches the ordered implicit arguments,
the nominal span including its snapshot and the exact success and panic type trees.
The reader supplies the trees, dispatch table and system-site projection.
A frame can pass only if its compiled table agrees with that typed dispatch and the
VM checks the same image, calldata, recorded effects, return cells and builtin stops.
The testing runner and the protocol cost schedule have separate scopes.

## Theorems and obligations

| Evidence | Exactly what follows | Remaining premise or exclusion |
| --- | --- | --- |
| [CallABI.decode_iff](../../spec/HairyCairoSpec/Host/CallABI.lean) | The tag is 0 or 1. A bounded, single-segment span contains precisely the reported words. | Matching a specific Sierra type to this ABI is a separate proof. |
| [MeteredABI.typed_outcome](../../tools/MeteredABI.lean) | Each accepted frame has the expected wrapper signature and a VM execution with exact calldata, builtin validation, typed output and settlement. | This checks a supplied signature and execution. Proving each Sierra body refines the class and terminates on every allowed input is separate. |
| [MeteredABI.progress and silent](../../tools/MeteredABI.lean) | A local decreasing execution invariant gives a checked call. A silent witness works for every admitted context and prestate at fixed gas and input. | A per-program proof must supply the invariant, including host exits. |
| [ClassRun.accepted](../../tools/contract_vm.lean) | A successful extended check has a Cairo VM Lean accepted store containing the exact tag, pointers, payload, remaining gas and journal. | This is conditional on the chosen VM statement, initial state and frame. The driver supplies them. |
| [CallJournal.readback and rollback](../../spec/HairyCairoSpec/Host/CallJournal.lean) | The specified read, increment, write and publication give the new value, exact event and unchanged other cells. A panic preserves the original state. | The counter must produce that journal. The probes establish individual examples only. |
| [CallJournal.nested_rollback and nested_commit](../../spec/HairyCairoSpec/Host/CallJournal.lean) | Failure of either frame preserves child storage and publications. Success of both commits exactly the replayed child journal. | Separate owners, no reentry. The driver must dispatch correctly and bind both frames. |
| [Contract.Verified](../../spec/HairyCairoSpec/Host/Contract.lean) | Progress and preservation give finite histories for arbitrary request lists. The local V1 call tree preserves the budget and rolls back a failed frame. `untouched` preserves every cell outside the write set, including across callbacks. | Compiler composition needs both preservation proofs. V1 has a finite script and a local gas schedule. |
| [ClassRun.denied](../../tools/contract_vm.lean) | A checked transfer witness passing the spending monitor with a wrong caller or insufficient allowance has a panic tag in the checked store and rolls back the whole frame. | The statement, layout and amount are supplied by the driver. Each execution needs its own witness. |
| [Issuance.verified](../../spec/HairyCairoSpec/Host/Issuance.lean) | The executable ledger maintains bounded supply over arbitrary finite histories, accounts for mint and burn, enforces allowance and rolls back faults. | This is an abstract token. The [broken spender](../../tools/check_contract_laws.lean) is a second executable ledger and is rejected by the property. |

The driver defaults to 4,096 class steps per call. A supplied trace budget can
range from 1 to 65,536. Reaching it without a return is an incomplete search.
The proof checker validates that the trace fits the caller's chosen limit.
Return spans have a separate limit of 4,096 words. Cairo VM Lean provides bindings for range check, Pedersen, bitwise, EC operation,
Poseidon, range check 96, add mod, mul mod and segment arena. These validate the used
cells and stop pointers under their respective builtin contracts. A binding alone does
not make every hint executable. Supported hints include segment allocation, integer
comparison, split, division with remainder, circuit evaluation and the listed system calls.
The runner refuses other operations. No deployment or protocol version is attested.
These runs do not check a Blockifier transaction, fees, nonces, general nested calls,
successful library calls, class replacement, callbacks, or L1 message delivery. The optional SDK checks above have separate scope. The source and
dependency chain, universal execution and resource bounds, and a binding of an
OpenZeppelin token or multi-contract application to its named law remain open.

See [the class binding checks](class-binding.md), [the decision](../adr/0073-metered-call-evidence.md)
and [#102](https://github.com/teddyjfpender/hairy-cairo/issues/102).

## Exact metered return family

Require `typed-family` on the original minimal class without a VM prover.
Use the same `DATA` and tools as above. The checks need the 2.22.0 gas
metadata. The last command uses the checker package's prepared Lean build.

```sh
P="$DATA/minimal_contract__minimal_contract"
Q="$DATA/new_syntax_test_contract__counter_contract"
unset HC_CLASS_CHECK
out=$(mktemp -d)
hc certify "$P.contract_class.json" --casm "$P.compiled_contract_class.json" \
  --require typed-family --json -o "$out/minimal"
hc-oracle class-inputs "$Q.contract_class.json" -o "$out/counter"
(cd checker && lake env lean -j1 --run ../tools/MeteredOutcomeControls.lean \
  "$out/minimal" "$out/counter/input.sierra.json")
```

Look for `sierra-casm-outcomes: accepted` and `sierra-casm-typed: refused`.
The [checker](../../checker/HairyCairoChecker/SierraCasm/MeteredWrapper.lean)
matches all 52 statements, including the gas-failure branch, and the
[declarations](../../checker/HairyCairoChecker/SierraCasm/MeteredLayout.lean)
of the wrapper and three helpers. The result applies to every admissible
input and every Sierra context. CASM refinement requires `Automatic.Run`.

Take the actual argument cells `[[rc],[g],[sys],[lo,hi]]`. Here `g` is
the gas after paying the 10,000 call charge, with `g + 10000 < 2^64`.
The wrapper compares calldata endpoints and never reads a calldata word.
The [return proof](../../checker/HairyCairoChecker/SierraCasm/MeteredReturn.lean)
gives exactly these raw Sierra results as `p` ranges over the field.

| Input | Range check | Gas | System | Result cells |
| --- | --- | --- | --- | --- |
| `lo = hi` | `rc + 1` | `g + 8630` | `sys` | `[0,p,p]` |
| `lo ≠ hi` | `rc + 1` | `g` | `sys` | `[1,p,p+1]` |

For instance, with zero gas after charging, empty calldata returns 8,630
gas. With an extra word it returns zero gas and a one-cell panic span.
Each helper returns `[p,p+1]`. Arithmetic on the addresses is field
arithmetic. The result alone implies neither valid allocation bounds nor
the panic contents. `MeteredWrapper.distinct` proves that at the very same
input and in the very same context the allocating helper admits two
different raw results. Requiring `typed` remains an error.

For an application that reads the result, use the separate
[`MeteredWrapper.public_iff`](../../checker/HairyCairoChecker/SierraCasm/MeteredSpan.lean)
theorem. Supply the complete outcome check, the checked wrapper match and
frame sizes, a fixed end-pointer append at statement 47, and an actual
`Automatic.Run` with admissible gas. The input span must fit without
wrapping in a prior heap whose assignments the run preserves. Require
six return cells with ordered span endpoints. Neither their contents
nor the result tag is assumed. The output is unique after reading the
span. Empty calldata returns an empty list. Extra calldata returns the
one word `Input too long for arguments` read at the panic pointer.
[The placement proof](../../checker/HairyCairoChecker/SierraCasm/MeteredPayload.lean)
uses the checked CASM append. It does not infer ownership or freshness.

For a finite replay image, call
[`MeteredWrapper.checkImage`](../../checker/HairyCairoChecker/SierraCasm/MeteredImage.lean).
Supply the Sierra, CASM, certificate and gas metadata, the image including
cell zero, the number of steps before the last return, and an `Input`.
The input names the initial range check and System pointers, gas **after**
precharge, both span endpoints and the calldata words. The checker derives
the caller typing, exact non-wrapping input span, execution and ordered
output frame. It checks every supplied calldata word against the image,
including zero words. A panic must read its nonzero payload in the array,
since the replay memory outside that array is zero. An empty span requires
no payload access. `Complete.unique` gives equality of the decoded public
results across allocations and step counts. It leaves raw allocation
identity, freshness, segmented memory and progress on an arbitrary new
input open. The result is scoped to this wrapper and the supplied trace.

The [controls](../../tools/MeteredOutcomeControls.lean) use two allocation
addresses and both branches of the original code, taking 13 or 20 steps
before RET. They also accept zero calldata words actually present in
the array and ignore the cell after an empty span. They refuse truncated
memory, a short trace, changed System inputs or results, a changed panic
tag or payload, inconsistent calldata, reversed spans and excessive gas.
The test also changes a dead branch, costs and types.

For the counter getter, [`MeteredRead.read_iff`](../../checker/HairyCairoChecker/SierraCasm/MeteredRead.lean)
gives a different result. With empty calldata and at least 4,480 gas
after charging, a return requires the System record at statement 27
with the actual pointer, selector, remaining gas, domain zero and counter
key. Conversely, that request, its matching reply and a return on the
selected continuation suffice. `MeteredRead.no_family` uses gas 9,480
and an empty heap to disprove totality in every context for that input.
Neither result grants a class-wide counter claim or assumes a storage
handler. See [ADR 0076](../adr/0076-metered-results.md).

## Paid counter getter

Use the original counter and a fresh compiler result. This check runs
in the Hairy-Cairo Lean package. It needs no external VM checkout.

```sh
unset HC_CLASS_CHECK
Q="$DATA/new_syntax_test_contract__counter_contract"
out=$(mktemp -d)
hc certify "$Q.contract_class.json" --casm "$Q.compiled_contract_class.json" \
  --require sierra-to-casm --json -o "$out/counter"
(cd checker && lake env lean -j1 --run ../tools/MeteredGetterControls.lean "$out/counter")
```

The `hc certify` command binds the supplied compiled
class and verifies complete lowering. Both all-functions checks still
refuse. The [Lean client](../../tools/MeteredGetterControls.lean) checks
the paid getter on those same artifacts. The [test driver](../../tools/test_paid_getter.py) runs this check in
`make test-contract-coverage` and audits the theorem assumptions. It
grants no additional CLI claim.

Use [`MeteredRead.verify`](../../checker/HairyCairoChecker/SierraCasm/MeteredGetterCheck.lean)
to check the getter declarations, the selected statements, the complete
certificate and placement of the array append. Let `B` be a budget from
19,480 through 2^64 − 1 before charging 10,000. Supply empty calldata and
a storage view indexed by contract address and key. The value `v` at
`state owner MeteredRead.slot` must fit a u128.

The [`Paid` premise](../../checker/HairyCairoChecker/SierraCasm/MeteredStorage.lean)
requires a real request at the System pointer. Every matching request
must have these seven cells, in order.

| Selector | Gas in | Domain | Key | Gas out | Failure flag | Value |
| --- | --- | --- | --- | --- | --- | --- |
| StorageRead | B − 14,480 | 0 | `slot` | B − 19,480 | 0 | v |

A field pointer can represent two natural addresses. For pointer 1
they are 1 and 1 + PRIME. The proof enumerates every legal address,
including the limit on the instruction offset. The test proves that
conflicting records really would allow both 7 and 8 in the syscall
relation. `Paid` rejects them, and also rejects an empty heap.
`Paid.of_handler` can use an existing System contract together with
positive placement and the specified effect. The address and storage
view are external inputs. The request contains no owner field.

* `Verified.sierra` proves progress on every permitted execution and
  both directions of the typed return relation. For each pointer `p`
  the raw return is `[[rc+2],[B−17840],[sys+7],[0,p,p+1]]`. Pointers
  use field arithmetic. `Verified.realizable` constructs a context and
  two distinct typed returns for every admissible budget and word.
* Given a returning `Automatic.Run` on the same memory,
  `Verified.placed` proves that the cell at the chosen pointer contains
  `v`. With ordered endpoints, `Verified.public_iff` proves exactly
  one decoded result, a success with the single word `v` and those gas
  and pointer values.
* [`Verified.run`](../../checker/HairyCairoChecker/SierraCasm/MeteredGetterRun.lean)
  checks the actual machine steps, the final RET, both the finite
  and total-memory records and the output bounds. A zero read beyond
  the image would agree with total memory's default zero. This client
  requires the cell in the image. The test checks six executions of
  28 steps, including limits on the budget and word.

No general CASM termination, allocator ownership, other branch,
source equivalence or deployment follows. The separate segmented VM
getter proof checks its own execution and storage model.

### Checking AddMod and MulMod on concrete calls

`make test-contract-class` exercises the Cairo 2.22.0 circuit class pinned
in [the fixture manifest](class-binding-fixtures.json). The test checks
the original and compiled fixture digests, recompiles the class, and
compares bytecode, segment lengths, entry points, compiler version, prime
and hints. The Rust host supplies a relocated memory image. An absent
cell and a written zero stay distinct for public cells, CPU reads and
modular rows. In 18 single-call controls the test removes one written
zero at a time. Two fail on a missing public cell, three on a builtin
segment and thirteen on a missing instruction operand. The total memory
has identical values in every case.

A separate replay through `Concrete.observe` used the recorded images for
30 jobs. Both the single call and the two-call chain passed. The checker
refused the 18 deletions above, six other changes to the single call and
four changes to the chain, each with the expected reason.

| Witness | Contract steps | AddMod rows | MulMod rows | Distinct referenced cells checked for absence, AddMod / MulMod |
| --- | ---: | ---: | ---: | ---: |
| One call | 104 | 14 | 3 | 204 / 58 |
| Two calls in the same memory | 208 | 28 | 6 | 366 / 107 |

The counts in the last column include headers, offsets and limbs.
References may overlap. For each address, the test removes that cell
and requires refusal. It also changes each output, truncates batches,
and checks every aligned interior split with both an exact partition
and an overlap. Each call starts with 100,000,000 units of program gas
and returns 99,974,426, no output words and no system calls. The two
calls share the memory of a [test caller](../../bench/host/runner/src/chain.rs).
Its 17 range-check words are the length of the contract segment and the
eight instance counts for each call. Each is independently changed.

The evidence has three different scopes.

* [`Modular.checkCalls_sound`](../../checker/HairyCairoChecker/Starknet/Modular.lean)
  derives service of every call interval from the whole segment. It assumes
  a bounded sparse heap, agreement at each present address and field memory.
  The mask from the supplied image establishes the sparse heap. The check
  enforces the segment extent, seven-cell alignment, remaining count and
  equations of every batch, including batches crossing a proposed split.
* [`chain` and `inChain`](../../checker/HairyCairoChecker/Starknet/OsWitness.lean)
  check the range and builtin conditions on the supplied visits and return
  a witness for the selected call. The [driver](../../tools/check_contract_class.lean)
  reads both sets of pointer positions from the function signatures. It
  requires the individual and chained executions to agree on result,
  requests and steps.
* [`Concrete.observe`](../../checker/HairyCairoChecker/Starknet/Concrete.lean)
  checks a complete compilation certificate, prices, entry, admission,
  placement, host replies and a metered run. It requires every public
  cell and replays the CPU directly on the sparse image.
  `Checked.firstReturn` proves that every memory extending that image
  agrees on the public cells, step count and final PC, AP and FP.
  The PC bound covers this path through the loaded bytecode and its
  extra return instruction. A separate sparse read must decode the System
  records, referenced spans and return data and match the platform result.
  `read_extension` proves that adding cells preserves that result and trace,
  including all gas values. The builtin checks, price table and other platform
  rules still apply to the selected total memory.
  The Sierra corollary still requires a separate `Certified` proof.

The input hashes, comparison with the reference compiler and association
of the files with this run are external checks. Changing the compiler,
fixture, execution model, host or driver requires a new run. The
ordinary whole-class control-flow gate still refuses this circuit.
These results establish neither termination for other calls nor the
authenticity of an OS archive or satisfaction of deployed AIR constraints.
See [the OS premises](02-trust-base.md) for that remaining boundary.
