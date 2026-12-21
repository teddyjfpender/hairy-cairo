# Logical token transfers, account batches and settlement

The logical model interprets ordered instructions over storage.
The [class execution check](#class-execution) constructs selected machine runs.
The universal source-to-machine theorem remains open. It assumes resolved identities and uses a caller-supplied gas tariff.
Nothing here can issue a class or production certificate.

## What Lean proves

* [Token](../../spec/HairyCairoSpec/Host/Token.lean) defines simultaneous balance
  replacement and a separate debit, credit and event interpreter. For arbitrary
  representable ledgers, `lower_correct` proves exact equality, including failure.
  `conservation` covers the two affected balances, including aliasing, preserves
  other balances and allowances and specifies the appended transfer event.
  `valid_step` keeps the state within u256 bounds after every success.
* [Batch](../../spec/HairyCairoSpec/Host/Batch.lean) proves the source contract
  `Preserves` for every finite action list over all valid ledgers and initial
  budgets. Fees are charged before each action. Failure restores the original
  world including events. Successful prefixes still consume their gas.
  The recipient may equal the sender for a normal transfer. A pool debt payment
  requires distinct parties and the exact amount owed.
* [Supply](../../spec/HairyCairoSpec/Host/Supply.lean) proves that the sum
  over all holders stabilizes at the issued amount for any batch from the
  funded state. The cutoff can grow as new holders enter. The theorem also
  preserves any existing finite supply through wallet calls and payment
  batches, including denial and rollback. Both directions of the u256 limb
  conversion used by the replay are proved for canonical amounts.
* [Settlement](../../spec/HairyCairoSpec/Host/Settlement.lean) proves that
  admitted wallet votes are distinct members reaching quorum and that signer
  replacement requires a self-call. Authenticated identities are inputs.
  `exchange_correct` combines the existing concentrated-liquidity fill theorem
  with preservation of the two atomic payment legs. It assumes approval of
  the order and excludes the actual locker callback and protocol settlement.

## Reproduction

Run `make test-host` for the model and the existing nested host and Ekubo checks.
To replay just these checks after building Lean, run the following commands.

```sh
python3 -I tools/check_token.py
python3 -I tools/check_token_mutations.py
```

The committed [Quint model](../../conformance/host/token.qnt) produced 16
histories of 12 actions with Quint 0.33.1 and seed 231. The replay checks
gas, status, both balances, allowance and event count after every action.
Pass `--quint /path/to/quint` to check a new local generation as well.
The normal host workload retains its own generator pin.

The [benchmark adapter](../../tools/check_token.py) checks fixture digests
and reads recorded return data and event counts. It covers 11 ERC20 calls,
14 multisig calls, five account calls and one Ekubo swap quote. The account
signature verdicts use the fixture's public known-answer vector.
No signature algorithm is proved. The constructor starts with a fixed supply
and owner. The tests compare counts of emitted events to the VM recording.
Event payloads and ordering are checked inside the logical model. The swap
also runs against synthetic token balances at five gas levels, with and
without funds for the second leg.

## Release boundary

`make production-preflight` requires a fresh `make check`, the complete
mathematical inventory and paired source and typing evidence for every
pinned program on both profiles. It also requires the current
[VM replay checks](gas-model.md#production-preflight). Missing proofs still
block promotion after the serialization gas fix.
Neither this preflight nor the unsigned preview packaging target authorizes
production. A separate artifact-specific proof must still connect source
modules, ABI, concrete storage, syscall frames, metering, and the exact
deployed bytecode, including every accepting machine witness.

## Storage refinement and class replay

[Cells](../../spec/HairyCairoSpec/Host/Cells.lean) implements the ordered
instructions over a contract-indexed cell map. Each amount occupies two
consecutive keys. A write changes only those keys. Given a valid projection
and coverage of every path used by a batch, the projection after execution
equals the simultaneous action model, including failure, gas and events.
The rollback theorem restores the entire pre-transaction cell map.
The same refinement applies to the wallet and the payment legs of a quote.
The tariff is still a parameter.

[ERC20](../../spec/HairyCairoSpec/Host/ERC20.lean) proves separation for
the specific two balances and one allowance in the test. It instantiates
the supply and preservation theorems for every initial u256 amount and
every covered batch. The initial state starts after issuance. The addresses
are checked against a separate calculation from the OZ storage declarations.
No general injectivity of a hash function is assumed.

### From a batch to its storage paths

[Footprint](../../spec/HairyCairoSpec/Host/Footprint.lean) derives a finite
set of paths from every lowered action. It handles arbitrary numbers of
holders, spenders, token instances and calls. The caller supplies a
contract-indexed address resolver, an exclusive address bound and any
additional paths to protect. The checker rejects shared low or high cells,
out-of-bounds addresses and noncanonical 128-bit limbs. The current
pairwise check is quadratic in the number of distinct paths.

For every accepted batch, `sound` proves the entire projected receipt,
equality of every physical cell outside the footprint and restoration of
the full prior state on failure. `issued` covers any initial holder and
amount, including an empty batch. `authorized` derives the footprint
of an ordered wallet call list, under the existing wallet model.

`extend` proves that a larger observing ledger with the same resolver
and coverage of the batch gives exactly the same physical execution.
`widerSupply` preserves supply in that larger ledger, assuming it is
valid and separated. Unmentioned holders can have nonzero balances.
Checking a batch alone cannot rule out an address shared with an
unlisted path. Protect other paths explicitly or prove separation for
the larger layout. Deriving the resolver from arbitrary Cairo code and
verifying its relation to live contract storage remain open.

### Paired OpenZeppelin replay

The [storage replay](../../tools/check_token_storage.py) covers all 19
selectors of the OZ 4.0.1 preset at least once, across two instances, 47
calls, nine panics and 236 ordered host operations. It tests ownership,
metadata, cross-limb carry and borrow, self payment, infinite approval
and an approval emitted before a later balance failure. Only an
unauthorized upgrade is included. The [Lean oracle](../../tools/check_token_storage.lean)
runs the footprint check for resolved token actions. Direct transfers and
approvals to address zero fail before storage access and are checked
separately. The oracle checks every return or panic payload and every read, write, event and
execution-info request. Each effect is changed once and removed once,
and each return is changed. The Python reader checks the local syscall
charges and overall gas identity. The paired VM compares the full counters.
The test does not prove the Cairo gas schedule.

The default host target replays the committed record. To regenerate both
VM runs, first create the decoded ecosystem artifact and the checked
compact-products bundle as in [the benchmark](../../bench/contracts/README.md).
Use the same checker and 2.22.0 tools for both steps.

```sh
python3 -I tools/check_token_storage.py \
  --artifacts "$work/artifacts/65ef4efbd70fc2a63d722bdb106e3b803940a7c9a7ee830bd5c940a37cece5a5" \
  --bundle build/contract-bundles/openzeppelin/bundle
```

The live path rechecks the pinned Sierra class and reference compiled wrapper,
all selectors and entry costs, the complete conditional lowering, the
optimized bundle and the actual IR used by the runner. The alternative
image runs under the testing VM wrapper. Its production packaging and
all-input execution still require separate proofs. An observed agreement
cannot discharge those obligations.

### Class execution

The same test now constructs 94 complete executions from the
[pinned words](../../conformance/host/erc20-images.json). The compiled
2.22.0 reference class has 8,604 words. The optimized CASM product has
8,234. Live mode compares every word, hint placement, entry offset,
selector and builtin list to the checked class and optimizer products.
The ordinary offline test uses a digest-pinned dictionary of those words
and hints. Run `python3 -I tools/check_token_storage.py` after building Lean.

The [generator](../../tools/erc20_image.py) proposes immutable data cells
and a length for each call. [TokenMachine](../../checker/HairyCairoChecker/TokenMachine.lean)
loads the class itself, computes the relocated frame and decodes every
instruction. The footer holds a single RET and the builtin cost table.
It checks calldata, builtin pointers, range bounds, ordered syscall
records and gas deltas, final gas, status, payload and both return
sentinels. Each call has fresh memory. The [model](../../checker/HairyCairoChecker/TokenTrace.lean)
threads the committed state through the history, including failed calls.

`history` constructs a proof of `Corresponds`. For each accepted pair,
`Corresponds.runs` supplies two CPU runs for the same model observation.
`Execution.unique` fixes the outcome of every exiting run on **that memory**.
The 47 pairs cover all 19 selectors, 9,779 and 9,554 CPU steps respectively.
These counts exclude the external runner wrapper. The suite rejects
1,002 changes to code, offsets, inputs, gas, range cells, hash evidence,
step counts and outputs.

The six known Pedersen and Poseidon tuples, ABI mapping, fee table,
resolved slots and environment are inputs. The checker tests the system
segment against the logical requests. It does not implement the Starknet
OS. Source elaboration, unrelated memory assignments, untested call
histories and deployment of the optimized product remain outside this result.

### Open inputs for decimals

[TokenDecimals](../../checker/HairyCairoChecker/TokenDecimals.lean) proves
both directions for one getter.
[Invert.expand](../../checker/HairyCairoChecker/Source/Invert.lean) derives
the path constraints in both directions from loaded words. Each layout
reduces to the same constraints. Residual paths need a proof of impossibility.
The dispatch and byte pins, ABI memory construction and common range
argument remain explicit. The reference entry offset is 2410 and the
optimized offset is 2282. The checker validates the selector, the range
builtin and the code words used by each proof, including the alternate gas
branch. The class starts at address 1, AP and FP start at 10000, the caller
sentinels are zero, and the range cell at 12000 must fit in 128 bits.

* `construct` fills in a memory and derives a CPU run for every empty
  calldata span, system pointer and remaining gas counter below 2^128
  after the 10,000 entry reserve. It uses a return buffer at 15000.
* `exactPath` characterizes returning runs on **every** total field memory
  satisfying the loaded class and entry conditions. The alternative gas
  branch would require a range cell equal to the counter plus 2^128,
  contradicting the range bound. No hint oracle chooses the branch.
* `sound` fixes the success tag, payload 18, system pointer, one range
  cell consumed and the remaining gas. The buffer end is the field
  successor of the start. `Result.accounting` gives ordinary integer
  span arithmetic for a start below 2^64 and a charge of 1,570 including
  the entry reserve. `preservation` relates the payload to the logical
  read-only call on any token state.

Run `python3 -I tools/check_token_storage.py --oz-source "$oz"` with the
pristine OpenZeppelin archive extracted at `$oz` for revision
`bba6a71b15b2cd9b9a215b145aa49af8a6043a45`. The script validates the
snapshot against the ecosystem manifest. Lean checks both module digests,
recognizes the reviewed default configuration and getter delegation, and
reads the u8 literal. `getter` ties that interpretation to the payload.
Trait resolution and macro expansion remain manual assumptions. Without
the snapshot the test checks only the class and model parts. The tests
reject 54 word mutations and 10 dispatch changes across both images, plus
eight source checks with the snapshot.

This result excludes malformed calldata, other selectors, general Cairo
elaboration, physical segment allocation and deployment. The optimized
CASM is a local product. No on-chain class identity is assumed or proved.

### Symbolic stateful calls

[TokenFamily.check](../../checker/HairyCairoChecker/TokenFamily.lean) turns
a proposed data layout into a family of CPU executions on each class.
Markers in the untrusted data propose six limb variables and their sums.
The code and expected ports use their own specifications. The verifier
constructs each step again for every assignment in the stated domain.
Only checked identity laws are available. It verifies the range cells,
external Pedersen tuples, entry frame, before/after counters, calldata,
system requests and replies, event spans, payload and restored PC and FP
in the same memory. No PC trace is supplied.

| Entry | Quantified by the class construction | Fixed by the scenario |
| --- | --- | --- |
| `balance_of` | Both limbs of the stored value | Owner 11 or 22 on instance 12345, owner 22 on 12346 |
| `transfer` success | Any two-limb balance, sending that entire amount | Owner 11 to empty 22 or back to 11, with the second read seeing the debit |
| `transfer` partial | Amount, sender remainder and prior recipient balance with no limb carry or borrow | 11 to 22 or self, preserving the debit before the credit |
| `transfer` panic | Any low limb, high limb zero | Owner 11 attempts to send 2^128 to 22 and receives the insufficient balance panic |

`Family.transfer_domain` proves the two preset paths cover every assignment
in the partial-transfer domain. The sender starts with the requested amount
plus the remainder. Each sum must fit in a 128-bit limb. When the high limb
of the remainder is nonzero the preset skips the low comparison, consumes
one fewer range cell and returns 250 more gas. When the high limb is zero
the proof checks the longer path. A self-transfer always credits the
remainder it just wrote. The component contracts use a single cost path.

[TokenTrace.balanceOf and transfer](../../checker/HairyCairoChecker/TokenTrace.lean)
are separate host results. They use the registered footprint and canonical
low cells. The transfer theorem also assumes a valid projected ledger.
For any amount they relate the cell interpreter to the logical transition
and derive the ordered requests for `Journal.commit`, including rollback
on failure. No successful journal execution is required as a premise.

The CPU theorem constructs a witness for the stated scenarios with fixed gas,
prices and allocation. The hash answer table and pinned class identification
are external. It does not establish uniqueness across arbitrary hints, Cairo
source elaboration for the stateful methods, or a general source-to-deployment
theorem. Both token addresses use the same class. Carries and borrows at the CPU layer, other selectors, OZ accounts and Ekubo remain open.

### Reuse on other classes

Run `python3 -I tools/check_token_components.py` after building Lean and
preparing the locked Rust dependencies. The test validates the compiled
class bytes against the existing class binding pins for both releases. It
selects `balance_of` and `transfer` by their selectors from the compiled
entry tables. Five classes exercise the same `Family.checkWith` rule as the
OZ preset, including standalone ERC20, mintable, ownable, embedded ERC20
and the four-component contract. Each receives two open balance reads,
sweeps and partial transfers to self and to another account, and one
insufficient-funds call. The latter returns `u256_sub Overflow` with a
version-specific gas counter and no writes or events. Successful transfers
return unit and put the two addresses in the event data. The policy
records the expected event prefix and gas counter for each compiled ABI.
The checker rejects missing builtin answers, swapped syscall cells,
reordered reads and writes, aliasing in event spans and stale interface
parameters. These are class executions, with the hash tuples and ABI
policy as explicit inputs. Source and deployment identity are outside
this result.

### Ordered host storage and events

`checkedHistory` constructs both the paired CPU proof and
`Synchronized`. An independent syscall interpreter starts with the
initial physical memory and an empty event log. It never copies a new
state from the token model. At each boundary it compares fourteen cells
per instance, including both metadata fields and the pending owner.
The two contract addresses are 12345 and 12346. Unresolved balance slots,
aliasing and out-of-range keys are refused.

* `Synchronized.readAt` splits at any call and read position. The value
  must equal the last committed value updated by preceding writes within
  that call, including when the call later panics.
* `Synchronized.committed` gives the final physical value at every key
  and the ordered raw event list by folding over successful calls only.
  `Synchronized.modelCell` connects the registered cells to the token
  model. `Synchronized.boundaries` gives exact host rollback on failure.

The replay rejects mutations of all 110 reads. Of 78 writes and 23
events, a failed delegated transfer rolls back two writes and one event.
The model also checks the initialized name and symbol cells, clears
pending ownership and checks the zero recipient before caller authority.
These statements concern accepted histories. They do not construct a
witness for an arbitrary new call or implement the whole Starknet OS.
