# Logical token transfers, account batches and settlement

The proof target is an ordered instruction interpreter over logical storage.
The proof does not cover the Cairo frontend, Sierra or CASM for an OpenZeppelin
class. It assumes resolved identities and uses a caller-supplied gas tariff.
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
pinned program on both profiles. It currently fails on uncovered obligations.
Neither this preflight nor the unsigned preview packaging target authorizes
production. A separate artifact-specific proof must still connect source
modules, ABI, concrete storage, syscall frames, metering, and the exact
deployed bytecode, including every accepting machine witness.
