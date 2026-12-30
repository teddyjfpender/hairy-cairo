# 26 The Starknet host

[Chapter 19](19-end-to-end.md) proves claims about contracts that call each other, for a host that is
an argument. This chapter gives that argument: storage, events, messages, the class table, calls,
deployments, gas and rollback, as in the testing host of `cairo-lang-runner` 2.22.0
(`src/casm_run/mod.rs`, functions `execute_syscall` and `call_entry_point`). The code is in
[`spec/HairyCairoSpec/Starknet/`](../../spec/HairyCairoSpec/Starknet/).

**Status.** The host is defined, meets every requirement of the linking theorem, and agrees with the
runner on all recorded and generated runs of section 26.5, apart from one pinned difference. A checker relates compiled contract classes to it (section 26.8). It
accepts `transfer` and 15 more of the 19 entry points of an OpenZeppelin ERC20 class, and refuses the other
three for a stated reason (section 26.9). The claim starts at Sierra and says nothing about Cairo source.
[Section 24.8](24-source-to-sierra.md#248-entry-points-of-contracts) connects some entry points with their source.
`hc-check finished-calls` gives a receipt for this theorem, which `hc certify` reports. No release count uses it.
It is not the claim `contract-class`, which needs a [prover for whole classes](metered-calls.md) and which no class has yet.
The host models the test host, not a sequencer.

## 26.1 Definitions

| Definition | Meaning |
| --- | --- |
| `Frame cap` | One invocation: transaction, class, caller, contract, entry point, arguments, and gas before the entry charge of 10000. Its class is part of it, so a replaced class affects later calls only. |
| `World` | Storage, the class of each contract, events and messages in one order, and `stop`. |
| `Op`, `decode` | Eleven system calls, and the only place where selectors are read. |
| `Net` | Declared classes with their entry points, known block hashes, and the address of a new contract as a function. |
| `step` | One request in one world. The result is an answer or a frame to start. |
| `commit` | The world after a frame. Only a frame that returns keeps its changes. |
| `host cap n` | These as an `EndToEnd.Host`. |
| `starknet cap` | What a contract may assume about replies: gas does not grow, lists fit, and each system call has its own shape and range of results. |
| `report` | What a reader is told about the first frame. A stop hides its outcome. |

`cap` bounds each list of a frame, request or result. The theorems hold for every `cap` of at least 2,
because the host itself reports failures of two words. `releaseCap` is `2^32`.

### Prices

The compiler charges 10000 before every system call. The host charges the rest.

| System call | Price in the host |
| --- | --- |
| Storage read and write, message, replaced class, class of an address, block hash | 5000 |
| Event, execution info | 1000 |
| Call, library call | 61000 |
| Deployment | 80000 |

A call below its price fails with `Syscall out of gas` and costs nothing. A called contract gets the gas
left after the price plus 10000, which its entry charge takes again.

### Stops

A stop means that the model has no answer. It ends the whole transaction, no contract can catch it, and
`report` shows it in place of an outcome. So a gap in the model never looks like an ordinary failure.

| `Stop` | Cause |
| --- | --- |
| `unsupported` | Another system call (`Keccak`, SHA-256, SHA-512, the elliptic curves, `meta_tx_v0`), a wrong shape of arguments, or a block number that is no `u64` |
| `undeclared` | A contract whose class is not declared. No system call leads there. |
| `inflated` | A request with more gas than its frame got, or a result with more than its budget |
| `oversized` | A list longer than `cap` |
| `unanswerable` | A frame that did not end in a return, a panic or a refusal |

The runner aborts for `meta_tx_v0`. It writes its failure over the arguments of the request, which the
memory refuses, so no program ever sees the text `Meta tx is not supported.`. It also aborts for a block
number that is no `u64`.

## 26.2 Theorems

All are for every world, every frame and every `cap` of at least 2.

| Theorem | Statement |
| --- | --- |
| `closed` | Whatever the frames do, each frame sees replies that `starknet cap` allows. |
| `nesting` | A frame starts with less gas than its caller had, so calls cannot nest for ever. |
| `linked` | Contracts that are `Correct` one by one are correct together behind this host. |
| `linked_sound` | The same for contracts with the weaker claim `SoundOnly`. It speaks about runs whose frames are all in the covered domain, and does not say that a run exists. |
| `exec_sound`, `exec_complete`, `runs_unique` | The evaluator computes exactly the linked runs of the sources, and there is at most one. |
| `rollback` | A failed call, library call or deployment gives its caller exactly the world from before it, if there was no stop. For a deployment this includes the class table. |
| `runs_stopped`, `play_stopped` | A stop survives to the end of the transaction. |
| `World.read_write`, `World.read_other`, `decode_request` | A write is read back and changes nothing else. Every modelled request is understood as itself. |

`Target.SoundOnly.link` is the general form of `linked_sound`, for any host of chapter 19.

## 26.3 Controls

[`Controls.lean`](../../spec/HairyCairoSpec/Starknet/Controls.lean) has one example for success, caught
failure, refused entry, a failed constructor and each stop. `cannot_catch` shows that a caller does not
get past a stop. `needs_two` shows that `closed` is false for `cap = 1`. `same_selector` compares the
selectors with those of the Sierra semantics.

[`LinkControls.lean`](../../spec/HairyCairoSpec/Starknet/LinkControls.lean) shows that the premises of
`linked` and `linked_sound` can be met. Two artifacts of one instruction read their replies from memory
that the prover chooses. `certain` proves that every accepted run of the pair gives the same report. They
are test data, not compiled contracts.

## 26.4 Correction of `Host.V1`

[`Host.V1`](host-assurance.md) ended a transaction when gas ran out inside a system call. In the runner
this is an ordinary failure that the caller can handle, so `Host.V1` was wrong. It now gives the failure
`Syscall out of gas`, and `execute_unpaid` and `execute_unpaid_call` prove it. It remains a model of one
workload. New claims should use the host of this chapter.

## 26.5 Comparison with the runner

[`check_starknet_host.py`](../../tools/check_starknet_host.py) replays transactions that the 2.22.0 runner
executed. A frame is replayed as its requests with the replies that the runner gave. If the Lean host
answers otherwise, or starts a frame with other arguments or gas, the replay fails. At the end, storage,
classes, events and messages must be equal. Storage is compared by reading it.

| Input | Content |
| --- | --- |
| Prices | Each system call with no gas, and with one unit less than its price, the price and one more |
| Failures | Each failure text, with words inside and outside the address range |
| Rollback | Nested calls, library calls and constructors that write, publish, replace a class and deploy, then fail or not |
| Random | 40 pinned episodes of three random transactions after three deployments |
| ERC20 | The 47 calls of [`check_token_storage.py`](../../tools/check_token_storage.py) on the pinned OpenZeppelin class. Results and cells also equal the older recording of the same calls. |
| Programs | The corpus programs `sn_storage`, `sn_events`, `sn_exec_info` and `sn_calls` |

The recording has 50 episodes with 495 transactions, 673 frames and 1139 system calls, and all agree.
Four more seeds gave 400 further random episodes, which agree too. In each transaction a reply
with one more unit of gas is refused. All 72 changes of the Lean host are refused: each price by one unit
up and down, each failure text, rollback, callers, addresses, event order and others.

The runner shows the system calls of the first frame only. Nested frames report their own calls through
[`script.cairo`](../../conformance/starknet-host/script.cairo), and their gas is recovered with constants
measured on first frames of the same code. All first frames must agree on these constants. A nested
frame that runs out of gas in the middle loses its report. For such frames only the result is compared
(2 in the recording).

### Pinned difference

If a contract exists, a second deployment to its address fails with `CONTRACT_ALREADY_DEPLOYED`. The
runner has by then overwritten the class of the contract, and does not restore it. The model changes
nothing on failure. The test expects exactly this difference and fails if it disappears.

### Not compared

- The runner keeps events and messages per contract. The order between contracts, or between an event and
  a message of one contract, is a choice of the model.
- The runner cannot set resource bounds, the tip, paymaster data, data availability modes, deployment data
  or proof facts. They were compared only when empty or zero.
- `derive` is a parameter. The test takes addresses from a copy of upstream's formula, and the runner's
  replies confirm them.
- Stops, which have no counterpart in the runner.

## 26.6 What a claim about this host does not say

- That a sequencer behaves the same. Its limits on steps, events, calldata and depth, its own ways to
  revert, and its order of events are not modelled.
- That the Starknet OS proves these replies. A linked run has one accepted run for each frame, and the
  host serves the requests. That the proved transaction connects the two is a premise.
- Anything about fees, validation, or L1 handlers.
- That two deployments get different addresses.

## 26.7 Reproduce

```sh
make audit-axioms
make test-host                       # replay the recording and refuse the changes
make test-contract-class             # section 26.8
make test-runners                    # run the runner again and require the same recording
python3 -I tools/check_starknet_host.py --runner build/runners/release/host-run --extra-seed 2 --count 100
```

The live run of the ERC20 calls needs `--erc20` with the class file whose SHA-256 is in the recording.

## 26.8 Compiled contract classes

`Starknet.certify` takes a Sierra program, its CASM, the certificate, the cost table and the entry
points of both classes. If it accepts, Lean has a proof of `Certified`, and `Certified.sound` applies:

> Take any hash functions `F`, any frame, any placement and any memory that a prover commits to. If the
> platform accepts the memory for `F`, and the replies in it keep the contract `starknet cap`, then the
> Sierra program has an execution in which builtins compute `F`, with the same system calls in the same
> order, with the same gas, arguments and replies, and with the same outcome.

The functions matter. The Sierra relation of `pedersen` only says that three cells form a record. An
earlier version of this theorem left the third cell open on both sides, so it allowed any address for an
entry of a storage map. Now both sides name `F`, and a class whose program leaves a result open in any
other way (dictionaries, circuits, unchecked witnesses) is refused.

Nothing in the proof is about one contract. The code is in
[`checker/HairyCairoChecker/Starknet/`](../../checker/HairyCairoChecker/Starknet/).

| Part | What it proves |
| --- | --- |
| `Starknet/Reader` in `spec/` | `record_read`: one system call is one record, for all eleven calls. Pointers are followed and never shown. `Chain.read`: the reader finds exactly the records of a run between its two System pointers. |
| `Thread`, `Events` | `threadOk` checks that every system call uses the System pointer of the one before, through branches, calls, loops and recursion. `sameTrace`: then Sierra and CASM show one trace. |
| `Bounded` | The length of the run bounds the number of calls, so the records cannot wrap around the field. This is proved and not assumed. |
| `Tail` | The code may call the word after the bytecode, which `redeposit_gas` and `withdraw_gas` with builtin prices do. |
| `Builtins` | `answers`: every use of a builtin got the function in `F`. The argument is the one for system calls, with one linear pointer for each segment. |
| `Given` | Typing under a premise about memory. `chargedWithdraw` types `withdraw_gas` with builtin prices, given the price table. |
| `Choice` | A match on an enum with a variant that cannot exist, such as the events of a component without events. |
| `Typing` | `typed_door`: no calldata, gas amount or reply makes an invocation ill-typed. Addresses and class hashes promise no range here, because the host writes them and no libfunc asks for the range. |
| `Class`, `Sound` | Contract classes, the platform that runs them, and the theorem. `signed` checks the declared types of an entry point: the builtins in the order of the operating system, gas, System, a span, and the panic result of the corelib. `Certified.soundOnly` is the form for `linked_sound`, and `Certified.soundWithin` that for a class of which only some entry points are certified. |
| `Check` | The decision, with a printed reason for each refusal. |
| `Report` | `survey`: the answer about each entry point, first for all together and then one by one. An accepted one comes with a proof of `Covers`: for every frame that enters there, `Sound` holds in the class with all its entry points (`Certified.within`). |
| `OsCalls` | `rules_of_chain`: for each call of a chain that meets O1 to O6, the rules of the platform follow from the chain, field addresses, the bound on the trace and the price table. `Certified.sound_in_chain` is `Certified.sound` with these premises. It asks for the chain of a segment only if the called function has that builtin. |
| `OsControls` | For each condition a memory in which only this one fails and a call has a bad segment, and one chain of two calls that meets all of them. No code runs in these memories. |
| `OsWitness` | `InChain`: all premises of `Certified.sound_in_chain` for one call. `chain` and `inChain` compute them for the calls of one finished run, and take the rules for builtins from the chain and not from the call. |
| `Witness` | `answered`: a finished run, checked against every rule of the platform. It gives the Sierra execution. `claimed` adds the claim about the real class with all its entry points, with the run as evidence. |

### What it relies on

The definitions `source`, `platform`, `callArgs` and `outcomeOf`, which a reader must accept. The platform
states these facts about an accepted run:

- An address is a field element (`FieldMemory`).
- The range-check segment is good (`RcAir`, the contract `air.range_check`). For contract entries this
  also needs the operating system to chain the pointers. `rcAir_of_chain` proves it given the
  whole range segment, at most 2^64 calls, the matching entry and O1 to O6 ([chapter 2](02-trust-base.md#contract-entry-points-receive-a-mid-segment-pointer)). The
  conditions are not proved for the deployed operating system and await human review.
- Each builtin segment that the entry point receives computes its function between the pointer that went
  in and the one that came out (`BuiltinAir`: the contracts `air.pedersen`, `air.poseidon`, `air.bitwise`,
  `air.ec_op` and `air.range_check96`). `F` names the hash and curve functions. Their agreement with the intended
  Pedersen, Poseidon and EC operations remains an assumption.
- If the class charges for builtins, the price table has the seven prices of the 2.22.0 runner
  (`PriceTable`). This is more than `runtime.builtin_costs`, which only bounds them. With other prices,
  another proof is needed.
- The word after the code is `ret` (the contract `starknet_os.program_tail`).
- `fp + n * 2^16 < 2^64` for a run of `n` steps.
- Code, frame, arguments and calldata are public cells.

The other segments need the operating system in the same way, with conditions of their own
(`Trust.OsSegmentChain`). The named contracts stay off in the release gate.
The [audit of #163](os-assumptions.md) traces the premises and their limits. The ordinary class report
uses `Certified.within`, with the platform rules assumed. It never checks a deployed OS or bootloader.
`Certified.sound_in_chain` is a conditional way to supply those rules. A matching program hash alone
does not supply them. The proof tracks no AddMod or MulMod use. An unused modular signature slot
still requires a batch premise, and `inChain` refuses it.

### What it does not say

- Anything about Cairo source. The claim starts at Sierra. The front end is not covered.
- That a called contract, a deployment or L1 handler does anything. Calls are system calls with a reply.
- That an accepted run exists. The claim is `SoundOnly` and not `Correct`. `Certified` alone would also hold
  for a class that never runs. So `Certified.soundOnly` needs one accepted run as evidence, of a frame that
  is not turned away. For all other frames it does not say that a run exists. `shown_covered` proves that
  the restricted domain loses no accepted run.
- That the replies are those of `host`. `linked_sound` says that, for classes that are linked.
- Anything useful about steps. The bound is `2^48`.

### Refused contracts

| Reason | Example |
| --- | --- |
| `withdraw_gas` on a counter without a known bound. The counter came back from a system call, or a refund gave more than the withdrawals before it. Nothing in the proof system bounds that word, and `withdraw_gas` needs a bound. | A loop that writes storage |
| A small integer that comes from memory, such as a block time or the result of a bit operation, where a libfunc needs its range | `(a & b, a \| b)` as a pair of `u128` |
| A system call that the host does not have, anywhere in the class | `keccak_syscall` |
| A result that Sierra leaves open, anywhere in the class | `Felt252Dict`, circuits |

| A result type that is not the panic result of the corelib, even with the same form. The type is known by its identifier. Debug names are never read. | A user enum with the same two variants |

The host contract says that gas does not grow, and the segment rule bounds the bits. Both speak about the
records of a finished run. An ill-typed invocation is a point where the Sierra program is stuck, and
nothing is known there about the rest of the run. So neither can be used for typing. A way out is a
relation for `withdraw_gas` that is defined for every counter: then the program is never stuck there, all
records are found, and the host contract bounds them. That changes a libfunc relation and its proof.

### Test

`make test-contract-class` compiles
[`ledger.cairo`](../../conformance/contract-class/ledger.cairo) from Sierra with both backends. The contract
uses storage, an event and execution information. A second contract,
[`balances.cairo`](../../conformance/contract-class/balances.cairo), adds storage maps, Pedersen, Poseidon, bit
operations and builtin prices. The test

- certifies its four entry points;
- replays nine finished runs of the 2.22.0 runner through `answered`. They include panics, too little gas
  and wrong calldata. The trace and the result must be the recorded ones. The runner gives selector 0 to
  a first frame, so the entry point is listed under 0 there;
- changes every cell of the system call records of these runs in two ways. The run must be refused or
  show other calls;
- replays seven runs of the second contract. The table for `F` holds hashes that the test computes again. Every
  changed cell of a builtin record and every changed price must be refused;
- replaces a hash by another value everywhere in memory. The code runs to its end, and the rule for the
  segment must be what refuses the run;
- runs six calls of the second contract one after another in one memory, among them the constructor and a panic. A small
  calling program ([`chain.rs`](../../bench/host/runner/src/chain.rs)) hands the builtin pointers on and checks them as the
  conditions O1 to O6 ask. It is **not** the Starknet operating system. All premises of `Certified.sound_in_chain` must
  hold for each call. Then every cell with a check of the calling program and every cell of a builtin record
  is changed, and every range check of the calls becomes `2^128`. The conditions must refuse each change.
  The test also changes the endpoints and each input and output pointer separately. It requires O1 or
  O2 to fail as appropriate and checks the slot order against the official compiled class.
- changes selectors, storage addresses, operands and immediates of the code. Every change must be refused.
  `--every-word` changes every word of the code;
- changes the entry points, the Sierra program and the cost table. Each must be refused for its own reason.
  One change turns the result into a user type with the form and the debug name of a panic result;
- replaces every debug name. The answer must stay the same;
- requires the first three refusals of the table above.

[`ClassControls.lean`](../../checker/HairyCairoChecker/Starknet/ClassControls.lean) has the controls
inside Lean: wrong selector, address, gas, event data and end pointer, the failure flag 2, wrong
hashes, bits and prices, and result types that only look like a panic result.

The answer for each entry point of a contract class comes from the checker. `hc certify` compiles the class, makes the
table of entry points and accepts only the receipt that fits these files ([the claims](../certify.md#calls-of-a-contract)):

```sh
hc certify token.contract_class.json --require finished-calls-listed --json
hc-check finished-calls sierra.json casm.json cert.json costs.json class-entries.json --json
```

`class-entries.json` has the rows `[selector, function, offset]` of the lists `external`, `constructor` and `l1_handler`. This command also reads
an older file without `l1_handler`. It has no model of a message from L1, so the answer says nothing about that list, whether it is there or not.

The receipt has the digests of the five files, and for each entry point the premises of its theorem or the reason
against it. The scope `every-entry-point` means that one certificate covers all of them. `tools/test_certify.py` forges
the receipt in every field, and gives the checker files of two classes, exchanged offsets, an offset inside a
function, an internal function and one selector for two functions.

To replay finished runs of a class as well:

```sh
python3 -I tools/check_contract_class.py --hs HC_HS --class a.contract_class.json b.contract_class.json
python3 -I tools/check_contract_class.py --hs HC_HS --class token.contract_class.json --scenario runs.json
```

## 26.9 Real contracts

### An ERC20 token

The class is `ERC20Upgradeable` of OpenZeppelin's `cairo-contracts`, a release build by Cairo 2.22.0 with
5946 Sierra statements and 8604 words. Its SHA-256, the expected answers and the runs are in
[`erc20.json`](../../conformance/contract-class/erc20.json). The class file itself is not in the repository.

```sh
python3 -I tools/check_contract_class.py --hs HC_HS --erc20 input.contract_class.json
```

| Layer | State |
| --- | --- |
| Cairo source to Sierra | **Not proved.** The claim starts at the Sierra program in the class file. |
| Sierra to CASM, soundness | Proved for `transfer`, `transfer_from`, `transferFrom`, `approve`, `allowance`, `balance_of`, `balanceOf`, `total_supply`, `totalSupply`, `decimals`, `owner`, `transfer_ownership`, `transferOwnership`, `renounce_ownership`, `renounceOwnership` and `upgrade`, for all frames and all accepted memories, under the premises of section 26.8 |
| Sierra to CASM, existence of a run | Not proved in general. One finished run that returns is checked for each of the 16, and five panics of `transfer`. |
| `name`, `symbol`, constructor | Refused: `withdraw_gas` in a loop that reads or writes storage |
| Compiled words | The certified code has the words of upstream's 2.22.0 compiler. |
| CASM to a STARK, sequencer, Starknet OS | Not covered (section 26.6) |

`transfer` makes ten system calls and uses four Pedersen records in the run that returns. Each run is checked
under selector 0, as the testing host made it, and again under the real selector with the entry table of the
whole class. The second memory differs only in the selector cell of the execution information, which the
code does not read.

What the claim says about tokens is what the Sierra program does. What one call of `transfer`, `approve` or `transfer_from` does is
proved in [chapter 25](25-improvement.md#complete-summaries-of-a-real-token), for the same program. That a history of calls
conserves the supply, for example, is not proved here.

### The example classes of the compiler

These are the 17 pinned classes of `cairo-lang-starknet` 2.22.0. `tools/certify_coverage.py` runs `hc certify --require finished-calls-listed` on each,
and [`certify-coverage.json`](../../conformance/certify-coverage.json) has the answer for every entry point. `make check`
compares it.

| Result | Classes | Entry points |
| --- | ---: | ---: |
| `finished-calls`: every entry point accepted in one certificate | 11 | 92 of 92 |
| `finished-calls-listed`: some accepted | 2 | 7 of 12 |
| Refused as a whole | 4 | 0 of 12 |

`token_bridge` is accepted except for its L1 handler. Of `account`, only the constructor is accepted.
The three validation entries pass the raw-cell equality check at statement 612. They now stop
at statement 990, where the host has no typing rule for `ec_state_try_finalize_nz` on three raw
cells. The `__execute__` entry withdraws gas on a counter without a known bound. The four refused classes are
`circuit_contract`, `libfuncs_coverage`, `max_entrypoint` and `test_contract`. For all of them the control-flow check
has no rule for something in the code. No run is replayed for any of these classes.

### The release classes

These measurements predate the changes to raw-cell equality, price provenance and gas bounds
in the [December class checks](os-class-rebuild.md). The following counts and refusal reasons
describe the archived run. They have not been remeasured with the new checker.

`hc certify` with the check `finished-calls`, without any other change, on the 256 distinct release classes of
[`bench/ecosystem`](../../bench/ecosystem/README.md). It certifies the step from Sierra to CASM for all of them. The
table is about calls that end. No Lean file names one of the classes. The answers are in
[`release-classes.jsonl`](../../conformance/contract-class/release-classes.jsonl).

| Result | Count |
| --- | ---: |
| Entry points accepted (external and constructor) | 2047 of 3934 |
| Classes with at least one accepted entry point | 221 of 256 |
| Classes with all these entry points accepted | 36 |
| Classes with the claim `finished-calls`. One more has an L1 handler. | 35 |
| Classes refused as a whole, with 338 entry points | 23 |

Many of these classes are mocks or tests. Without the 138 whose module path contains `mock` or `test`, 1078
entry points are accepted in 89 of 118 classes. Entry points of the same library code recur in many classes,
so these are not 2047 different programs. The CASM of `hc` has the words of the official compiler for all 256 classes.
No gate repeats this measurement, because it takes more than an hour. A few large classes need several minutes each.

| Why refused | Entry points |
| --- | ---: |
| An integer from memory without a known range | 847 |
| `withdraw_gas` on a counter without a known bound, or with a price table as an argument | 679 |
| A call that needs an argument with a range or a bounded counter | 23 |

| Why the whole class is refused | Classes |
| --- | ---: |
| The control-flow check has no rule for something in the code. In the one class that was examined, this is a call to the `ret` before a table of constants. | 16 |
| A system call outside the host | 7 |

These are the first reasons found, and others may be behind them. **Accepted entry points of this survey
have no run as evidence.** `Certified.sound` holds for them, but it would also hold for an entry point that
never finishes. Only the runs of section 26.8 and of the ERC20 class show that it is about something.

A class that `hc optimize --contract` rewrote can lose entry points here. In the example of
[the guide](../guide/optimize.md#contracts-and-never-dearer), the new division uses a form of `bounded_int_mul` that the
check has no typing rule for.
