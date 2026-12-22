# 24 The Starknet host

[Chapter 19](19-end-to-end.md) proves claims about contracts that call each other, for a host that is
an argument. This chapter gives that argument: storage, events, messages, the class table, calls,
deployments, gas and rollback, as in the testing host of `cairo-lang-runner` 2.22.0
(`src/casm_run/mod.rs`, functions `execute_syscall` and `call_entry_point`). The code is in
[`spec/HairyCairoSpec/Starknet/`](../../spec/HairyCairoSpec/Starknet/).

**Status.** The host is defined, meets every requirement of the linking theorem, and agrees with the
runner on all recorded and generated runs of section 24.5, apart from one pinned difference. No compiled
contract has been proved against it yet, and no receipt or release count uses it. It models the test
host, not a sequencer.

## 24.1 Definitions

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

## 24.2 Theorems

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

## 24.3 Controls

[`Controls.lean`](../../spec/HairyCairoSpec/Starknet/Controls.lean) has one example for success, caught
failure, refused entry, a failed constructor and each stop. `cannot_catch` shows that a caller does not
get past a stop. `needs_two` shows that `closed` is false for `cap = 1`. `same_selector` compares the
selectors with those of the Sierra semantics.

[`LinkControls.lean`](../../spec/HairyCairoSpec/Starknet/LinkControls.lean) shows that the premises of
`linked` and `linked_sound` can be met. Two artifacts of one instruction read their replies from memory
that the prover chooses. `certain` proves that every accepted run of the pair gives the same report. They
are test data, not compiled contracts.

## 24.4 Correction of `Host.V1`

[`Host.V1`](host-assurance.md) ended a transaction when gas ran out inside a system call. In the runner
this is an ordinary failure that the caller can handle, so `Host.V1` was wrong. It now gives the failure
`Syscall out of gas`, and `execute_unpaid` and `execute_unpaid_call` prove it. It remains a model of one
workload. New claims should use the host of this chapter.

## 24.5 Comparison with the runner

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

## 24.6 What a claim about this host does not say

- That a sequencer behaves the same. Its limits on steps, events, calldata and depth, its own ways to
  revert, and its order of events are not modelled.
- That the Starknet OS proves these replies. A linked run has one accepted run for each frame, and the
  host serves the requests. That the proved transaction connects the two is a premise.
- Anything about fees, validation, or L1 handlers.
- That two deployments get different addresses.

## 24.7 Reproduce

```sh
make audit-axioms
make test-host                       # replay the recording and refuse the changes
make test-runners                    # run the runner again and require the same recording
python3 -I tools/check_starknet_host.py --runner build/runners/release/host-run --extra-seed 2 --count 100
```

The live run of the ERC20 calls needs `--erc20` with the class file whose SHA-256 is in the recording.
