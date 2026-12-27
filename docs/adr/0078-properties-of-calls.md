# 0078. State properties of a contract about its calls, and carry them to the CASM

Proposed. The people who will write the properties have not answered yet.

## Context

One team proves what a contract should do. This project proves that compiled code does what the Sierra does. Both proofs have to meet
at one statement. The statements that we have (`Join.EveryRun`, `OnCalldata`) speak about Sierra values, memory and gas.
Somebody who writes a property of a token should not have to know any of that, and may use another Lean release.

## Decision

A property is a predicate on **one finished call as Starknet sees it**: the calldata, the requests in order with the answers,
and the ending. The hash functions are a parameter. The format is
[`Calls/Call.lean`](../../spec/HairyCairoSpec/Calls/Call.lean). It imports nothing, and compiles with Lean 4.37.1 and 4.23.0-rc2.

`Improve/Calls.lean` of the checker reads a run as such a call and proves the bridge: a property of all paths of the original Sierra
entry point holds for every accepted run of the original CASM and of each accepted optimized CASM that satisfies [the premises about a
run](../guide/properties.md#the-premises-about-a-run).

For a real entry point we do not prove one property after another. We prove a **complete summary**: a small program (`Behaviour`)
whose runs include every finished call. The summary fixes the requests and the ending, and says nothing about the answers: it also has a run with
a caller of `2^255`. So the theorems say a second thing, `Call.WellFormed`: every word is a field element, and each successful answer has the
form of its request. A property that follows from these two needs no compiled code. Not every true property does. That the caller is a
contract address, for example, is in neither.

## Out of gas

The optimized class may finish a call where the original runs out of gas. So a property must hold on all paths of the original,
whatever each gas test says. The summary says `gas` at the place of the test, and that test may fail for any reason.
Starknet can also stop a call from outside. The format has the ending `outOfGas` for this. No theorem here gives it, because they are
about calls that end by themselves.

## Alternatives

- **Properties of Sierra values.** Exact, but they contain arenas, offsets and pointers, and they change with the compiler.
- **Storage before and after instead of requests.** Shorter for many properties. But it needs a model of storage and of rollback,
  and the other team owns that model. It can be computed from the requests. The other direction is not possible.
- **Events and calls by name.** That needs the ABI. Names can be added on top of words.
- **A list of paths instead of a program.** The kernel checks such a list, with 486 paths for `transfer_from`. A person cannot
  review it.

## Consequences

The words of the format are plain numbers. A property has to say itself which cell is a balance, as `Calls/Erc20.lean` does. The execution info has only the
caller, the contract and the selector. A property about the block or the transaction needs a larger `info`. Any other system call
appears as `other`, with its words.

The proof of a summary works for entry points without loops, for at most a few thousand steps on all paths together.

## Open questions

- Is one call the right unit, or should a transaction with nested calls be part of the format?
- Should the answer to `info` have more of the execution info?
- Should `Call.WellFormed` also bound the caller and the contract by `2^251`? That needs the type of the execution info in the proof.
- Are the panic words part of what a property should fix, or only that it panics?
