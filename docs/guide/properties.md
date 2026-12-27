# State a property of a contract

This page is for people who prove in Lean what a contract does. You write the property about one call, as Starknet sees
it. You need no Sierra, no CASM and no gas. This is experimental, and [the format may change](../adr/0078-properties-of-calls.md).

A [`Call`](../../spec/HairyCairoSpec/Calls/Call.lean) has three parts:

| Part | What it is |
| --- | --- |
| `calldata` | the words that the caller gave |
| `exchanges` | each request to Starknet in order (`info`, `read`, `write`, `emit`, `other`), with its answer |
| `ending` | `returned` or `panicked`, with the words |

A property is a predicate on a call. Its first argument has the hash functions, because storage addresses are hashes:

```lean
import HairyCairoSpec.Calls.Erc20
open HairyCairoSpec.Calls

/-- A call that returns emits exactly one event. -/
def OneEvent : Property := fun _ c => c.Returns → c.events.length = 1
```

## Prove it

For `transfer`, `approve` and `transfer_from` of the [pinned OpenZeppelin ERC20](../../conformance/openzeppelin-erc20/README.md)
you start from a complete summary. [`Calls/Erc20.lean`](../../spec/HairyCairoSpec/Calls/Erc20.lean) says what each of them does, as a small
program: every check in its order, every storage cell, the event and the panic words. So you prove

```lean
∀ H c, Erc20.Follows Erc20.transfer H c → YourProperty H c
```

and need nothing from the compiler. The end of that file has two examples: `transfer` writes nothing but balances, and
`transfer_from` returns only if the allowance is enough. The folder `Calls` imports nothing else, so you can copy it into
a project with another Lean release.

## What you get

`Optimized.Answers.mono` turns your proof into a statement about the compiled code: every accepted run of the CASM, from the entry
point with this selector, is a call with your property. It holds for the original class and for each optimized class
that `hc certify NEW --original OLD` accepts. The [chapter on improvements](../spec/25-improvement.md#complete-summaries-of-a-real-token)
has the theorems and says which part the kernel of Lean checks.

## What to watch for

- **A call that panics still lists its requests.** Starknet undoes the writes and events. The format does not.
- **The answers can be anything.** Nothing says that a read gives what was written before. That needs a model of storage, which
  is yours.
- **Out of gas.** A property must also hold for the calls that the original does not finish for lack of gas, because the optimized class
  may finish them. You cannot state how much gas a call uses.
- **Only calls that end by themselves.** If Starknet stops a call, there is no `Call`, and your property says nothing.
- **It is about one contract.** What a called contract does is an answer like any other.

For another contract without loops, use `Improve/OpenZeppelin/Erc20.lean` of the checker as a pattern. To check the summaries again, run
`make test-openzeppelin`.
