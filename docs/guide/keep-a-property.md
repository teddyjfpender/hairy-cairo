# Keep a property after the optimizer

This page is for people who prove properties of a contract in Lean. If you proved one about the **original** contract, you do not
have to prove it again for the class that [`hc optimize`](optimize.md) made from it. The theorems are in
[`Improve/Carry.lean`](../../checker/HairyCairoChecker/Improve/Carry.lean), and they hold for every accepted pair of classes:

| Your property | Theorem | What you get for the optimized CASM |
| --- | --- | --- |
| does not mention gas, and holds for the original whatever each gas test says, and whatever Starknet would answer to the same request at another gas level | `carry_blind` | It holds in every covered call, also after the original has run out of gas |
| mentions gas, and more gas cannot make it false, such as "costs at most 5000, for given builtin prices and a given limit on what the called contracts take" | `carry` | It holds, or the original lacks gas in that call |
| does not mention gas, and is kept by each call of the original, whatever each gas test says, and whatever Starknet would answer to the same request at another gas level | `invariant` | It holds after every finite history of calls |
| says which kinds of system calls there are | `known_calls` | No other kind than somewhere in the original program. You prove nothing. |

A **covered call** is every accepted run of a compared function that ends and meets the
[assumptions](../assumptions.md#original). The theorems are about Sierra functions. That a selector leads to the same
function in both classes is checked by `hc certify --original` and not in Lean.

A property is about what a call shows: its system calls in order, with their data and replies, and its result or panic with
the gas that is left. Storage, events and calls of other contracts are system calls.

For `known_calls`, "the original" is the whole program and not the same entry point. Calls made by library code or by other
contracts are not in this list. So the optimized contract cannot replace its class if the original has neither
`replace_class` nor `library_call`.

These do **not** carry:

* an exact amount of gas, at the end or in a request, because the new class has more left;
* "fails with this much gas", because the new class can go on where the original runs out of gas;
* anything about steps, builtins, the fee, the ABI or the size of the code;
* anything about an entry point that is not in the comparison.

[An example](../../spec/HairyCairoSpec/Improve/CarryControls.lean) has a limit of the cost, the only storage write and an
invariant. It also has four true statements about the original that are false for the optimized one. **It is a small
model that we wrote by hand, and not compiled CASM.**

[A real token](../../checker/HairyCairoChecker/Improve/Erc20.lean) has one property of `transfer`, proved once and concluded
for the CASM of the original and of the optimized class: only the balances of the caller and the recipient can be written, and if the
call returns, the caller had the amount, and the new balance of each of them was written. To check it again, run

```
make test-property
```

The OpenZeppelin ERC20 has more: complete summaries of `transfer`, `approve` and `transfer_from`, in a format without Sierra.
[State a property of a contract](properties.md) shows how to start from them.

Use this file as a pattern for your own entry point, if it has no loop. `tools/write_excerpt.lean` writes the statements of
an entry point as a Lean literal, and `Paths.explore` lists its paths. The kernel checks your property on the literal.
`Join.reads` compares the literal with your class. That check and the one of the two classes run as Lean code outside the kernel.

**What you have to bring.** Four things are your part:

* Your property must be about the meaning of the original that the theorem uses (`Join.original`): Sierra on contents and
  not on memory cells. A proof about another model of Cairo or about raw Sierra first needs a link to it. A proof about
  **all accepted runs of the CASM of the original** is enough only if the original has such a run for each of its paths that shows
  the same as an accepted run of the optimized CASM (`Optimized.Valid.from_casm`). That can fail if there are gas tests. It is proved for small programs without
  gas tests and system calls ([`Improve/Realized.lean`](../../checker/HairyCairoChecker/Improve/Realized.lean)), and for no entry point of a
  contract. So for a contract, prove the property about the Sierra. If your proof needs arguments or replies of their declared types, make that a condition inside the property.
* Lean's kernel does not run the check of the two classes. `hc-check` does, and prints a receipt. In your Lean project
  the accepted pair (`Optimized.Valid`) is a premise.
* All [assumptions of the comparison](../assumptions.md#original) stay.
* For `invariant`, you write how a call changes the world (`next`) and which calls are possible (`calls`). Nobody checks
  this against Starknet. The invariant must hold at the start. A history has finished calls of compared functions, one
  after another. Calls that come in during another call are part of the replies, so `next` must account for them.

No command and no report uses these theorems. `hc certify` claims the same as without them.

Next: [State a property of a contract](properties.md).
