# Check the original stateful counter from source through execution

Run one command to check the Cairo 2.22.0 example `counter_contract` and the
four entries of its compiled class. You need built HC tools and libraries,
the installed Cairo 2.22.0 Cargo fixtures, both Lean toolchains and a
[prepared VM checkout](metered-calls.md#reproduce).

```sh
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
export HC_CAIRO_VM_LEAN=/path/to/cairo-vm-lean
python3 -IB tools/check_metered_counter_source.py >counter.json
```

To supply the three original files explicitly, pass `--source` for the Cairo
file, `--class` for the Sierra class and `--compiled-class` for the CASM class.
All three must have the pinned bytes. Use `--hc`, `--checker`, `--oracle` and
`--hs` to select the tools. The environment variables `HC`, `HC_CHECK`,
`HC_ORACLE` and `HC_HS` have the same roles. Use `HC_CHECK_JOBS=1` to
limit parallel work on the metered proof modules.

Check the process exit status first. On success the single JSON object has
`ok: true`, format `hc-counter-correspondence/v1` and theorem
`MeteredCounter.Source.compose`. The `sha256` map identifies the input files,
the actual lowering artifacts, the checked instance and the source closures.
`theorems` and `native_theorems` list the transitive assumptions of each
exported result. `entries` lists the checked names, kinds and withdrawal
prices. A receipt records a check. The producer always builds the proof
again and takes no receipt or compiled proof object from its caller.

## What the theorem says

[The main theorem](../../tools/MeteredCounterCorrespondence.lean) gives a
client five facts from one successful check of the Cairo source bytes.

1. The contract reader gives exactly the four expected names, selectors,
   constructor flag and actions. Printing a tree that elaborates to that
   contract recovers the marked tokens of the decoded file.
2. The compiled class is the exact checked image. Dispatch covers its entire
   entry list in both directions.
3. For a valid initial world, an accepting VM witness exists exactly when
   the budget covers admission and the step limit covers the actual path.
4. Every accepting witness gives the model's entire receipt. The caller,
   address, selector, mode, arguments and gas agree with a source frame.
   Each attempted operation gives one source request and reply. The source
   runs with those exchanges and the same return or panic data. The world
   remains valid. A panic restores the initial storage and event list.
5. For every finite typed history the same equivalence holds at each step.
   The next entry sees the preceding call's committed or rolled-back world.

A valid world has representable keys and values, a u128 count and a 251-bit
callback address. An absent cell reads as zero. The contract and caller
addresses are 251-bit values. The public budget is a u64. The typed calls
use the Cairo testing runner. The transaction context and class hash in
the source frame can vary because no action queries them. The frame can
hold at least two calldata cells. This proof says nothing about deployment
on a particular network.

| Entry | Calldata | Withdrawal after 10,000 admission | Covered outcomes |
|---|---|---:|---|
| `constructor` | u128 count and address | 15,750 | Both writes succeed, or a failure restores both cells. |
| `get_counter` | Empty | 4,480 | Return the exact count or panic. |
| `increase_counter` | u128 amount | 28,990 | Add and emit, or restore the state on read, overflow, write or event failure. |
| `decrease_counter` | u128 amount | 53,400 | With no deployed callback, fail on read, call funding or a missing callee. |

All four entries also cover a failed withdrawal after admission. A budget
below 10,000 or an inadequate step limit admits no receipt. A successful
callback requires a different deployment model.

[The consumer examples](../../tools/MeteredCounterExamples.lean) use
the theorem for two refused invocations and a nine-call history. In that
history, one unit of gas separates a partial constructor write from success
and a failed event from success. Reads after both failed calls check the
rolled-back state. Two different callback failures leave the final count at 21.

## What is checked separately

The driver checks the original class pair, metered lowering, and all four
rows of [the finished-call source checker](24-source-to-sierra.md#248-entry-points-of-contracts).
It builds the VM instance from that same class. The new theorem connects the
source actions directly to the accepted VM receipts. It does not assume that
a generated wrapper behaves like the source. Source `Contract.Runs` constrains
the requests, their order and the ending. The VM proof supplies the exact
gas at each exchange, the remaining gas, resources, state changes and
admission conditions. A class-specific result does not establish general
compiler correctness.

[The reader test](../../tools/MeteredCounterSource.lean) compares the entire
elaborated tree, including the unreachable tail after a successful callback.
[The behavior proofs](../../tools/MeteredCounterActions.lean) use the source
expression denotation. Both modules compile against the full native HC spec
and again inside the VM kernel. Each reader must accept the original bytes
and refuse changes to the constructor, getter, addition and callback tail.

The two projects use different Lean versions. [The adapter](../../tools/metered_counter_source.py)
selects the relevant declarations from this checkout for the VM toolchain.
It keeps the source reader, action relation, frame, entry relation and
evaluator. It omits unrelated proofs and imports. It supplies the newer spelling
for list-to-string conversion and the newer Lean core arithmetic utility as
Lean definitions. Their source bytes are part of the proof identity.
The VM kernel checks the composed theorem, including the source lemmas.
The native kernel checks those same source lemmas again. Its premise
`accepts src` is checked by running the reader on the pinned bytes in both
versions of Lean. The kernel does not reduce the literal source file. No
native execution result is introduced as a proof. No theorem
transfers a compiled object between kernels. The extraction script,
input projections, executable checks and Lean installations remain in the
trust boundary. Neither a hash nor a successful differential run proves a
theorem. The CLI rejects a nonstandard axiom report.
