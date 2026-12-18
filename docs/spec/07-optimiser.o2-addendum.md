# 07 Optimiser: addendum for the O2 pilot (path C, a CASM back end for hot loops)

Status: proposed addendum to [07-optimiser](07-optimiser.md) and
[07-optimiser.addendum](07-optimiser.addendum.md), written on branch `o2/casm` for the O2 pilot
(`bench/o2/`, `hs/hc-opt` executable `hc-o2`). It implements part of A.5 (global ap/fp
allocation) and A.6 (loops) on **path C** of [ADR 0010](../adr/0010-proof-carrying-casm-off-chain.md):
the output is CASM, not Sierra, and is for off-chain targets only. Certificates:
[04-certificates.o2-addendum](04-certificates.o2-addendum.md).

**Nothing here is certified.** Every `hc-cert/casm-o2/v0` certificate says `"status":
"UNCHECKED"`. The outputs are tested (O2.8).

## O2.1 Pipeline

```
Cairo --upstream 2.19.6--> Sierra --hc-opt (O1: loop stores, range on)--> Sierra'
      --upstream 2.19.6 Sierra->CASM (o2-run casm)--> CASM --hc-o2--> CASM'
```

* O1 (UNCHECKED, `hc-cert/sierra-opt/v0`) turns every self tail call into a backward `jmp` to a
  header in the same function and removes range checks its facts prove redundant.
* Upstream lowers Sierra' unchanged. That CASM is the input of O2.
* `hc-o2` rewrites each function that has exactly that shape (one backward `jmp rel` to a header
  inside the function) and copies every other function word for word, recomputing only relative
  jump and call offsets.

The input is the CASM upstream emits; O2 does not lower Sierra itself. That keeps the pilot to the
part of path C that the census says matters (loop frames and copies, `docs/research/cairo0-gap.md`
§2), and every instruction O2 does not touch keeps upstream's per-libfunc body. The price: O2 can
only remove what it can recognise in CASM, and its correctness argument is about CASM, not LIR
(ADR 0010 names LIR->CASM as the eventual path C).

## O2.2 The lifted loop

For a loop function `F` with header `H` and back edge `J`:

* **Iteration-relative cells.** At `H`, `t = 0`. Every instruction reachable from `H` without
  taking `J` is executed with a single `t` (its ap offset from the header), else the pass refuses
  the loop. An operand `[ap + k]` of an instruction at `t` names cell `t + k`: `t + k < 0` is the
  **header frame** (loop-carried state), `t + k >= 0` a cell this iteration writes; `[fp + c]`
  with `c <= -3` is an argument. Callee frames are opaque: a `call` advances `t` by
  `2 + Δ(callee)`, where `Δ` is the callee's ap change, equal on every `ret` (else refused).
* **Floating code.** Upstream sometimes merges exit paths with different ap offsets (it lost ap
  tracking there; div12289's panic paths). Code reachable from such a merge is kept word for word.
  It may read cells below the merge only if, on every incoming path, those cells lie in this
  iteration and above every deleted cell (OBL-O2-FLOAT).
* **Prologue.** The code from `F`'s entry to `H` must be pushes of arguments or constants (O1's
  entry stores). It gives every header cell's initial value.
* **Header test.** `H` starts with straight-line hint-free asserts and a `jnz` whose target is the
  body; the fallthrough is the loop exit.
* **Tail.** The maximal run of hint-free pushes `[ap + 0] = ..., ap++` right before `J`, entered
  only by fallthrough: upstream's re-push of loop-carried values (O1's `store_temp`s).
* **State.** The header cells the region reads. For each, its **back value** is the cell at
  `K_old + o` when `J` runs (`K_old` = cells one iteration pushes).

## O2.3 Rules

### O2-FRAME: copies out of the loop (07 addendum A.5)

Each tail copy `[ap + 0] = [x], ap++` is a deletion candidate. Following deleted copies, a state
cell `o`'s back value resolves to:

| resolves to | meaning | new location |
|---|---|---|
| a cell `T >= 0` this iteration computed | value computed in place | frame offset `φ(T) - K_new` |
| header cell `o` itself | invariant | its fp home (the argument it was pushed from) for the whole loop |
| another header cell `o2` | pass-through (`a' = b`) | `ψ(o2) - K_new`: one period deeper, no copy |
| an argument or constant | not placeable | keep the copy |

`φ(T)` is `T` minus the deleted cells below it on the path; `K_new = K_old - |deleted on the back
path|`. Cycles (swaps) and two state cells claiming one offset are broken by keeping a copy. The
result is the periodic layout hand-written Cairo 0 uses (`fib_ap3`: `a` at `-4`, `b` at `-2`).

### O2-CONST: constants folded or hoisted

A push of an immediate inside the loop is deleted and its readers use the immediate (an `op1`,
a `ResOperand` of a hint, a swapped commutative `op0`) or, if a reader needs a cell (a builtin
input in poseidon_chain), an fp home pushed once by the prologue. Choices are greedy per push;
one that makes the loop unbuildable (a merge with unequal deletions, a cell-only reader) is
dropped.

### O2-IV: the exit-test induction variable

If the header test is `d = x - y` (one assert deducing the fresh cell) and `jnz d`, with `s` one
of `x`, `y` a state cell stepped by `s' = s + k` and the other `e` invariant, and `s` is read
nowhere else except by pure exit copies, the loop carries `d` in `s`'s slot: the test is deleted,
the step becomes `d' = d + sign * k`, each exit copy of `s` becomes one assert that recomputes
`s = e + sign * d`, and the prologue computes `d0`. fib and recurrence's `for _ in 0..n` become
count-down loops, the Cairo 0 shape.

### O2-AFFINE: the felt252 accumulator shift

When the body also reads `s` once, as `acc' = a * acc + s` (`a /= 1` in the field, `a * acc`
pushed and read only there), O2-IV still applies: `acc` is carried as `w = acc + c` with
`c = e / (a - 1)` (an fp home), so `w' = a * w + sign * d` and each exit copy of `acc` becomes
`acc = w - c`. On felt_loop this derives Cairo 0's `HALF` shape (`c = n / 2`). The identity holds
in every field of characteristic `> 2`, so it is only applied to felt252 code (every CASM value
is a felt252; a `u*` value would never reach this shape because O1 keeps its range checks).

The add's own cell holds `w'`, not `acc'`, after the rewrite. So the rewrite also requires that
nothing but the back edge reads that cell in the same iteration. Review 3 found that without this
condition, `x = x * 3 + i; y = y + x` (and `y = y * x`) read `x + c` (hs/hc-opt test fixtures
`two_acc`, `acc_mul2`, which are now regression tests).

### O2-ROTATE: loop rotation

The header test is duplicated before the back edge, whose `jmp` becomes the duplicated test's
`jnz` to the body, followed by a `jmp` to the exit. Each iteration saves the `jmp` (A.6's "loop
rotation", which path S cannot express).

### The prologue

The function's prologue is replaced by pushes of the new frame in offset order: fp homes first
(hoisted constants, `c`), then each frame offset's initial value (an argument, a constant, `d0`,
`w0`, or `0` for a gap). The pass refuses any prologue that is not pure pushes.

## O2.4 Deletion safety

A push is deleted only if:

1. no `call` or `ret` reachable from it before the back edge consumes its cell by position
   (arguments are the callee's parameter cells below `ap`, return values the function's return
   cells; sizes from upstream's type sizes, recorded by `o2-run casm`);
2. the deletions on every path into a merge are equal (else the plan is rejected);
3. it is hint-free and only defines its own cell.

The first rule exists because a test caught its absence: folding the constant `0` that a panic
exit pushes as the `PanicResult` variant broke recurrence (O2.8).

## O2.5 What O2 does not do

* **Holes.** u128_checked keeps 2701 holes: kernel's `ap += 9` pads its success branch to the
  panic branches' ap change. Removing it needs a per-variant ap change at the call site.
* **Gas.** The pilot is unmetered only; no gas batching (A.7).
* **Loops it cannot see.** One back edge per function, a pure-push prologue, a header test
  ending in `jnz` to the body. A loop O1 did not rewrite is invisible to O2.
* **Interprocedural cleanup.** Call/return copies (main pushes `IntRange`, the loop returns it,
  main drops it) stay; this is most of fib's 9-step gap to Cairo 0.
* **Inlining.** `#[inline(never)]` callees (kernel, reduce) keep their calls, as in the Cairo 0
  references.

## O2.6 Soundness argument (informal, UNCHECKED)

For each loop the claim is a simulation: at every header entry, the new frame holds what the old
frame held (by the location map), and every kept instruction asserts the same relation between
the same values. Writes in CASM are assertions on write-once memory, so an instruction that reads
the same values and asserts the same relation constrains the same outcome; a deleted copy or
constant only named a value another location already holds. The induction and affine rules
replace a state cell by an invertible affine image of it (`d = sign*(s - e)`, `w = acc + c`),
which every reader is rewritten through. Rotation duplicates a pure test. A proof would be by
induction over header entries with this map as the invariant; it does not exist yet.

## O2.7 Protocol

O2 output is CASM for off-chain execution (ADR 0010 path C). It is never a Starknet contract
class. Whether stwo-cairo or the bootloader accept this CASM shape (backward `jnz`, fp homes,
`ap` advancing per iteration) is **NEEDS-VERIFICATION** against their pinned sources; o2-run runs
it under upstream's own entry wrapper and VM.

## O2.8 Evidence

* `bench/o2/run.py`: every O2 variant equals upstream's status and values on every workload at
  the scoreboard input and on the differential inputs (zero-trip, one-trip, div12289's panic).
* `hc-opt-test`: an independent CASM interpreter (`hs/hc-opt/test/CasmVm.hs`) runs upstream's
  CASM and O2's on 100 random trip counts per fixture (five workloads) and requires equal returns.

Tested, not proved. Review reminder: a human reviews this addendum before it is accepted.
