# 07 Optimiser: addendum for the O2 pilot (path C, a CASM back end for hot loops)

> **History.** This is the design note of the pilot for the rule `o2`. The rule still exists, and
> `hc optimize` keeps a rewrite only if `hc-check casm-o2` accepts it. [Chapter 27](27-optimizer.md) describes the present optimizer and what each check covers.

Status: proposed addendum to [07-optimiser](07-optimiser.md) and
[07-optimiser.addendum](07-optimiser.addendum.md), written on branch `o2/casm` for the O2 pilot
(`bench/o2/`, the rule `o2` of `hs/hc-opt`). It implements part of A.5 (global ap/fp
allocation) and A.6 (loops) on **path C** of [ADR 0010](../adr/0010-proof-carrying-casm-off-chain.md):
the output is CASM, not Sierra, and is for off-chain targets only. Certificates:
[04-certificates.o2-addendum](04-certificates.o2-addendum.md).

**Nothing here is certified.** Every `hc-cert/casm-o2/v0` certificate says `"status":
"UNCHECKED"`. The outputs are tested (O2.8).

## O2.1 Pipeline

```
Cairo --upstream 2.22.0--> Sierra --hc-opt (O1: loop stores, range on)--> Sierra'
      --upstream 2.22.0 Sierra->CASM (o2-run casm)--> CASM --o2--> CASM'
```

* O1 (UNCHECKED, `hc-cert/sierra-opt/v0`) turns every self tail call into a backward `jmp` to a
  header in the same function and removes range checks its facts prove redundant.
* Upstream lowers Sierra' unchanged. That CASM is the input of O2.
* `o2` runs three program-level steps around the loop rewrite, in this order: O2-RANGE on entry
  functions, O2-INLINE on calls inside loop regions, then the loop rewrite (O2.3), then
  O2-DEADRET between rewritten functions (O2.3b). Every function none of them touches is copied
  word for word, with only relative jump and call offsets recomputed.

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

### O2-EXITDUP: the exit block after the rotated back edge (r4)

With rotation, the duplicated test's fallthrough used to `jmp` to the exit. When the exit
(the header test's fallthrough) is a straight line of at most 16 region instructions ending in
`ret` or `jmp`, a copy of it is laid out after the back edge instead. The copy runs at the
same ap offset and with the same deletion list as the original, because the back edge reaches
the exit exactly as the header does (the frame is periodic). One step per loop run; the code
grows by the block's size. Obligation OBL-O2-EXITDUP.

### O2-BOUND: an add-immediate fused into a constant sum (r4)

In a straight line,

```
A:  [X] = [R] + a, ap++        X read by nothing but A and B (on A's paths)
B:  [K] = [Y] + [X]            K holds a constant c (a pushed immediate on the line, or a prologue constant)
```

becomes `B': [fp + h] = [Y] + [R]` with a new fp home `h` holding `c - a`; `A` is deleted. `Y`
gets the value it had (`c - a - R`), so nothing else changes. The cell `A`'s `ap++` allocated
moves into `X`'s slot (a deletion whose replacement is `X`'s location), so no hole appears.
Upstream emits the shape for the `r < c` bound of a division by a constant (`r + 1`, then
`c = (c - 1 - r) + (r + 1)`, then a range check of `c - 1 - r`): recurrence's loop and the inlined
`reduce` of div12289 save one step per iteration, against one prologue push. Obligation
OBL-O2-BOUND. Value-preserving: the range-checked cell keeps its value, so the rewrite does not
rely on what the range-check builtin accepts.

### O2-COPY: copies anywhere in the body (r4)

O2-FRAME only deleted the tail's copies. O2-COPY tries every other hint-free pure copy
`[ap + 0] = [x], ap++` of the region (not a header test, not the back edge) whose cell no `call`
or `ret` consumes by position, one at a time: each is kept deleted if the loop still builds.
Readers then read `x`. A copy whose position is referenced before it (a cell written ahead) is
refused by the write-ahead rule of O2.4. This removes the argument and result copies that
O2-INLINE leaves around an inlined body. Obligation OBL-O2-COPY.

**Induction-variable slots (review 4, finding 1).** The IV rewrite redefines its slot (it holds
`d`, not `s`) and, with an affine accumulator, the accumulator's slot (`w`, not `acc`); only the
instructions the IV rewrite renders (step, exit copies, the affine multiply and add) translate
back. A deleted copy or folded increment that reads one of those slots, or that is one of those
instructions, is refused (`plan`), so its push stays. Before this,
`for i in 0..n { a = kernel(a, i) }` with the kernel inlined deleted the argument copy of `i` and
the kernel read `d` (n = 1: 4 instead of 3).

### O2-PTR: pointer increments folded into offsets (r4)

A push `q = p + k` (an immediate `k < 2^14`, `p` known before `q`) whose readers after it use `q`
only as a dereference base (`[[q] + j]`), as the `op0` of an add of an immediate, or as the source
of a non-tail copy, and which is not a header frame position, is deleted: `[[q] + j]` becomes
`[[p] + (k + j)]` and `q + k'` becomes `p + (k + k')`. This is the range-check pointer chain
around an inlined call (`rc + 2`, then `rc + 3`, then `rc + 2` becomes one `rc + 7`, the Cairo 0
shape). A reader of any other kind makes the build fail and the candidate is dropped (the
renderer never silently turns a folded pointer into a cell). Obligation OBL-O2-PTR.

### O2-INLINE: loop-free callees inside a loop (r4)

Runs before the loop rewrite, one call site at a time, re-analysing the program after each. A
`call rel` inside a loop region is inlined when:

1. the back edge is reachable from it (calls on panic paths run once; copying them only grows
   the code);
2. the callee is not the caller, has at most 96 instructions, no backward jump, every pc with a
   single ap offset, every `ret` with the same ap change `Δ`, never reads `[fp - 1]` or
   `[fp - 2]`, and only relative jumps and calls;
3. every header frame cell is pushed after the call (`K_old + o >= t_call + 2`).

The callee's body replaces the call, run at the call's ap with no return frame: at callee offset
`t`, `[fp + k]` (`k >= 0`) becomes `[ap + k - t]` and an argument `[fp + c]` (`c <= -3`) becomes
`[ap + c + 2 - t]`; each `ret` becomes a `jmp` to the return point, except the last one, which
falls through. After the call, ap is 2 lower: for every (pc, ap) after the call on its paths
(explored from the return point, back edge cut), a reference to a cell pushed before the call
moves up by 2; a reference to the two dropped frame cells, or one below the call on one path and
above it on another, is refused. Code that both the call's paths and paths without the call reach
(div12289's shared panic tails) is copied for the call's paths, laid out at the end of the
caller; jumps (and fallthroughs, with a bridging `jmp`) after the call go to the copy. The loop
rewrite then sees the callee's body as part of the loop. Obligation OBL-O2-INLINE (per site).

`#[inline(never)]` is an upstream inlining hint for Sierra generation; inlining the CASM of a
call changes no value the program computes. The Cairo 0 references keep a call per iteration in
u128_checked (`u128_checked_loop` calls `kernel`), so u128_checked's lead over Cairo 0 comes from
a rewrite a Cairo 0 programmer could also do by hand.

### O2-RANGE: the entry's range test, by the argument's type (r4)

In a function no other function calls (an entry point), upstream's lowering of
`int_range_try_new(0, end)` with `end` the last parameter:

```
P0: [ap + 0] = 0, ap++
P1: [fp + -3] = [ap + 0] + [ap + -1], ap++       d = end - 0
P2: jmp rel T if [ap + 0] != 0, ap++  %{ memory[ap] = d < 2**128 %}
F:  ...                                          d < 0: an empty range
T:  [ap + -2] = [[fp + r] + 0]                   range check of d
    [ap + 0] = [fp + r] + 1, ap++                the range-check pointer after it
```

When `end`'s Sierra type (from `--sierra`) is `u8`, `u16`, `u32`, `u64`, `u128` or `usize`, `end`
is below `2^128` by the type, so `F` is unreachable and the range check proves nothing new. P0,
P1, P2 and the check are deleted, the pointer is passed on unchanged (one range-check cell
fewer), copies of P0's cell become the immediate `0`, the code after the test reads cells pushed
before P0 3 deeper, code only `F` reached is dropped, and a `jmp` to the next instruction left
behind is dropped. The function's ap change drops by 3, which only its callers could observe;
it has none. After a call whose callee has no fixed ap change, the code must read nothing below
the callee's return cells (checked). Obligation OBL-O2-RANGE.

**Assumption (stated in every certificate):** the caller passes a value of the declared type.
**Opt-in (review 4, finding 4).** Nothing in the CASM enforces the assumption: `main(n: u32)` run
with the raw felt `n = P - 1` returns `success [0]` in 24 steps upstream, while the rewritten code
never finished (20 s and 60 s timeouts; one run reached 21 GB). O2-RANGE is therefore off by
default and enabled with the variant `range` of the rule; bench/o2 reports it as
the separate `o2_range` arm, never in the headline. Whether Starknet entry-point Serde
deserialisation guarantees the declared type for contract entry points is NEEDS-VERIFICATION.
Upstream's own code assumes this of every typed value (a `u32` add checks the sum, not the
operands). Without `--sierra` the rewrite never applies.

### O2.3b O2-DEADRET: return cells nobody reads (r4)

After the loop rewrite, for a function `g` with exactly one call site, no fixed ap change (a
rewritten loop), whose caller and itself O2 already rewrote: the return cells the caller never
reads are not pushed. The caller's code after the call is explored from the return point; a read
below the return cells, or a `ret` or `call` that consumes a return cell by position, refuses.
Every `ret` of `g` must be preceded by exactly its return pushes (a straight line, no jump into
it, each a plain push that reads nothing above ap). Dead pushes are deleted, kept ones
re-addressed, and the caller's reads of return cells re-addressed. On fib this removes the
returned `IntRange` (two pushes and the recomputation of its start) and `b`. Functions O2 did not
otherwise rewrite are left alone, so no function loses its carried `sierra-casm/v1` claims for
it. Obligation OBL-O2-DEADRET.

## O2.4 Deletion safety

A push is deleted only if:

1. no `call` or `ret` reachable from it before the back edge consumes its cell by position
   (arguments are the callee's parameter cells below `ap`, return values the function's return
   cells; sizes from upstream's type sizes, recorded by `o2-run casm`);
2. the deletions on every path into a merge are equal (else the plan is rejected);
3. it is hint-free and only defines its own cell.

The first rule exists because a test caught its absence: folding the constant `0` that a panic
exit pushes as the `PanicResult` variant broke recurrence (O2.8).

Two further rules (r4):

4. **Deletion lists name pcs, not positions.** Two branches reuse the same ap offsets for
   different cells. Until r4 the replacement of a deleted cell was looked up by its position
   across the whole region, so a deletion on one branch could redirect a reader on another. No
   review-3 workload had two deleted pushes at one position; after O2-INLINE, u128_checked did
   (the constant `5` on the hot path and a panic message on a panic path), and the gate caught
   the wrong output. Each path's list now holds the deleted pcs on that path.
5. **Cells written ahead.** A hint or an `[ap + k]` assert may write a cell above ap. Its
   position moves by the deletions below it that happen *after* the writer, as it does at its
   later readers; those deletions must be the same on every path from the writer, and a
   position referenced before its own deletion refuses the plan.

## O2.5 What O2 does not do

* **Holes.** u128_checked keeps 2701 holes: kernel's `ap += 9` pads its success branch to the
  panic branches' ap change. Removing it needs a per-variant ap change at the call site.
* **Gas.** The pilot is unmetered only; no gas batching (A.7).
* **Loops it cannot see.** One back edge per function, a pure-push prologue, a header test
  ending in `jnz` to the body. A loop O1 did not rewrite is invisible to O2.
* **Interprocedural cleanup** beyond O2-RANGE and O2-DEADRET: main's range-check pointer local
  (`ap += 1`, save, reload around the call) and the call into the loop function stay.
* **Inlining of functions with loops,** or of calls off the back-edge path.
* **Checked arithmetic.** Each `u32`/`u64` overflow check keeps its hint-driven `jnz` and
  materialises the value before its shifted range-checked copy. That is div12289's remaining gap
  (O2-status §1): the `jnz` is what makes the panic path provable, which the Cairo 0 references
  do not provide (they fail instead of panicking).
* **Variant threading.** An inlined callee's `PanicResult` tag is still pushed and tested by the
  caller, and kernel's `ap += 9` padding (u128_checked's 2701 holes) stays.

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

The r4 rewrites follow the same pattern. EXITDUP duplicates code that runs at an identical
(ap, deletion list) state. BOUND and COPY replace an existentially used cell by an equal
expression. PTR rewrites addresses into equal addresses. INLINE is the CASM call semantics
unfolded: the callee's frame is the caller's ap with the two frame cells removed, and every
caller reference moves with ap. RANGE and DEADRET remove computations whose results no reader
observes, RANGE under the stated type assumption.

## O2.8 Evidence

* `bench/o2/run.py`: every O2 variant equals upstream's status and values on every workload at
  the scoreboard input and on the differential inputs (zero-trip, one-trip, div12289's panic).
* `hc-opt-test`: an independent CASM interpreter (`hs/hc-opt/test/CasmVm.hs`) runs upstream's
  CASM and O2's on 100 random trip counts per fixture (five workloads) and requires equal returns.
  It runs `o2Program` with the default options, so it covers O2-INLINE, O2-COPY, O2-PTR,
  O2-BOUND and O2-EXITDUP; O2-RANGE and O2-DEADRET need `--sierra` and are covered by `run.py`
  only.
* `bench/o2/run.py` (r4) also runs the ablations `o2_r3` (every r4 rewrite off, which reproduces
  review 3's figures) and `o2_local` (EXITDUP, BOUND, RANGE), each against upstream at every
  differential input.
* A session-scratch sweep (not in the repository; O2-status, Commands) ran 13 flag
  configurations over trip counts 0..150 (div12289 0..300) and the two review-3 fixtures over
  0..60: 13351 runs, 0 mismatches.

Tested, not proved. Review reminder: a human reviews this addendum before it is accepted.
