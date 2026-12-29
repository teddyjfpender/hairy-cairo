# 04 Certificates: addendum for the O2 pilot (`hc-cert/casm-o2/v0`)

> **History.** This was the proposal for the second optimizer pilot. Today `hc optimize` keeps a rewrite only if
> `hc-check casm-o2` accepts it. The program `hc-o2` is now the rule `o2` of `hc-opt`. [Chapter 27](27-optimizer.md) describes the present certificate and what each check covers.

Status: proposed addendum to [04-certificates](04-certificates.md), written on branch `o2/casm`
for the O2 pilot ([07-optimiser.o2-addendum](07-optimiser.o2-addendum.md)). It does not change
chapter 04 or the checker.

An O2 program carries two certificates:

| certificate | covers | checked |
|---|---|---|
| `hc-cert/sierra-casm/v1` (§4.2), carried over by `hc-o2 --v1` | every statement in a function O2 did not rewrite | **yes**, by `hc-check sierra-casm`, where `hc-hs` can certify upstream's CASM (O2C.3) |
| `hc-cert/casm-o2/v0` (this addendum) | the functions O2 rewrote: CASM -> CASM | **no**: `"status": "UNCHECKED"` |

The O1 step (Sierra -> Sierra, `hc-cert/sierra-opt/v0`) is also UNCHECKED. **No O2 program is
certified end to end.**

## O2C.1 Format

```json
{
  "format": "hc-cert/casm-o2/v0",
  "status": "UNCHECKED",
  "checker": "none: hc-check has no casm-o2 entry yet",
  "inputs": {"casm": "<upstream CASM (o2-run casm JSON)>", "optimised": "<O2 CASM>", "sierra": "<Sierra it came from>"},
  "target": "off-chain (ADR 0010 path C)",
  "assumptions": ["..."],
  "obligations": [{"id": "OBL-O2-…", "function": "<name>", "statement": "…", "status": "UNCHECKED"}],
  "inlined": [{"kind": "range | inline | dead-return", "caller": "<name>", "call_pc": <pc>, "callee": "…", …}],
  "loops": [{"function": "<name>", "applied": true, "witness": {…}}],
  "pc_map": [[<old pc>, <new pc>], …]
}
```

The CASM files are the `o2-casm/v0` JSON `o2-run casm` writes (README of `bench/o2`). `pc_map`
lists every old instruction that survives at its new pc.

`witness` per rewritten loop: `header_pc`, `back_edge_pc`, `k_old`, `k_new`, `deleted_pushes`
(old pcs), `fp_homes` (what each prologue home holds), `frame` (each state cell's old offset ->
new location), `induction_variable` (slot, test and step pcs, sign, `e`, and `affine` with `a`
and its pcs, or `null`), `rotated`, `prologue` (the old frame's initial sources), `glue_cells`,
`header_test`, `tail`, and (r4) `exit_duplicated` (the exit pcs copied after the back edge),
`mid_copies` (deleted non-tail copies), `pointer_folds` (`pc`, `base`, `offset`) and
`bound_fusions` (`deleted_pc`, `assert_pc`, `x`, `home`, `c_minus_a`).

`inlined` (r4) lists the program-level steps in the order they ran: `range` (O2-RANGE, the
entry function, the pc of `d = end - start`, the parameter type), `inline` (O2-INLINE, the call's
pc, the callee, its ap change, the caller instructions moved, the callee instructions copied and
the shared instructions copied) and `dead-return` (O2-DEADRET, the call's pc, the callee, minus
the number of return cells dropped; there `callee_instructions` counts the deleted pushes). Each `pc` is a pc of the program that step started from
(after the steps before it), not of the input; `pc_map` composes all steps.

## O2C.2 Obligations (checked by `hc-check casm-o2`, under a trusted lift; see O2C.5)

Per rewritten function, together they state that the new function simulates the old one (07
addendum O2.6):

| id | statement |
|---|---|
| OBL-O2-SIM | every kept instruction is the old one with each cell reference replaced through the witness's location map, so it asserts the same relation between the same values |
| OBL-O2-FRAME | at every header entry the new frame holds the old frame's values: the prologue establishes it, one iteration preserves it |
| OBL-O2-DELETE | every deleted push only defined its own cell, is read only through its replacement, and is not consumed by position by a `call` or `ret` |
| OBL-O2-ROTATE | the duplicated test before the back edge is the header's test for the next iteration |
| OBL-O2-IV | when present: carried `d = sign * (s - e)` at every header entry |
| OBL-O2-AFFINE | when present: carried `w = acc + e / (a - 1)` at every header entry (felt252 identity) |
| OBL-O2-FLOAT | code after a merge of different ap offsets is word for word and reads no moved cell |
| OBL-O2-RELOC | relative jump and call offsets land on their old targets' new pcs; untouched functions are word for word |
| OBL-O2-EXITDUP | (r4, when present) the exit copy after the back edge runs at the original's ap offset and deletion list |
| OBL-O2-BOUND | (r4, when present) `X = R + a; c = Y + X` became `(c - a) = Y + R` with `X` read nowhere else, so `Y` keeps its value |
| OBL-O2-COPY | (r4, when present) each deleted non-tail copy was a fresh push of a known cell, referenced by nothing before it, consumed by no call or ret by position |
| OBL-O2-PTR | (r4, when present) each folded `q = p + k` was read only as a dereference base, an add of an immediate or a copy source |
| OBL-O2-INLINE | (r4, per site) the callee's body at the call's ap without the return frame; caller references to cells pushed before the call moved up by 2; shared tails copied |
| OBL-O2-RANGE | (r4, per site) the out-of-range branch of `int_range_try_new(0, end)` is unreachable because `end` is unsigned and below `2^128` by its Sierra type; ASSUMPTION: the caller passes a well-typed value |
| OBL-O2-DEADRET | (r4, per site) the dropped return cells are read by no instruction and consumed by no `ret` or `call` of the only caller |

The certificate's `assumptions` now also state the O2-RANGE type assumption and that, after a
call whose callee has no fixed ap change, upstream's code reads nothing pushed before the call
ap-relatively (O2-RANGE checks it for the code it moves).

The certificate still writes `"status": "UNCHECKED"` per obligation (O2 is not changed on
this branch); `hc-check casm-o2` checks them together, not one by one (O2C.5).

## O2C.5 `hc-check casm-o2 <old> <new> <cert>` (translation validation)

`hc-check casm-o2` (also via `hc-check <cert>` for format `hc-cert/casm-o2/v0`, with
`inputs.casm` / `inputs.optimised` relative to the certificate) checks each rewritten function by
symbolic execution, not by replaying the obligations one at a time:

1. **Lift** (`checker/HairyCairoChecker/Opt/Exec.lean`, *trusted, not proved*). Both functions
   are executed symbolically into a `LoopProg` (`spec/HairyCairoSpec/Opt/Loop.lean`): an entry
   tree from the function entry to the cut point, and a body tree from the cut point back to it
   or to `ret`. The cut point is the old loop's body (the target of the header test's `jnz`), so
   rotation is invisible. Values are polynomials over the felt252 field in the cells below the
   cut `ap`, the arguments and *events* (calls, hints, memory reads, keyed by kind and position
   on the path). Assumptions:
   - LIFT-1: `ap` only grows inside a function; cells at and above `ap` are unwritten.
   - LIFT-2: a call's callee is a black box: its arguments are the event, its returns fresh event
     atoms; the same call at the same position returns the same values in both programs.
   - LIFT-3: a hint's outputs are fresh atoms named by hint kind, literal inputs and position;
     its effect on memory is only those outputs.
   - LIFT-4: a deduction (`x = y + z`, `x = c * y` with `c ≠ 0`) is a unique solution.
   - LIFT-5: a read of memory not written on the path (`[[c] + k]`) is an event.
   - LIFT-6: the CASM model is the felt252 field with the VM's instruction semantics as decoded
     by `o2-casm/v0`; nothing about `jnz`, `ret` or `call` encoding is proved here.
   - LIFT-7 (review 4, finding 5): the `o2-casm/v0` IR is what upstream's assembler turns into the
     executed words; casm-o2 never sees bytecode. The parser rejects the IR instructions the
     assembler cannot encode and the lift would misread (`inc_ap` on a `call`, a `ret` or an
     `ap +=`); the rest of the assembly step (offset ranges, word layout) is trusted.
   - Bounds (review 4, finding 6): every lifted segment is acyclic, so a path longer than its
     function's code (it revisits a pc without reaching the cut) refuses the lift, and one segment
     may visit at most 1000000 instructions over all its paths. Both only refuse (incomplete,
     never unsound); before them a 66-instruction u64 loop ran the checker to 49 GB.
2. **State map** (`Opt/O2.lean`). From the witness: new header cells as polynomials over the old
   ones (frame relocation; IV `d = sign·(s − e)`; affine `w = acc + c` with `c` in an fp home),
   and invariant cells (`fp` homes, folded constants) as values. Every new body cell read must be
   in the map; every old cell that matters must be written on every old `next` path.
3. **`checkLoop`** (`Opt/Sim.lean`): entry trees agree under the map, and the old body with
   invariants substituted agrees with the new body with the map substituted: same branch
   conditions (up to sign), same events, same returned values, next cells related. Equality is
   by a sound normaliser (`Opt/Canon.lean`).
4. **`checkLoop_sound`** (proved): acceptance implies `LoopProg.Equiv` of the two models for all
   arguments, event value sequences and fuel. Field identities for IV, AFFINE (including why
   reading the shifted cell breaks it, review 3) and ROTATE are in `spec/.../Opt/Rules.lean`.
5. Functions O2 did not rewrite must be equal after relocation (OBL-O2-RELOC).

So the guarantee is: if the lift is faithful (LIFT-1..6), the O2 function computes the same
outputs and events as the old one.

Coverage of the r4 rewrites (measured on integrated `main`, O2-status §3): EXITDUP, BOUND, COPY
and PTR are checked by the same rule. O2-INLINE is not: the old loop's call is an event (LIFT-2)
with no counterpart in the new loop, so every inlined output is rejected. O2-RANGE and O2-DEADRET
change the entry function, which step 5 requires to be equal after relocation, so their outputs
are rejected (OBL-O2-RELOC). Their obligations above remain UNCHECKED. The same machinery checks O1-LOOP (`hc-check o1-loop`,
O1-status §4).

## O2C.3 Carrying `sierra-casm/v1` over (checked)

`hc-o2 <casm> -o <out> --cert <o2 cert> --v1 <v1 in> <v1 out>` rewrites a v1 certificate for
upstream's CASM into one for the O2 CASM:

* each statement's `pc` moves through `pc_map` (a vanished instruction maps to the next kept one);
  `code_size` becomes the new size; `scope` becomes `partial`;
* every statement of a rewritten function becomes `impl: uncertified` (no hints), except
  `function_call` and `return`, which the checker re-checks as glue at their new pcs;
* every other statement keeps its claim: its code is word for word upstream's.

`hc-check sierra-casm` then checks the untouched statements against the new bytecode, conditional
on the rewritten functions' claimed references, as for any `partial` certificate. `o2-run
artifact` writes the CASM artifact it reads. On the bench (`bench/o2/run.py`, field
`sierra_casm_v1`), hc-check accepts the carried certificate for felt_loop, pedersen_chain and
poseidon_chain. For fib, recurrence, u128_checked and div12289 the route does not apply:
`hc-hs` has no `int_range_try_new` (O1's `for` loops use it), so there is no v1 certificate to
carry. A corrupted word in a certified statement is rejected (`OBL-GLUE-INSTANCE`; run by hand,
README).

What this does not give: anything about the rewritten functions (the hot loops). The checked
part is the code O2 did not touch.

## O2C.4 Protocol

Off-chain only (ADR 0010 path C). O2 output is not a Starknet contract class and must never be
declared as one. Whether stwo-cairo's or the bootloader's CASM expectations admit it is
**NEEDS-VERIFICATION**.

Review reminder: a human reviews this addendum before it is accepted.
