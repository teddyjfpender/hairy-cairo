# 04 Certificates: addendum for the O2 pilot (`hc-cert/casm-o2/v0`)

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
`header_test`, `tail`.

## O2C.2 Obligations (all UNCHECKED)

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

What a checker entry needs (open): replay the witness's location map over the old and new
instruction lists (SIM, DELETE, FLOAT, RELOC are syntactic given the map, so they need no proof
beyond an executable check); prove the frame invariant by induction over header entries (FRAME,
ROTATE, IV, AFFINE need the field identities and the CASM step relation of `spec/`). This is
the per-function shape of ADR 0010's OBL-PC-REFINE, and OBL-PC-MEM for the deleted cells.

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
