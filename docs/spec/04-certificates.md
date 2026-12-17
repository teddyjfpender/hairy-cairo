# 04 Certificates

## 4.1 Principles

1. **The checker re-derives; the certificate only guides.** Anything the checker can
   compute cheaply (instruction decoding, relocation targets, type sizes) it computes.
   The certificate supplies what is expensive or ambiguous to infer: inductive
   invariants (annotations at join points and loop heads), the choice of libfunc
   implementation, and which proved lemma discharges each obligation.
2. **Inputs are the programs themselves.** `hc-check` reads the Sierra program, the CASM
   program and the certificate as three files. The certificate never embeds or hashes
   the programs, so the checker needs no hash function in its trusted path.
3. **Canonical encoding.** Certificates are canonical JSON: UTF-8, object keys sorted,
   no insignificant whitespace, integers only (felt252 values as `"0x…"` lowercase hex
   strings, no leading zeros), no floats, no nulls, no optional fields with defaults.
   Two producers that agree on content produce identical bytes; this is how `hs/` and
   `rs/` are compared.
4. **Versioned.** Every certificate starts with `"format": "hc-cert/<stage>/v<N>"`. The
   checker accepts exactly the versions it knows.
5. **Rejections are explained.** The checker reports the first failed obligation with
   its id (`OBL-…` below), statement index and pc.

## 4.2 Sierra→CASM certificate (`hc-cert/sierra-casm/v1`, M1)

Top-level shape:

```json
{
  "format": "hc-cert/sierra-casm/v1",
  "upstream": "cairo-lang-2.19.6",
  "libfunc_registry": "<registry version id, see libfuncs/>",
  "functions": [ FunctionCert ],
  "statements": [ StatementCert ],
  "consts": [ ConstSegmentCert ]
}
```

`FunctionCert` (one per Sierra function, in program order):

| Field | Meaning |
|-------|---------|
| `id` | Sierra function id. |
| `entry_statement`, `entry_pc` | Where the function starts in Sierra and CASM. |
| `params` | For each parameter: type id and the `[fp - k]` cells it occupies on entry. |
| `returns` | For each return value: type id and the `[ap - k]` cells it occupies at `ret`. |
| `ap_change` | `known n` or `unknown`; must agree with the ap-change metadata. |
| `gas` | Per cost token, the function's declared cost (from gas metadata). |

`StatementCert` (one per Sierra statement):

| Field | Meaning |
|-------|---------|
| `idx` | Sierra statement index. |
| `pc_range` | `[start, end)` in the CASM program. |
| `pre` | The annotation before the statement: `refs` (Sierra var ↦ cell expressions, type, stack index), `ap_tracking` (`disabled` or `enabled {base, ap_change}`), `stack_size`, `frame_state`, `gas_wallet`. This mirrors upstream `StatementAnnotations` and `Environment` (`cairo-lang-sierra-to-casm-2.19.6/src/annotations.rs` line 135, `environment/mod.rs` line 45). |
| `impl` | For invocations: `{ "libfunc": "<generic id>", "variant": "<impl name>", "args": … }` naming the implementation in `libfuncs/<id>/` and the specialisation. For returns: `"return"`. |
| `branches` | Per branch: `target_pc`, `ap_change`, `gas_cost` (per token), `refs_out`. |
| `hints` | Per hint in the range: `pc`, `kind`, `outputs` (cells), `constrained_by` (§4.4). |
| `relocs` | Per relocation: instruction index and upstream kind (`RelativeStatementId`, `SegmentStart`, `ConstStart`, `CircuitStart`, `EndOfProgram`; `relocations.rs` line 15). |

## 4.3 Obligations the checker discharges (Sierra→CASM)

Per-libfunc obligations are proved **once** in Lean, in the module named by
`libfuncs/<id>/libfunc.toml` (`proof_module`). The checker only needs to confirm the
emitted code is an instance of the proved implementation. Per-program glue obligations
are checked for every program.

### Per-libfunc (proved once, referenced by name)

| Id | Obligation |
|----|------------|
| OBL-LF-REFINE | For every operand assignment satisfying the libfunc's input layout, every CASM execution of the body (any hint values) that exits through branch `i` leaves outputs that the Sierra relation of the libfunc relates to the inputs on branch `i`. |
| OBL-LF-HINT | Every cell written by a hint in the body is constrained: fixed by the body's assertions given inputs and outputs (up to declared nondeterminism, for example a `Felt252Dict` squash witness, which must still satisfy the dictionary relation). |
| OBL-LF-AP | The body's ap change on each branch equals the declared `ap_change`. |
| OBL-LF-COST | Steps, holes and range-check uses on each branch are at most the upstream gas table entry for the libfunc (`cairo-lang-sierra-gas` cost tables). |
| OBL-LF-COMPLETE | (Not soundness.) Honest hints exist that make the body succeed on every input in the Sierra relation's domain. Proved where cheap, otherwise tested. |

### Per-program glue (checked every time)

| Id | Obligation |
|----|------------|
| OBL-GLUE-INSTANCE | The CASM in `pc_range` equals `instantiate(impl, args, pre.refs)`, computed by the checker from the Lean definition of the implementation. Byte equality. |
| OBL-GLUE-REFS | `pre` of each statement equals the merge of all incoming `refs_out` (identical expressions at join points, as upstream's `convergence_allowed` rules require), and every Sierra variable the statement consumes is present with the right type and size. |
| OBL-GLUE-AP | ap tracking is consistent: at enabled points, `ap_change` along every path from `base` agrees; at join points with `backwards_jump_indices` the tracking is disabled or equal. Function-level `ap_change` matches the sum along every path to `ret` where known. |
| OBL-GLUE-STACK | `stack_size` and `frame_state` evolve per upstream rules (`FrameState`: `BeforeAllocation → Allocating → Finalized`; locals allocated before finalize). Call and return arguments are contiguous ending at `ap - 1` (upstream `check_references_on_stack`). |
| OBL-GLUE-GAS | The gas wallet never goes negative on any token; withdrawals and refunds match `gas_cost` per branch; per-function totals match `FunctionCert.gas`. |
| OBL-GLUE-BRANCH | Every `target_pc` is the start of the target statement's `pc_range`; fallthrough branches are physically adjacent. |
| OBL-GLUE-RELOC | Every relocation, recomputed from the layout, yields the immediate actually encoded. |
| OBL-GLUE-HINT | Every hint in the program appears in exactly one statement's `hints`, with a `constrained_by` that the checker accepts (§4.4). No hint exists outside a libfunc body unless it is a listed glue hint with its own proved lemma. |
| OBL-GLUE-DECODE | `encode(decode(bytes)) = bytes` and the decoded instructions equal the CASM-IR (INV-BYTES-1). |
| OBL-GLUE-ENTRY | Function entry layouts (`params`) and return layouts (`returns`) match the Sierra signatures and type sizes. |

The checker's soundness proof composes OBL-LF-* (assumed via the named lemmas) with the
glue checks into the theorem of [02-trust-base §2.2](02-trust-base.md), by induction
over execution steps with the statement annotations as the simulation relation.

## 4.4 The `constrained_by` field

Each hint output cell carries one of:

| Form | Meaning | Checker action |
|------|---------|----------------|
| `{"lemma": "<Lean name>"}` | Discharged by a per-libfunc lemma (OBL-LF-HINT). | Confirm the hint lies inside a body matched by OBL-GLUE-INSTANCE for a libfunc whose proof module exports this lemma. |
| `{"glue": "<rule id>"}` | A glue-level hint (for example `AllocSegment` in a prologue) with a rule proved in `HairyCairoSpec.Refine.Glue`. | Confirm the rule's syntactic precondition. |

There is deliberately **no** form that says "trusted" or "unchecked". A hint that cannot
name its constraint is rejected; that is forgery class F-HINT in
[09](09-conformance-and-forgeries.md).

## 4.5 LIR→Sierra certificate (`hc-cert/lir-sierra/v1`, M4)

| Part | Content | Checker obligation |
|------|---------|--------------------|
| Block map | LIR block ↦ Sierra statement range | Every LIR block covered; ranges disjoint. |
| Variable map | LIR var ↦ Sierra var at each statement | A functional simulation relation; respects types and `Repr` (a `Bounded lo hi` LIR var maps to a Sierra var of a type whose values are within `[lo, hi]`). |
| Store decisions | Where `store_temp`, `store_local`, `alloc_local`, `finalize_locals`, `rename` were inserted | Each is semantics-preserving by lemma; placement satisfies Sierra's stack rules. |
| Linearity | Where `dup` and `drop` were inserted | Consumes match INV-SIERRA-4; dropped types are `Drop`, duplicated are `Copy`. |
| ap-tracking | Where `revoke_ap_tracking` / `disable_ap_tracking` / `enable_ap_tracking` were inserted | Required by the Sierra→CASM stage; checked against INV-SIERRA-6. |

Soundness for this stage: every Sierra execution of the generated function corresponds
to an LIR execution with related values (backward simulation), using
`HairyCairoSpec.Core.Lir` semantics.

## 4.6 Front end (M5 onward)

Not certified until a Cairo semantics exists. The front end emits a **Core lint report**
(INV-CORE-*) and its outputs are differential-tested against the oracle by executing
both Sierra programs on generated inputs. See [13-roadmap](13-roadmap.md).
