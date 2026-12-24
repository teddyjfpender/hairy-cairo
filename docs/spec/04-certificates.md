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

Implemented by `checker/HairyCairoChecker/SierraCasm/` (`Glue.lean` holds the checks) (refined at M1 from the earlier
draft: the checker re-derives the implementation, the input references and the code, so the
certificate carries only what it cannot recompute).

Interface: `hc-check sierra-casm <program.sierra.json> <program.casm.json> <cert.json>`, or
`hc-check <cert.json>` when the certificate's `inputs` names the two programs (paths relative
to the certificate; the programs are still separate inputs, never embedded or hashed).

```json
{
  "format": "hc-cert/sierra-casm/v1",
  "upstream": "cairo-lang-2.22.0",
  "scope": "complete" | "partial",
  "code_size": 25,
  "inputs": { "sierra": "program.sierra.json", "casm": "program.casm.json" },
  "functions": [ { "params": [ RefExpr, ... ] } ],
  "statements": [ StatementCert ]
}
```

| Field | Meaning | Checked |
|-------|---------|---------|
| `scope` | `complete`: every statement is claimed; `partial`: only statements whose libfunc is in the registry are claimed. | A complete certificate must claim every statement and account for every word after `code_size` as a declared constant segment. |
| `code_size` | Words of code (constant segments follow). | At most the bytecode length. For a complete certificate the difference must equal the exact size of the derived constant segments. |
| `functions[i].params` | Reference of each parameter of Sierra function `i` at entry. | Cells are exactly `[fp - n - 2] .. [fp - 3]` in order; sizes match the parameter types (OBL-GLUE-ENTRY). |

`StatementCert` (one per Sierra statement, in order):

| Field | Meaning | Checked |
|-------|---------|---------|
| `pc` | First word of the statement. | Statement `i + 1` starts where statement `i`'s code ends (fallthrough adjacency, OBL-GLUE-BRANCH). |
| `impl` | Implementation name from the selected claim table, a call or return, or `uncertified`. | Every claimed implementation must match the checker’s independent derivation. |
| `align` | `branch_align` amount. | Any amount is proved sound; byte equality pins it. |
| `branches[j]` | `ap_change` (number or `"unknown"`) and `refs_out` (one reference per result). | For certified statements, must equal the builder's output. Calls use the derived stack layout and AP checks below. Every return has an empty branch list, including in partial certificates. A partial `uncertified` statement carries no semantic claim. |
| `hints[k]` | `pc` and `constrained_by: {"lemma": "<Lean name>"}` (§4.4). | See OBL-GLUE-HINT below. |

A `RefExpr` is a list of cells: `{"deref": {"reg": "ap"|"fp", "off": n}}`,
`{"double_deref": [cell, k]}`, `{"imm": "<decimal>"}`,
`{"binop": {"op": "add"|"sub"|"mul"|"div", "a": cell, "b": {"deref": cell} | {"imm": "<decimal>"}}}`
(the shape of upstream `CellExpression`, `cairo-lang-sierra-to-casm-2.22.0/src/references.rs`).

What the M1 checker does per program:

0. **Layout (OBL-GLUE-INSTANCE).** Statement 0 starts at pc 0, every statement starts where the
   previous one ends, and the last ends at `code_size`. Every word of the code therefore belongs
   to exactly one statement. A complete certificate must also account for any trailing words.
   The checker reconstructs constant segments in declaration order. It verifies the RET at the
   head of each segment, all constant values and the absence of additional bytes. The kernel
   independently checks each claimed constant against the words at its computed address.
1. **Environment propagation (OBL-GLUE-REFS).** Starting from each function entry, every
   statement's argument references are looked up in the environment (they are never read from
   the certificate). After a branch, consumed variables leave, `ap`-based references are
   shifted by a known `ap` change or dropped by an unknown one, and results enter with the
   branch's output references. At a join point the environments must be identical.
2. **Instance (OBL-GLUE-INSTANCE, -BRANCH).** The checker runs `Impl.build` from
   `checker/HairyCairoChecker/Registry.lean` with the derived parameters and the jump offset
   computed from the layout, and compares the assembled words with the bytecode.
   `Impl.build_sound` proves every result implements the libfunc's Sierra relation for every
   memory (`HairyCairoSpec.Refine.Compiled.Implements`). No branch may exit into the
   statement's own words (the `exitsOutside` hypothesis of `Compiled.Setting`).
3. **Entries, calls and returns (OBL-GLUE-ENTRY, -STACK).** Sizes are upstream's
   (`HairyCairoSpec.Sierra.typeSizes`, a restatement of `get_type_size_map`,
   `cairo-lang-sierra-type-size-2.22.0/src/lib.rs`; `make conform` compares it with upstream on
   every corpus program). A function's parameters are `[fp - n - 2] .. [fp - 3]` split by the
   parameter sizes. `function_call` must be `call rel k` with `k` the callee's entry offset, the
   arguments at `[ap - n] .. [ap - 1]` split by the callee's parameter sizes, and the results at
   `[ap - m] .. [ap - 1]` split by its return sizes. `return` must be `ret` with the values at
   `[ap - n] .. [ap - 1]` and no other live variable (`HairyCairoSpec.Refine.Glue`). A type
   without a size is a rejection, never a skipped check (review findings M1-1, M1-2).
   Registry claims also check `coupon_call` and `dummy_function_call` using the same call
   and return theorem. A coupon call consumes one extra zero-cell argument for its target.
   An estimation call must have exactly the parameter and return type IDs of the target.
   Its flag requires a two-cell AP change (zero) or unknown AP change (nonzero).
   Other estimation signatures remain unclaimed.
4. **ap changes (OBL-GLUE-AP).** A certified statement's ap change is its proof's. Each
   function's ap change is derived from its statements (known, or unknown when paths disagree
   or the function can reach itself through calls), and a call's claimed ap change must be
   `2 +` the callee's, or `"unknown"` (review finding M1-3).
   Dictionary squash has a data-dependent AP effect. Its certificate must say
   `"unknown"`. The dynamic proof derives both steps and AP growth from the
   executed access groups. Only AP-independent references can survive the call.
   The reported `external_squash` scope records the runner conditions for
   the [abstract map result](../adr/0032-dictionary-squash.md).
5. **Hints (OBL-GLUE-HINT).** Inside a certified statement the program's hints must be exactly
   the builder's (`Impl.hints`: position *and* text, upstream's `Debug` rendering); every
   instruction with hints lies in a certified statement and the certificate cites exactly that
   implementation's soundness lemma; a cited hint that does not exist, or lies in glue or
   uncertified code, is rejected. Citations must be unique and local to the statement.
   A hint cannot be substituted for a different hint, even at the same pc
   (review finding M1-4). A Starknet SystemCall hint is admitted only in a
   proved syscall_frame with the exact request and response layout. Interpreting
   a response as an external handler's result requires SystemCall.Contract.
   The report identifies these records as external_system alongside the other
   [proof scopes](../adr/0018-system-records.md). In a `partial` certificate, hints inside uncertified
   statements are outside the claim and need no entry. Exporting four-word
   guarantees to a BLAKE caller requires the whole-program kernel. Partial
   certificates must omit those claims. See [ADR 0034](../adr/0034-returned-word-guarantees.md)
   for the distinction between direct entry and a checked caller.

**What `partial` means.** The checker takes output references and AP changes of
uncertified statements from the certificate. It validates necessary structural
conditions on their words, hints and branches. All later certified statements
are conditional on the unproved operations. Only complete certificates run
the whole-program soundness kernel. Its assumptions are listed in the
[checker guide](../../checker/README.md#soundness).

For gas, the verifier supplies amounts via `--meta`, local costs via `--costs`,
or both. The latter option runs the Lean wallet solver. Both inputs must
match the exact Sierra file. When both are supplied, the amounts must agree
with the solved wallet. The metadata may carry a sparse `token_usages`
array matching the nonzero builtin counts in the cost table. Every row
contains `statement` and `usages`, a seven-element vector in upstream
precost order. Omitted rows mean zero usage. An unclaimed gas action is
reported as unchecked even when its constants pass structural tests.
See [ADR 0012](../adr/0012-partial-checks-and-gas.md) and
[ADR 0021](../adr/0021-priced-gas.md).

Rejections name the obligation (`OBL-…`), the statement and, where relevant, the pc.

### 4.2.1 Which statements a certificate claims

The original `--claims baseline` mode uses the table below. Keeping it
stable allows the historical differential tests and forgery recipes to
continue exercising their original inputs.

| Generic libfunc | `impl` | Condition |
|-----------------|--------|-----------|
| `felt252_add`, `felt252_sub`, `felt252_mul` | `felt252_binop` | |
| `felt252_const` | `const` | first argument is a value |
| `const_as_immediate` | `const` | the `Const` type has exactly a type of size 1 and a value |
| `rename`, `dup`, `drop`, `store_temp`, `jump`, `branch_align`, `felt252_is_zero`, `u128_overflowing_add` | the same name | |
| `u{8,16,32,64}_overflowing_add` | `small_overflowing_add` | |
| `u{8,16,32,64,128}_overflowing_sub` | `overflowing_sub` | |
| `u{8,16,32,64,128}_eq` | `uint_eq` | |
| `enum_init` | `enum_init` | at most two variants, all sized; index in range |
| `enum_match` | `enum_match` | exactly two variants, both sized |
| `function_call` | `function_call` | glue (§4.2 item 3) |
| anything else | `uncertified` | |

Type sizes are upstream's, for every type (§4.2 item 3); the conditions above that mention a
size fail for a type upstream gives no size. (Until the M1 review the checker used a smaller
"claimable size" table and skipped the parameter and result checks outside it; that was finding
M1-1.)

Each hint in a claimed statement cites the lemma of its implementation,
`HairyCairoSpec.Refine.<name>`: `felt252BinOpImpl_sound`, `felt252ConstImpl_sound`,
`renameImpl_sound`, `dupImpl_sound`, `dropImpl_sound`, `storeTempImpl_sound`, `jumpImpl_sound`,
`branchAlignImpl_sound`, `felt252IsZeroImpl_sound`, `u128OverflowingAddImpl_sound`,
`smallOverflowingAddImpl_sound`, `uintOverflowingSubImpl_sound`, `uintEqImpl_sound`,
`enumInitImpl_sound`, `enumMatch2Impl_sound` (in that order of the table above). One entry per
hinted instruction; `align` (for `branch_align`) is the branch's ap change.

### 4.2.2 Registry mode

`--claims registry` uses the additional implementations listed in the
[claim table](../../rs/hc-core/src/claim_table.rs). The [Lean registry](../../checker/HairyCairoChecker/Registry.lean)
defines the semantics and proves that each recognized body implements its
relation. Specializations depend on the concrete types, layout, control
flow and verifier-supplied gas information. For example, `enum_match_single`
requires one sized variant, and `downcast_positive` retains equal positive
lower endpoints. The [deferred multiplication rule](../adr/0036-singleton-matches.md)
also checks the following consumer and any intervening drop.

The oracle (`hc-oracle cert`), Rust compiler (`hc compile --cert-v1`) and
Haskell compiler (`hc-hs compile --cert-v1`) derive their claims from
their respective lowerings. The registry tests compare their canonical
certificate bytes and gas metadata and require complete kernel verification
for the pinned regression floor. The [checker guide](05-lean-spec.md)
describes which additional assumptions are reported on a complete claim.

The v1 reader checks a closed set of keys for each object and a single
constructor per cell expression. Only `branch_align` statements carry
`align`, including a zero alignment. An AP change is a natural number or
the literal `"unknown"`. The optional `inputs` object names nonempty Sierra
and CASM paths. The caller of the three-file command selects the actual
artifacts. Receipts bind their exact bytes. No certificate field selects
gas authority.

Malformed UTF-8 and JSON, including repeated keys after escape decoding,
fail at the input boundary (exit 2). A well-formed JSON document outside
the v1 schema fails with `OBL-CERT-SHAPE` (exit 1). A semantic rejection
must identify its own obligation. Producer byte comparisons still enforce
canonical serialization separately. The reader accepts insignificant
whitespace and key reordering. Immediates and CASM bytecode use signed
decimal strings as upstream prints them.

## 4.3 Obligations the checker discharges (Sierra→CASM)

Status at M1: OBL-LF-REFINE, OBL-LF-HINT and OBL-LF-AP are proved for the registry
implementations (`Impl.build_sound`, `hintsConstrained`; the `ap` change is part of
`Compiled.Outcome`). OBL-GLUE-INSTANCE, -REFS, -BRANCH, -HINT, -ENTRY (parameters, call
arguments and results), -AP (statements and calls) and the stack part of -STACK are checked as
described in §4.2, by executable code that is not yet proved (REQ-SND-1). Not yet checked:
OBL-LF-COST and OBL-GLUE-GAS (no gas accounting), OBL-GLUE-RELOC beyond relative jumps and
calls, `FrameState`, the sizes of values a `return` hands back (only their contiguity), the
binding of function entries to an emitted entry table (the CASM artifact has none; the layout
puts statement 0 at pc 0), and the composition theorem of the last paragraph below.

Per-libfunc obligations are proved **once** in Lean, in the module named by
`libfuncs/<id>/libfunc.toml` (`lean_module`). The checker only needs to confirm the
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

The graph, ranks and call structure shared by witnesses of all stages are specified in
[chapter 22, section 22.7](22-simulation.md#227-witness-format). No producer emits that form yet.

## 4.6 Front end (M5 onward)

Not certified until a Cairo semantics exists. The front end emits a **Core lint report**
(INV-CORE-*) and its outputs are differential-tested against the oracle by executing
both Sierra programs on generated inputs. See [13-roadmap](13-roadmap.md).

## 4.7 M0 precursor: the `casm-encoding` envelope (format version 0)

What `hc-check` reads today, before the v1 format of §4.2 exists. It is a scaffold for
the parser, the producers and the forgery harness, not a soundness claim: it certifies
only that each listed word is a canonical encoding of a well-formed instruction of the
stated size.

```json
{
  "format_version": 0,
  "stage": "sierra-to-casm",
  "input_sha256": "<64 lowercase hex>",
  "output_sha256": "<64 lowercase hex>",
  "body": { "kind": "casm-encoding", "instructions": [ { "word": "<decimal>", "size": 1 } ] }
}
```

| Part | Checked by `hc-check` (`checker/HairyCairoChecker/`) |
|------|------------------------------------------------------|
| `format_version` | Equals 0. |
| `stage` | One of `core-to-lowered`, `lowered-to-sierra`, `sierra-to-casm`; only `sierra-to-casm` has a body checker. |
| `input_sha256`, `output_sha256` | Shape only (64 lowercase hex digits). The digests are **not** compared with any artifact. |
| `body.kind = "casm-encoding"` | Non-empty; every `word` decodes under `HairyCairoSpec.Casm.Encoding.decode`, re-encodes to itself, and has the stated `size`. |

Producers: `hc-hs cert-casm` (Haskell, `hs/hc-cert`) and the envelope type in
`rs/hc-core`. Interface: `hc-check <certificate.json>...`, exit 0 all accepted, 1 any
rejected, 2 usage or I/O error.

Known departures from §4.1 (the v1 format of §4.2 removes them; the envelope is kept for the
M0 producers):

- Principle 2: the envelope names its artifacts by digest instead of taking them as
  inputs, and the checker does not read them, so F-BIND is not caught.
- Principle 3: the parser does not yet reject non-canonical JSON.
- Principle 4: the version is a bare `format_version` number, not `"format":
  "hc-cert/<stage>/v<N>"`; stage names are `core-to-lowered`, `lowered-to-sierra`,
  `sierra-to-casm` rather than the v1 `lir-sierra`, `sierra-casm`.
- Principle 5: rejections carry a message, not yet an `OBL-…` id.
