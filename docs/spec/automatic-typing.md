# Automatic semantic typing and execution

> **Supported target.** Cairo 2.22.0 is the only supported target and the only profile in the
> release gate (`make check`, `make production-preflight`). Cairo 2.19.6 is legacy: it is no longer
> part of the release gate and is pending removal. Its 2.19.6-only checks run only under the opt-in
> `make legacy-2.19.6`. 2.19.6 rows below are legacy measurements.

[Generated proofs](automatic-proofs.md) build on the checks here to construct executions for whole input domains.

Four checks address different parts of the [source assurance contract](17-source-assurance.md).
Each operates on the parsed Sierra program, CASM and certificate. The CLI labels
each receipt `production: false`.

| CLI check | What acceptance establishes | Boundary |
| --- | --- | --- |
| `sierra-casm-typed` | Every declared function has an inhabited input domain. Every admissible input has a unique, well-typed Sierra result in every run context. All matching returning CASM executions produce those cells. | CASM execution still requires the premises in `Automatic.Run`. |
| `sierra-casm-outcomes` | Every declared function has an inhabited domain. Every admissible input has exactly the allowed Sierra returns in every context, including all allocation pointer choices in the supported panic helper. Ill-typed paths are excluded. | A matching CASM run selects one allowed return. The pointer and length do not establish the message in memory. |
| `sierra-casm-byte-bitwise` | Three total entries and an exact relation for a fourth that reads the bitwise segment. | On success, three exact records suffice for XOR. An arbitrary heap may admit no return. |
| `sierra-casm-run` | The typed check plus a concrete execution at checked inputs in the VM model, including the final RET. Lean checks the machine premises, termination and stack result. | Existence applies to the checked image, entry and initial frame. The universal result for other machine runs retains the `Automatic.Run` premises. |

The ordinary complete backend theorem allows `Returns ∨ IllTyped`. The typed
check eliminates the second disjunct. A program that cannot meet the stricter
obligations receives no typed receipt. This includes programs outside the
supported fragment.

## Proof chain

1. [Semantic domains and continuations](../../spec/HairyCairoSpec/Refine/Automatic.lean)
   define `TypedFlow.Good` on each flattened value and `Typed` on ordered lists
   of values. Both the number of values and the number and range of their
   cells matter. For instance, two one-cell values cannot be submitted as one
   two-cell value. `Typed.inhabited` constructs an inhabitant for every domain.
2. [Executable rules](../../spec/HairyCairoSpec/Refine/AutomaticRules.lean)
   produce a branch and values. A rule's proof establishes the real
   `LibfuncSem.pre`, determinism, the selected `rel` and the successor domains
   for **all** admissible inputs. The unsigned rules use the
   [mathematical bridge](../../spec/HairyCairoSpec/Refine/MathUnsigned.lean)
   for arithmetic, including carry, borrow, division and the resource advance.
3. [Declaration resolution](../../checker/HairyCairoChecker/SierraCasm/AutomaticRegistry.lean)
   indexes every rule by the actual registry implementation's `sem`. It checks
   layouts against the parsed Sierra type sizes. `Automatic.declared_properties`
   proves that each accepted type has inferred properties and that its
   explicit claims, if present, agree with them. The implementation cannot
   provide a replacement relation through a certificate. Each
   [registry entry](../../checker/HairyCairoChecker/Registry.lean) stores
   the builder, its certificate label, the name of its proof and the proof
   of `Compiled.Certified` for the selected semantics, helper and accounting mode. The shared
   declaration forms apply the same theorem they quote in the receipt.
4. [Traversal](../../checker/HairyCairoChecker/SierraCasm/Automatic.lean)
   builds a `Runner` for every function, traversing all branches, the callee
   and the caller's continuation. Every branch must have a legal target,
   the right result arity and a continuation accepting the new environment.
   Repeated arguments, overlapping live result bindings and return paths
   leaving live bindings are refused. The proof uses the same `strictMeaning`
   as the backend, including the checks that prevent silently replacing
   special arithmetic semantics by ordinary local semantics.
5. `TypedFlow.Total` records a finite computation in which the actual
   relations force each choice. The invariant `TypedFlow.typing` holds where
   such a computation exists. Determinism and `Total.unique` establish
   preservation for **every** allowed branch or callee return.
   `Typing.safe` excludes `IllTyped`. `Automatic.check_sound` supplies the
   invariant, its initial proof and the parameter-size proof directly to
   [`check_sound_typed`](../../checker/HairyCairoChecker/SierraCasm/Closed.lean).
   There is no type-safety flag or user-supplied invariant.
6. [Machine replay](../../checker/HairyCairoChecker/SierraCasm/AutomaticRun.lean)
   reconstructs every register transition from memory. Each step has a
   `Casm.Step` proof covering decode, operands, assertions, extension and
   updates. Step uniqueness extends the AP bound and checked range cells to
   every run prefix. All annotations at the current PC are checked, even
   when several statements share a PC or the final step lands on a RET.
   `Execution.progress` shows that each prefix on this image either reaches
   the final RET with its exit step enabled or admits a further step and
   is shorter than the verified path. `checkRun_total` exhibits both a
   `Casm.Run` of the stated length including RET and the unique Sierra
   return, with the exact cells on the stack before RET.

The public Lean entry points live under `HairyCairoChecker.V1.Automatic`.
`nonvacuous` proves that the program has functions and that each has
admissible inputs. `progress` proves existence and uniqueness independently
of any CASM run. `evaluate` checks concrete inputs and computes the unique
return. `evaluate_total` proves that evaluation succeeds for every
admissible input to a function of an accepted program. The checker
retains evidence that the very same analysis used by the evaluator
succeeded. `evaluateClosed` also checks that the function has no parameters.
Their soundness theorems concern the specified function descriptor. The
backend link additionally requires membership in the program's certified
entry table. `check_evaluated_sound` and `check_closed_sound` give exact stack
equalities. Given a valid run and admissible inputs, `evaluate_iff_stack`
also proves the converse. A proposed Sierra result must group the cells
according to the declared return sizes. With this premise the stack fixes
the exact list of values, even when a return includes empty values.
`checkRun_sound` provides the verified `Execution`, including the full
`Automatic.Run` evidence.

For a conditional machine claim, [`Automatic.Run`](../../checker/HairyCairoChecker/SierraCasm/Automatic.lean)
requires a certified entry at the actual PC, the code loaded below `2^64`
and total memory. At entry AP equals FP and the parameter cells contain the
admissible inputs. A live `RunS` trace must reach an annotated return in
the same frame. Every live prefix must have AP below `2^64` and satisfy
`RcHyp` at the corresponding compiled site. The typed command does not
supply that trace. Replay supplies the premises for one checked image.

## Supported fragment and refusals

The typed checker infers Sierra's `storable`, `droppable`, `duplicatable`
and `zero_sized` properties for every declared type, including unused types.
It looks up the original numeric ID. Ordinary value types are storable.
They are zero-sized exactly when they have no cells. A range-check pointer
or gas token anywhere in a value prevents both dropping and copying it.
The type-level `Const` has all four flags clear. Each such declaration must
resolve to a supported value with the correct nested types, number of cells
and raw literal bounds. An immediate must equal those raw cells in order.
A `null` vector requests
inference. The typed wire format requires the key itself. Any inconsistency
or unsupported layout blocks a typed receipt, including during execution
replay and source validation. The complete backend alone gives no such
guarantee.

- Field addition, subtraction, multiplication, constants, zero tests and
  division by a checked nonzero value. The nonzero arm refines the returned
  value. An integer divisible by the field modulus cannot be a divisor,
  even when its unreduced literal is nonzero. Addition, subtraction and
  multiplication compute [canonical residues](mathematical-operations.md#field-arithmetic).
  For division the mathematical rule checks the unique canonical quotient
  by multiplication. It allows a zero numerator and excludes every zero
  denominator, including the case where both operands are zero.
  Each declaration must match the selected operator and any immediate operand.
- Unsigned 8, 16, 32, 64 and 128-bit words, equality, zero tests, conversion
  to the field, overflowing addition and subtraction, division with remainder
  by a bounded nonzero divisor, and widening multiplication through 64-bit
  operands. Square roots return a word of half the input width, with a
  minimum of eight bits. Field narrowing at 8 through 64 bits checks both
  branches. The 128-bit split returns one limb or a nonzero high limb
  followed by the low limb. The rules use all 44 operations from the
  [unsigned specification](mathematical-operations.md). Unsigned
  immediates are checked before field reduction. A raw
  `u8` constant equal to `PRIME + 42` is refused even though its field
  representative equals 42.
- [Wide arithmetic](../../spec/HairyCairoSpec/Refine/AutomaticWide.lean)
  checks the nominal core `u256` and `u512` layouts. A divisor has two
  128-bit limbs and must satisfy `0 < low + high * 2^128`. A zero low
  limb alone is legal. Both division rules compute the Euclidean quotient
  and remainder. A four-limb dividend produces five ordered multiplication
  guarantees. A two-limb dividend advances the range pointer by six and
  requires one guarantee for the low quotient limb times the low divisor
  limb. The paired verifier must consume that exact product.
  Each `U128MulGuarantee` carries four bounded cells `[a, b, hi, lo]`
  satisfying `a * b = hi * 2^128 + lo`. The checker prevents duplication,
  dropping, storage, flattening or escape through the function signature.
  It admits carry intervals `BoundedInt<0, hi>` with `0 < hi < 2^128`,
  checks the sum interval before addition and preserves the value when
  widening a carry to `u128`.
  Trimming the maximum `u128` checks both the exact maximum and the
  remaining interval `[0, 2^128−2]`. The high limb of a verified product
  always falls in that second interval. Adding a singleton `[1,1]`
  shifts both endpoints and cannot wrap. The checker still verifies both
  branches in the actual program.
  Unsigned upcasts must strictly increase the declared width. For
  `u256_sqrt`, the two limbs encode a natural number `n`. The result
  is the unique `u128` word `r` with `r² ≤ n < (r+1)²`, and the
  range pointer advances by seven.
- Signed 8, 16, 32, 64 and 128-bit domains, constants, field conversions,
  equality, signed-order difference, three-way overflowing addition and
  subtraction, and widening multiplication through 64-bit inputs.
  The [signed rules](../../spec/HairyCairoSpec/Refine/AutomaticSigned.lean)
  use a [mathematical integer model](mathematical-operations.md#signed-integers).
  Differences return unsigned words of the same width. Wrapped arithmetic
  returns a signed word. `signed_roundtrip` and `signed_iff` relate the signed interval
  to the field representation. A signed literal must be in range before
  field encoding. This also applies to nested `Const` values.
- Positive `BoundedInt<lo, hi>` intervals satisfy `0 < lo ≤ hi < PRIME`.
  The two endpoints are inclusive. Each type has an explicit inhabitant.
  The nonzero wrapper is distinct from its payload, including at matching
  cell sizes. Wrapping, unwrapping and widening the payload to `felt252`
  preserve its value. Matching declarations must be unique.
- Literals and value movement also support intervals with
  `−PRIME < lo ≤ hi ≤ 0`. Zero stays zero. Other residues decode by
  subtracting the prime. A nonzero wrapper requires `lo < 0` and rejects
  zero at use. A wrapped carry `NonZero<BoundedInt<0,hi>>` has
  `0 < hi < 2^128` and remains distinct from `BoundedInt<1,hi>`.
  [The domain proof](../../spec/HairyCairoSpec/Refine/Automatic.lean)
  supplies inhabitants and recovers the raw signed integer.
  [The selector](../../checker/HairyCairoChecker/SierraCasm/AutomaticRegistry.lean)
  proves that this addition leaves arithmetic dispatch unchanged.
- [Endpoint trims](../../spec/HairyCairoSpec/Refine/AutomaticTrim.lean)
  distinguish zero and 65,535 from the respective complements in `u16`.
  Subtracting the singleton one from `[1, 65535]` yields `[0, 65534]`.
  The checker requires those exact operand and result declarations.
  Both interval embeddings into `u16` preserve the original cell.
- A signed `BoundedInt` may cross zero when `−2^127 ≤ lo < 0 < hi < 2^127`.
  The mathematical integer behind the field cell must lie in this closed
  interval. On the nonzero branch of `bounded_int_is_zero` it must also
  differ from zero. An unconditional wrap cannot introduce a nonzero
  guarantee in this domain. Unwrapping and widening preserve the field
  representation. A literal such as `PRIME − 3` cannot replace `−3` in
  `BoundedInt<-5, 5>`.
- `u128_to_u32_guarantees` produces four distinct linear values. The
  checker uses [the strong four-limb relation](../../spec/HairyCairoSpec/Sierra/Libfuncs/Words.lean)
  only when the verified statement is paired with four consecutive
  `bounded_int_guarantee_verify<0, 2^32 − 1>` operations on those values
  in order. Each consumes its token and advances the range pointer by two.
  A guarantee can be stored. It cannot be created by a constant or offered
  as an ordinary input, return, copy, snapshot or drop. Skipping a verifier
  or overwriting a token loses the proof. The weak field equation alone
  cannot justify the decomposition.
- `ContractAddress` and `ClassHash` remain distinct, even though both use
  `[0, 2^251)`. Checked conversions from the field select the success or
  failure branch and advance the range-check pointer by three in both
  cases. Literal construction, declared nominal types and conversion back
  to the field are checked too. `StorageAddress` has its own nominal type
  and the same interval. `storage_roundtrip` checks the conversion and
  inverse with both endpoints, the first out-of-range value and the largest
  field element. It performs no storage read or write. The storage address
  type does not authorize base-address arithmetic or literal construction.
- `GasBuiltin` uses a distinct linear cell. This profile admits counters
  `0 ≤ g < 2^64`, including inside aggregates, following the 64-bit runner's
  `available_gas` interface. The caller must establish this bound at entry.
  `get_available_gas` returns the original token and a `u128` observation of
  `g`. The constant-refund form of `get_unspent_gas` returns that same token
  and the `u128` observation `g + k`. The checker requires
  `k ≤ 2^128 − 2^64` before evaluating any arguments. `gas_read` proves
  agreement with ordinary addition and `gas_limit` proves the bound is exact
  over this input domain. Metered receipts still require independently
  checked costs and metadata. Explicit unmetered mode sets `k = 0`.
  Token duplication, dropping, snapshotting and immediate construction
  are refused even through nested structs. A fixed zero redeposit also
  preserves this domain. The separate [positive refund proof](mathematical-operations.md#fixed-gas-refunds)
  requires headroom. Withdrawals, runtime-priced refunds and budget
  sufficiency remain open here.
- Unsigned `downcast` between supported word types checks the source width
  and target bound. Either outcome advances the range-check pointer by one.
  A `bytes31` occupies a 248-bit word. Its literals are checked before field
  reduction. Conversion from the field uses three range checks on either arm.
- Structs including empty members, layout-checked constants, and unboxed
  [two-variant enums](../../spec/HairyCairoSpec/Refine/AutomaticOption.lean)
  with an empty struct as the second payload. This covers both unit/unit
  and `Option<T>` with a nonempty data payload. The checker retains nominal
  identities, verifies the width of each variant and requires a zero or one
  selector. The empty constructor writes zero padding. The empty match arm
  ignores any in-domain filler. All cells must admit zero and be ordinary
  data, excluding linear resources and nonzero domains even inside structs.
- The [three-arm domain](../../spec/HairyCairoSpec/Refine/AutomaticVariant.lean)
  validates the exact nominal `Shape` and its tuple and unit declarations.
  In order, the only admissible values are `[5,0,side]`, `[3,width,height]`
  and `[1,0,0]`, with each dimension below `2^32`. The checker rejects
  invalid selectors and nonzero padding. Legacy dispatch and
  `enum_match_v2` share the Sierra elimination law.
- A function may also return an enum proved to take its first, data arm.
  The payload must be a supported struct without linear resources. The
  other arm must be the pinned tuple of the zero-sized panic marker and
  `Array<felt252>`. The enum, tuple and array are storable and droppable,
  non-copyable and nonempty. The [success rule](../../spec/HairyCairoSpec/Refine/AutomaticOption.lean)
  checks a zero selector followed by enough zero cells to right-align
  the data in a slot of at least two cells. Only a checked constructor,
  temporary store or proved callee return can supply this result. No
  panic constructor, array value or direct or nested parameter of this
  result type is admitted. The guarantee here concerns the structural ABI.
- Boolean negation, conjunction, disjunction, exclusive OR and conversion to
  the field. These use the pinned nominal `core::bool` user type id and the
  checked zero or one tag. Debug strings never establish that identity.
- Rename, temporary storage, duplication, snapshot operations represented
  by the supported registry rules, dropping, branch alignment, jumps, the
  supported AP-tracking operations, and resolved direct calls. No duplication,
  dropping or immediate creation of a tracked range-check pointer is allowed.
  Ordinary deconstruction may move a nested token. Snapshot deconstruction
  requires every member to be copyable. The shared drop and struct builders
  do not authorize `coupon_refund` on a word or `ec_point_unwrap` on a pair.
- The range-check pointer domain is a single felt. The physical range-check
  segment and builtin constraints remain separate obligations of the
  machine model. Replay now establishes `RcHyp` at every reached site.
  It checks the entire prefix through the maximum declared consumption
  over the branches, including the offset from the base. Thus even a
  success arm using one cell may require three explicit cells in the
  witness. This is conservative and can refuse a shorter concrete trace.
- Opaque pointers share one parameterized cell domain,
  `Cell.handle k` ([domain file](../../spec/HairyCairoSpec/Refine/AutomaticDomain.lean)).
  The kinds are the Bitwise, Pedersen, Poseidon, EcOp, AddMod, MulMod and
  RangeCheck96 builtin pointers, the system pointer, the segment arena,
  the builtin cost table, and `Box<T>` and `Nullable<T>` by address only.
  Every cell inhabits a handle domain, so no bound is claimed for one. A
  handle has no literal encoding. Builtin and system pointers are linear.
  The cost table pointer may be copied and dropped. A box inherits the
  drop and copy flags of its payload, so the payload must itself decode.
  The generic copy and drop rules read these flags, and declared type
  properties must agree with them. Otherwise only movement accepts a
  handle: rename, temporary storage, struct packing and calls. Any
  operation that reads through the pointer still needs its own proved
  rule. The Bitwise pointer of the byte proof must have exactly the
  opaque Bitwise domain.
- `Snapshot<T>` has the cells and domain of `T`, and the declared
  properties of a snapshot are always copyable and droppable. A snapshot
  of an undecoded type, such as an array, remains refused.
- Traversal allows at most 1,024 levels of nesting and 4,096 return leaves
  per function analysis. Each arm, callee and continuation spends from the
  same allowance. Only the unused portion reaches the next subtree.
  Type expansion bounds nesting by 64 and divides a budget
  of 4,096 among struct members. Exhaustion is a refusal. A callee is
  always analysed at its declared domains.
- A function may call itself when its gas argument measures the recursion
  ([gas fixpoint](../../spec/HairyCairoSpec/Refine/AutomaticRecursion.lean)).
  The body is checked once, against the hypothesis that the function is
  already correct for every typed input whose gas is strictly below a ghost
  bound `n`. A meter tracks the variable holding the counter and a slack `s`
  with `gas + s ≤ n`. The success branch of `withdraw_gas k` adds `k` to the
  slack. `redeposit_gas k` needs `k ≤ s` and subtracts it, so the refunded
  counter also stays in the 64-bit gas domain. `store_temp` and `rename`
  move the meter. A recursive call needs `s ≥ 1`. Any other consumer of
  the counter, including a call to another function, forgets the meter.
  `Measured.fix` ties the knot by strong induction on the entry gas, so
  each step is only the actual `withdraw_gas` and `redeposit_gas`
  relations and the proved rules. This traversal types `withdraw_gas` on
  every path (both branches return the range pointer and a typed counter).
  The return-family policy handles recursion differently, with a
  [book of all functions](#loops-and-recursive-functions). In this
  traversal any other
  re-entry into a function still being inlined (mutual recursion, a
  recursive call without slack, or a function with no gas parameter) is
  refused at once with `recursive call: needs gas measure` and never
  reaches the depth or leaf limit. A compiled Cairo loop or recursive
  function cannot be `typed` here: its `withdraw_gas` failure branch
  panics, and the panic payload allocates, which no deterministic rule
  admits. Unproved libfuncs, general heap or dictionary operations,
  arbitrary enums and other deferred verification protocols remain outside
  this check.

The claims are semantic for the supported Sierra relations. They do not
establish every static source-language rule, every ownership or allocation
invariant, source legality, gas or resource sufficiency, or agreement between
the VM model and an external prover. A successful check of all declared
function entries does not imply that unreachable declarations are useful or
that the whole upstream language is supported.

### Interval rules

[AutomaticInterval.lean](../../spec/HairyCairoSpec/Refine/AutomaticInterval.lean)
has one theorem per operation for all bounded integers. A one-cell type
denotes a range of integers, `Cell.span`, and possibly excludes zero. A rule
applies when the exact range of its result is inside the declared output type.
That inclusion is decided, so no rule names a program or a constant.

| Rule | Operations |
|---|---|
| `trimSpan` | `bounded_int_trim_min`, `bounded_int_trim_max` |
| `combineSpans` | `bounded_int_add`, `bounded_int_sub`, `bounded_int_mul` |
| `splitSpan` | `bounded_int_constrain` |
| `divideSpans`, `divideWideSpans`, `divideConstantSpan` | `bounded_int_div_rem` |
| `widen` | `upcast` |
| `narrowSpan`, `narrowPositive`, `narrowField` | `downcast` |

The registry looks up the output type by its computed bounds and requires a
unique declaration with matching properties. An `upcast` from a range without a
positive member is still refused.

### Free values that nothing can read

`alloc_local` returns a slot with arbitrary contents, and
`u256_guarantee_inv_mod_n` returns multiplication tokens whose factors its
relation leaves open. Neither relation is deterministic. A slot has the cell
`hole` and a token has the type `product`. Both are *unreadable*: no rule may
take one as an ordinary operand, and none can be a parameter or a return value.
Only `store_local` and `drop` accept a slot, and only
`u128_mul_guarantee_verify` accepts a token.

Every typed continuation carries a proof (`blind`) that its return does not
depend on unreadable values. A `Step` proves that all permitted results take the
same branch and agree on readable data. `Total.choose` combines the two: every
choice reaches the same return. The deterministic label is therefore still
exact, because `Total.unique` holds for every choice.

[The step controls](../../tools/check_step_rules.lean) compare each rule with
integer results at its endpoints and refuse damaged declarations, reads of an
uninitialized slot and forged identities. Source mutations change each range,
branch and width.

## Exact return families for panic paths

The Sierra relation for `array_new` permits any field element as the start
address. Appending a felt advances the end by one. Choosing a fixed address
would omit legal returns and misrepresent determinism. The
[family proof](../../spec/HairyCairoSpec/Refine/AutomaticOutcome.lean)
establishes, for every context and admissible input, both `¬ IllTyped`
and `Returns ys ↔ ∃ p, ys = outcome.render p`. All choices of `p` really
do yield a Sierra return. A successful outcome has just one raw value.
`Family.multiple` proves there are distinct raw returns for a payload
or failure in the same context.

[OutcomeRun](../../checker/HairyCairoChecker/SierraCasm/OutcomeRun.lean)
proves that a declared postcondition and a raw return determine **one**
typed outcome. The proof separates success from failure by its selector
and retains the range pointer and padding. `typedOutcome` applies to
every admissible input in every context. It preserves the freedom to
choose the address of a terminal allocation.

* A successful result retains every cell, including the success selector
  and any range pointer.
* The error tuple is the single value `[p, p+1]`. A wrapped error retains
  the exact range pointer when present and the selector `1`, zero padding,
  and these two endpoints. Pointer arithmetic is in the field.
* [The checker](../../checker/HairyCairoChecker/SierraCasm/AutomaticOutcome.lean)
  restricts allocation to a six-instruction helper that constructs one
  tuple. Callers can forward it or finish by wrapping the error. A pointer
  cannot steer a later branch. The checker verifies the nominal types,
  helper body, declarations, every continuation and every declared entry.
* [Nested result matching](../../spec/HairyCairoSpec/Refine/AutomaticOutcomeMatch.lean)
  checks the successful continuation and the error continuation separately.
  The callee and caller can have different nominal result types. Success
  consumes the selector and its exact padding before validating the payload.
  The caller can still fail later. On a callee error the caller must pass
  through both original pointer cells and the returned range-check pointer,
  with the padding required by the caller's result layout. The proof covers
  both unboxed match encodings and every permitted pointer choice.
  If a second call fails after an earlier success, a saved tuple may be
  discarded only by a checked drop of that exact value with the required
  permissions. It must be distinct from the range pointer and error payload.
  The wide rounding profile checks up to four such drops. Their live
  bindings must have the approved unit, Boolean or two-limb type. Only
  the range pointer can remain when wrapping the error.
* A deterministic multiplication helper returns the range pointer and
  the declared product. The caller must consume both outputs using the
  exact continuation. Its ordinary return cannot introduce a selector or
  a free pointer. The wide cases check the nominal two- and four-limb
  types, the Boolean, the option and the tuple member order.
* **Type-driven layout.** When no named policy describes a program, the
  declarations determine the layout. Every `PanicResult<(T,)>` whose success
  tuple decodes is a result. A function without a panic result is an ordinary
  helper if all its return types decode, in any number and with any implicit
  arguments. Parameters come from `Automatic.inputDomains`. A saved value
  dropped on a failure path takes its type from the drop declaration, which
  `dropAt` still checks. A named policy takes precedence, so its programs keep
  their contract. The theorems are the same as for the named policies, and the
  receipt says `exact-up-to-allocation`. The proofs never read a nominal
  identifier. Nominal integrity is checked instead: every `UserType` id must
  equal the [Starknet Keccak](../../checker/HairyCairoChecker/SierraCasm/Keccak.lean)
  of its declared debug name, no declaration may have an identical alias,
  and a panic result's name must start with `core::panics::PanicResult::<`,
  a path assumed to be closed to user crates
  ([naming assumption](02-trust-base.md#the-exactness-receipt-field)).
  The type argument in that name is not compared with the declared type, which
  alone gives the values their meaning. Sierra without debug names has no such
  layout. The whole-program claims of [chapter 21](21-target-progress.md) accept
  through the same `check` (`Target/Typing`). The
  [layout controls](../../tools/check_outcome_layout.lean) check the hash
  against fixed vectors. On the metered `u256_inv_mod` artifact they check
  acceptance, and that a changed identifier, a changed name or a missing name
  removes it.
* In these layouts a panic result's ABI is `[RangeCheck?, PanicResult]`, and a
  payload must come from one shared helper. A program with a call cycle or with
  several allocation sites uses a
  [book of all functions](#loops-and-recursive-functions) instead, which has
  neither limit. [What each program needs](semantic-needs.md) lists the rest.

```sh
hc-check sierra-casm-outcomes program.sierra.json program.casm.json cert.json \
  --meta meta.json --costs costs.json --json
```

`AutomaticOutcome.check_sound` relates each returning `Automatic.Run` to
one such return. It provides no fresh allocation, no-wrap, array-content,
panic-reason or machine-existence guarantee. The separate
`hc-check/sierra-casm-outcomes/v1` receipt records these limits.

### Loops and recursive functions

A Cairo loop compiles to a recursive function. Its proof must show that the
recursion ends. The [book](../../spec/HairyCairoSpec/Refine/AutomaticBook.lean)
lists every function of the program with its types, its postcondition and a
measure. [The checker](../../checker/HairyCairoChecker/SierraCasm/AutomaticBook.lean)
checks each body once. It may assume that a callee is correct only after it
proves that the call is smaller. `Bodies.correct` then gives, by strong
induction, the outcome of every function on every admissible input, in every
context. There is no unrolling bound and no assumed iteration count.

A call is smaller if the first of these that differs is lower:

1. The level: the position of the callee in the call graph.
2. The size of one argument plus the function's credit.
3. The rank: an order for calls in a cycle that spend nothing.

| Measured argument | What lowers it |
|---|---|
| The gas counter | The success branch of `withdraw_gas k` earns `k`. `redeposit_gas k` and a callee's credit are paid from that amount. |
| An unsigned argument that falls | `uN_overflowing_sub` or `bounded_int_sub` of a known positive constant, on a branch without wrap. |
| An unsigned argument that rises | `uN_overflowing_add` or `bounded_int_add` of a known positive constant, below the top of its type. |

A **credit** is gas that every caller prepays. The compiler charges a function's
own cost at the call site, so a body can refund more than it withdrew. The
checker proves for each call that the caller holds the credit, and for each
refund that it is covered. The levels, credits, ranks and measured arguments are
inferred without proof. A wrong choice can only cause a refusal, because
`Funded.spend` and `Funded.lower` recheck each call.

A panic value stays outside the typed values. `Held` records its type, its
padding and its size in cells, never its address. `Body.blind` proves that the
outcome does not depend on the address, so `Claim` still describes the complete
family of returns. A call that can panic has two separately checked
continuations.

What the result says, and what it does not say:

* The level is `exact-up-to-allocation`, never `deterministic`.
* A returned gas counter has the bound `< 2^128`, not `< 2^64`. Refunds can lift
  a counter that enters near `2^64` over that limit. The 128-bit range is the one
  that `withdraw_gas` requires, and the checker proves that no refund leaves it.
* For the gas measure the withdrawn amounts come from the metadata, as in every
  other semantic claim. If each amount is zero, no loop has a measure.
* A recursion without gas and without a constant step is refused with
  `recursive call: needs gas measure`. So is a program whose `withdraw_gas`
  charges builtins through the cost table on the heap.

The policy applies when the call graph has a cycle or the program has more than
one `array_new`. The terminal layouts accept neither a call cycle nor a second
allocation that a function reaches. Every other program keeps its layout and its
postcondition.

[The recursion controls](../../tools/check_automatic_book.lean) contain:

* `spin_has_no_book`, a proof that a function that only calls itself is in no
  book, for any claimed measure.
* Three programs without gas that are accepted, and four that never decrease
  their argument and are refused.
* The books of five corpus programs with one forged field each: a credit, level,
  rank, measured argument, refund position or result type, a missing callee, and
  withdrawals of zero. Each forgery is refused.

### Universal checks for the terminal payload helper

Every registered case also requires
[`CompiledPayload.verify`](../../checker/HairyCairoChecker/Source/CompiledPayload.lean)
on its actual final function. `family` checks the six Sierra statements.
For every input field element, `execute` constructs a fresh one-cell
allocation in a concrete initial memory, proves the append, and runs
the actual CASM through RET in five steps. `all_returns` proves that every
qualifying returning machine image produces both endpoints and contains
that same input word at the start address.

Freshness is a separate property. `alias_possible` exhibits a legal raw
machine execution whose chosen address is already occupied by the input.
`allocated` requires prior ownership of free capacity outside the reserved
regions and an extension of the prior memory. A correct word and matching
endpoints alone cannot discharge that premise. The metered report records
this limit in `terminal_payload`. It grants no claim about arbitrary caller
heaps, earlier allocations or how the caller chose the panic message.

### Mathematical specifications for open entries

Two first entries have independent statements over the integers. The
[shared proof rules](../../spec/HairyCairoSpec/Refine/OutcomeSteps.lean)
and [readers](../../checker/HairyCairoChecker/SierraCasm/OutcomeSteps.lean)
check actual strict Sierra operations, variables, selectors and destinations.
For each recognized entry, `Source.evaluation_iff` characterizes every
accepted argument and outcome. `Source.family` proves the exact returns
in every context. `Source.machine` applies to any qualifying returning
image, and `Source.realized` to a checked execution witness. Neither
requires an upstream answer to define the expected value. These results
are specific to the recognized Sierra bodies. Source parsing, the rest
of each file and execution existence for every input remain separate.

* For [signed bytes](../../spec/HairyCairoSpec/Math/SignedMix.lean),
  put `d = a - b`. For `-127 ≤ d < 0` the answer is the floor of
  `(-d)/2`. For `0 ≤ d ≤ 63` it is `2*d`. Every other distance panics.
  The law includes the consumed range cells on each path.
* For the [signed point](../../spec/HairyCairoSpec/Math/Manhattan.lean),
  the first coordinate equal to the minimum signed 64-bit value causes
  a panic, after one or three checks. Otherwise five checks give
  `Some (|x| + |y|)` and a sum at most `2^64 - 2`. The empty option
  is unreachable even if its padding can vary.
* For [area](../../spec/HairyCairoSpec/Math/Area.lean), the square and
  rectangle branches multiply natural lengths and consume one range cell.
  A product of `2^32` or more takes the panic arm. The empty branch
  returns zero and consumes no range cells. The [checker](../../checker/HairyCairoChecker/SierraCasm/Area.lean)
  reconstructs the 41 statements in the open function. `Source.installed`
  relates every checked first-entry row to this independent law and the
  stack after RET. Both release images pass fourteen calls. Dispatch uses
  204 steps on 2.19.6 and 226 on 2.22.0 across those calls. This law
  covers the selected Sierra body. The original Cairo file and all-input
  caller execution still need separate proofs.

### Constructed executions for return families

For each of the sixteen reference programs the [witness generator](../../tools/outcome_image.py)
proposes concrete calls and a sparse image. It does not execute hint text.
`Automatic.machineRun` checks entry binding, the program load, all live
prefixes, range checks, the exact return instruction and its successor.
`AutomaticOutcome.realize` then requires the stack to contain the chosen
member of the family. For a payload or failure, it checks that the pointer
is at or above final AP, has a nonwrapping successor and names the expected
word in the supplied finite image. `Realized.total` supplies a complete
VM run and a typed Sierra return with this same assignment.

The reference suite requires 186 executions through RET per profile. These
reach all 89 functions and check 120 allocated results, including direct
calls into the allocation helpers. The suite executes 8,453 CPU steps on
2.19.6 and 8,475 on 2.22.0. It checks
the pinned caller values and specific error strings, and rejects a changed
word, pointer or step count. The individual assignment digests, counts,
release and theorem identity are mandatory in the coverage report.
The ordinary CLI receipt remains conditional. These runs establish
existence on selected inputs only. Address uniqueness, freshness relative
to arbitrary heaps and general panic-message semantics remain open.
`sierra-casm-typed` still requires raw uniqueness, and `sierra-casm-run`
still requires that deterministic proof.

## Relational typing without determinism

`Rule.valid` and `Total` require every step to be forced by its relation.
An allocation or a system call has many outcomes, so a program that can
reach a panic payload or an `array_new` can never get status `typed`.
[AutomaticRelational.lean](../../spec/HairyCairoSpec/Refine/AutomaticRelational.lean)
states the weaker contract that a relational mode must meet:

- `RTyping` is a per-statement invariant with one return predicate for each
  function entry. No field mentions `Deterministic`.
- `RTyping.returns` proves that every return meets its summary, through any
  choice of every relation. It is proved by induction on `Returns`. A call
  is discharged against the callee's summary alone, so recursion needs no
  measure and calls need no inlining.
- `RTyping.typing` turns the invariant into an ordinary `Typing`
  certificate, and `RTyping.sound` gives `SafeTypedReturns`.
- `RRule` is a relational libfunc rule: its precondition holds, and every
  outcome on every branch is typed. `Rule.relational` lifts each
  deterministic rule. `RRule.pre` and `RRule.next` are the step lemmas
  under static environments.
- `SafeTypedReturns.of_total` shows that the deterministic contract
  implies the relational one.

The checker constructs this contract for whole programs, as the next section
describes. It discharges no rows in the release gate. The opt-in gate policies
are listed in [the trust base](02-trust-base.md#opt-in-weaker-typing-contracts).

### Safe typed returns

```sh
hc-check sierra-casm-safe program.sierra.json program.casm.json cert.json \
  [--lir program.lir.json lir-cert.json] --meta meta.json --costs costs.json --json
```

This is the weakest of three semantic levels. Its receipt has format
`hc-check/safe-typing/v1` and `exactness=safe-typed-returns`. For every declared
function, every admissible input and every heap, it proves two facts:

- No reached invocation is ill-typed.
- Every return has the declared shapes.

It does not prove that a return exists, or that it is unique. A program that
never returns has this level. The receipt states `return_exists: false` and
`return_unique: false`.

A *shape* describes one value. A scalar has its range. A struct is a pair of
shapes, and an enum is a choice of variants with padding. An array, box,
nullable, dictionary or circuit record has only a cell count, because its
relation does not say what the memory holds. The receipt states this as
`opaque_types: "cell-count-only"`. A value read back through `unbox` has raw
cells, so it cannot be used where a range is required.

A gas counter has a *slack*: the amount by which it stays below the bound of
its activation. A withdrawal adds slack and a refund uses it. A call must leave
the slack that its callee expects. This bounds every counter below `2^128`
without a termination measure, for initial counters up to `2^127`.

An untrusted search proposes one row of shapes for each statement.
[The checker](../../checker/HairyCairoChecker/SierraCasm/AutomaticSafe.lean)
then checks each row against its successors, and each function against its
signature. [`Consistent.sound`](../../spec/HairyCairoSpec/Refine/AutomaticSafe.lean)
turns a consistent table into `SafeTypedReturns`.
[The rules](../../spec/HairyCairoSpec/Refine/AutomaticSafeRules.lean) cover
arrays, boxes, nullables, snapshots, enums, panics, dictionaries and circuits.
`drop` and `dup` recheck the type's flags only for types that the deterministic
checker also knows. For other types they rely on the backend check.

`tools/safe_coverage.py` checks the receipts on both routes. It keeps them apart
from the two stronger levels, and it fails if a reviewed program is lost.
[What the other programs need](semantic-needs.md#safe-typed-returns) lists the
blockers.

### Programs that read arrays, boxes or dictionaries

**Neither accepted exactness level can hold for a function whose result comes
out of an array or a box, and no premise about memory repairs that.** Their
gate rows stay open. What array contents can give is a weaker statement, which
no receipt or gate uses. The proofs are in
[`HeapChoice.lean`](../../checker/HairyCairoChecker/SierraCasm/HeapChoice.lean).

`deterministic` and `exact-up-to-allocation` both fix one outcome first and then
say, for **every** heap, that the function returns that outcome and nothing
else. In `strictMeaning` the relation of `array_append` relates pointers and
does not mention the stored element, and `unbox` returns what the heap holds.
Two heaps therefore give two results.

| Statement | Theorem |
|---|---|
| Returns of different shapes in two heaps disprove both levels for that function and those arguments | `no_exactness` |
| The executable search for two such runs is sound | `refutes_sound` |
| If the arguments are in the declared domains, the whole program has neither level | `refutes_program` |
| A function that creates a dictionary on every path has neither level, at any arguments | `blocked_sound`, `blocked_program` |

The shape of a return leaves out the address of a final allocation, so results
that differ only in that address are not counted as different (`shape_render`).

The dictionary row uses the heap of zeros. The arena record that a new
dictionary reads holds a count and its successor, so no such heap allows a
return, while both levels promise one in every heap.

[`check_heap_choice.py`](../../tools/check_heap_choice.py) runs both searches on
the reference and the native route of Cairo 2.22.0. The result is the same on
both: 71 functions of 25 programs have neither level.

| Result | Programs |
|---|---|
| The whole program has neither level (20) | `account_multisig`, `array_ops`, `dict_entries`, `dict_entry`, `dict_felt`, `enum_payloads`, `erc20_allowance`, `erc20_event_serde`, `erc20_supply_u256`, `erc20_transfer`, `felt_compare`, `generics_traits`, `insertion_sort`, `multicall_calldata`, `nested_arrays`, `option_result`, `serde_roundtrip`, `snapshots_bytes31`, `span_slice`, `tx_nonce_hash` |
| Some functions have neither level, at arguments that have no declared domain today (5) | `boxes_spans`, `forward_snapshots`, `nullable_box`, `panic_message`, `sn_calls` |

For the first row no new rule or domain can produce an accepted level, unless
the meaning of the level changes. The other programs were not searched, except
two controls that have an accepted level. Finding nothing proves nothing.

**Why premises do not help.** `echo` is a five-statement program that puts its
argument into a new array, takes it out and returns it. Its append can record
the stored element, as in `recordedStrict`.

| Premises | Result | Theorem |
|---|---|---|
| Recorded append, total memory indexed by field elements | Every return is the argument, and nothing is ill-typed | `echo_selects` |
| The same | No outcome is returned in all such heaps: a heap without the argument in it allows no return | `echo_not_exact` |
| Append not recorded | Different heaps return different values | `echo_unrecorded` |
| Memory not indexed by field elements | The argument is stored in one cell and another is read | `echo_needs_field` |

The second row is the gap. The accepted levels also say that a return exists in
every heap. With recorded stores that is false, because most heaps do not hold
what the program stores.

**What can hold.** The planned main standard is
[exact contents](#exact-contents-values-without-addresses). `Selects` is the
earlier form of its soundness half and will be restated over it, not kept beside
it. `Selects` says that in each admitted context nothing is
ill-typed and every return renders one outcome. It does not say that a return
exists. `Selects.of_exact` derives it from an exact claim, and
`Selects.machine` applies it to a qualifying machine run of an accepted
artifact, which does leave a rendering of the outcome on the stack. It is proved
here for `echo` only, not for a corpus program.

A proof of `Selects` for a compiled program from
`ArrayContents.run_sound` needs these premises:

1. The recorded meaning. Backend acceptance gives it (`check_sound_recorded`),
   so it is not an assumption about the runner.
2. Memory indexed by field elements (`FieldMemory`). This is a fact about the
   Cairo memory model and is not checked by the artifact.
3. Fewer than `2^128` cells in the arrays of the run and its caller
   (`World.bound`). No receipt establishes it.
4. For parameters that hold arrays, the lists the caller passed. The outcome is
   then a function of those lists, not of the argument cells.

It does not need the allocator contracts. `run_sound` as stated is not yet
enough: its second alternative is an ill-typed execution of `strictMeaning`,
where a value read from an array is arbitrary. The alternative must be stated for
the recorded meaning, so that the contents can be used to exclude it.

A program that uses arrays may still have an accepted level if no result or
branch depends on a cell it read. `array_len` alone reads no cell, but its result
is the difference of two pointers, which has no `u32` bound without premise 3.

### Exact contents: values without addresses

**Status: definitions only.** Issue 62 makes exact contents the main typing
standard. It will say that every accepted run returns cells which, read at their
declared types, are the one result of the address-free program, and that an
accepted run exists. Neither half is stated or proved yet. No receipt, label or
gate row uses what follows.

[`Contents.lean`](../../spec/HairyCairoSpec/Refine/Contents.lean) defines the
values and the reading. [`Declared.lean`](../../checker/HairyCairoChecker/SierraCasm/Declared.lean)
computes the declared types from the Sierra type declarations, and from nothing
else.

| Declared type | Value |
|---|---|
| `felt252`, integers, `BoundedInt`, `bytes31`, addresses, class hashes, gas | A number in the declared range |
| Struct, tuple, unit | Its members |
| Enum with any number of variants, `bool` | The variant and its payload. Padding must be zero |
| `Box<T>`, `Array<T>` | The contents, never the address |
| `Snapshot<T>` | The same as `T` |
| `NonZero<T>` | The same as `T`, with some cell not zero |
| Builtin and system pointers | How many cells the pointer moved since the call started |

Types may refer to themselves through a box or an array.

| Statement | Theorem |
|---|---|
| Cells have at most one value at a type | `Reads.unique` |
| Two arrays that share cells agree on them, whoever placed them | `Reads.overlap` |
| An append adds one element, with no freshness premise | `Reads.append` |
| A type that is not declared as a number never reads as one | `numeric`, `box_refused`, `array_refused`, `cursor_refused` |
| The executable reader finds exactly these values | `read_sound`, `read_complete` |
| An accepted signature leaves out no type below it | `reader_closed` |

`Reads.unique`, `Reads.overlap` and `read_complete` need `cap`, the most cells of
one array, to be below the prime. An array longer than `cap` has no value.

**Not covered.** Nothing reads at a dictionary, `Nullable`, an elliptic-curve
point or state, a circuit, a hash state, `IntRange`, `qm31`, `BuiltinCosts` or a
guarantee token. Nor at an array of units, because its two pointers do not give
its length. `signature` refuses a function whose arguments or results reach an
uncovered type.

[`check_contents.lean`](../../tools/check_contents.lean) reads small memories,
including overlapping, cyclic and malformed ones, and runs `signature` on the
reference Sierra of the 2.22.0 corpus. It can state 616 of 650 function
signatures. That measures the reader. It proves nothing about those functions.

## Byte arithmetic with a bitwise segment

```sh
hc-check sierra-casm-byte-bitwise program.sierra.json program.casm.json cert.json \
  --meta meta.json --costs costs.json --json
```

The [entry checker](../../checker/HairyCairoChecker/SierraCasm/AutomaticByte.lean)
checks the complete backend and exactly four entries. Three have total
return families for every admitted input. The caller's return relation
depends on the heap. Its child produces either four bytes or a panic.
On error, the caller forwards the original payload descriptor and keeps
the bitwise pointer unchanged. On success, each of three records has two
input cells and three output cells. The next record receives the middle
output of the preceding one. The pointer advances by fifteen.

[The Lean proof](../../spec/HairyCairoSpec/Refine/AutomaticByte.lean)
excludes ill-typed executions and gives both directions of the return
relation over an arbitrary heap. Missing the first record on the success
path precludes any return. A valid VM step alone does not establish a
builtin's arithmetic. The theorem `check_xor` requires the correct
records for the three actual operand pairs, including every permitted
address lift. It then fixes the return value to the XOR of the four bytes.

For a natural start address `p ≥ 2^15` with `p + 15 < PRIME`, no permitted
instruction offset can wrap to a second location for any of the records.
`check_cells` therefore needs just fifteen physical cells with the specified
contents and an admitted machine run. `provision` constructs a total Sierra
memory for a reserved segment there and proves the exact return for every
program limit. Every cell outside the segment is preserved. A caller must
still supply the free region and a compatible full machine execution.

The measurement requires the installed `hc-check/sierra-casm-byte-bitwise/v1`
receipt for `u8_math`, both unconditional refusals and the same five backend
digests as the [control driver](../../tools/check_automatic_outcome.lean).
The driver also binds the observation file. It checks all 65,536 possible
`u16` numerators divided by the singleton 256, 121 child input pairs and
all 33 caller statements. The observed return is 4 with twelve range
cells and three bitwise records. This program stays outside both the
deterministic and unconditional outcome counts.

## CLI and witness format

With a complete stock backend certificate, run

```sh
hc-check sierra-casm-typed program.sierra.json program.casm.json cert.json --no-gas --json
hc-check sierra-casm-run program.sierra.json program.casm.json cert.json execution.json --no-gas --json
```

The typed command also accepts metered verification with both `--meta` and
`--costs`. Its receipt is `hc-check/sierra-casm-typed/v1`.
Replay uses unmetered mode. A closed witness requires one function with
no parameters and produces `hc-check/sierra-casm-run/v1`. An open witness
selects one function by ID and produces `hc-check/sierra-casm-run-open/v1`
with scope `open-backend`. It cannot be used with `source-check`. Invalid
typing and execution evidence are reported under `OBL-AUTO-TYPE` and
`OBL-AUTO-RUN` respectively. Earlier backend and format errors retain their
own diagnostics.

The Rust driver requires `--require-complete --require-typed --receipt FILE
--cert-v1 FILE` together. Use `--no-gas` for unmetered input or supply
`--costs FILE --gas-meta FILE` for metered input. Preserve the exact
Sierra, CASM, certificate, costs and metadata for independent replay.

The JSON witness has four common fields. The open version requires four
additional fields. The verifier rejects unexpected or missing fields.

| Field | Meaning |
| --- | --- |
| `format` | `hc-execution/closed/v1` or `hc-execution/open/v1` |
| `casm_sha256` | SHA-256 digest of the exact CASM file bytes |
| `steps` | Number of steps before the final RET, at most 4,096 |
| `memory` | At most 65,536 canonical decimal field-element strings indexed by address, starting at address zero |
| `sierra_sha256`, open | SHA-256 of the exact Sierra file |
| `certificate_sha256`, open | SHA-256 of the exact backend certificate |
| `function_id`, open | Natural number selecting exactly one certified function |
| `args`, open | Nonempty array of arguments, each an array of canonical decimal field-element strings |

The CASM file contains 1 to 65,533 canonical nonnegative field words,
with the exact partition into decoded instructions, even in skipped code.
Address zero contains zero. Code starts at one. The flattened arguments
follow the code in parameter order. The following two cells hold the saved
frame and return pointers. Both equal the final AP. The initial PC is one
plus the certified entry offset. The initial AP and FP equal the bytecode
length plus the argument cell count plus three.

In a closed image the final AP equals the image length. An open image
can also contain a range-check segment starting at or above the final AP.
AP cannot cross that boundary at any step. For a range-check site the
base pointer cell and the entire required range must be present in the
image. Each checked value must be below `2^128`. A missing cell cannot
pass by reading the zero that extends ordinary memory. Hint choices are
untrusted. The verifier checks the resulting constraints, including all
required range cells. It does not execute a supplied hint implementation.

Lean checks typed arguments against the actual frame, derives every
register transition and verifies the stack and final RET. The receipt
binds the execution witness bytes together with the three backend inputs.
Its values are computed by Lean. Successful replay proves existence for
this input and image. General execution existence for all admissible
inputs remains open.

## Regression checks

After building the native compiler and checker, run

```sh
python3 -I tools/check_automatic.py /path/to/hc-hs checker/.lake/build/bin/hc-check rs/target/release/hc
```

For open arithmetic, run `make test-assurance` or reproduce just this
gate from the repository root after `make hs rs lean`.

```sh
hc_hs="$(cd hs && cabal list-bin --offline hc-hs)"
python3 -I tools/check_open_add.py "$hc_hs" checker/.lake/build/bin/hc-check rs/target/release/hc \
  --oracle rs/target/release/hc-oracle --legacy-oracle rs/oracle-219/target/release/hc-oracle-219
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_range_prefix.lean)
```

[Open addition](../../tools/check_open_add.py) compiles all five unsigned
widths with both producers under both profiles. The [Lean controls](../../tools/check_open_add.lean)
compare independent mathematical answers with typed evaluation and stack
values. Across 20 images, 80 valid runs pass and 60 incomplete or incorrect
witnesses fail. Both wrong branches still execute every CPU step through
RET and change the value and carry. Omitting a zero range cell can even
give the correct answer. All three fail range validation. Another 21
checks exercise file binding, argument layout, entry selection and scope.
[Prefix controls](../../tools/check_range_prefix.lean) check 32 layout
cases and 40 standalone signed narrowing traces. Each of 120 altered
signed witnesses still passes raw steps and fails with the range
obligations restored.

The [exhaustive gate](../../tools/check_u8_exhaustive.lean) runs
`Automatic.checkRun` for every ordered byte pair on each of the four
compiled `u8` artifacts, giving 262,144 replays. It requires one function,
the exact entry operation and semantic domains, and parses the actual Sierra,
CASM and certificate. `exhaustive_sound` lifts the finite check to all
admissible byte operands at the chosen range-check base of 128.
`answer_contract` proves uniqueness by integer reconstruction.
`answer_law` gives the returned pointer 129, sum modulo 256, exact carry
bit and count through RET (8 ordinary steps or 9 with carry).
`Verified.total` gives an execution on the constructed image.
`Verified.all_runs` fixes the result on other returning images satisfying
`Automatic.Run`. The verifier and these theorems are axiom-audited.
Running the executable uses Lean's evaluator and the input parsers.
This exhaustive check covers the backend of these functions. The separate
[symbolic source proof](18-independent-assurance.md#open-overflowing-addition)
validates the original bytes and both directions of execution preservation
for the exact addition templates at all five widths. General termination
for arbitrary code remains open.

The [driver](../../tools/check_automatic.py) compiles native examples, checks
both enum generations and exercises all Boolean truth-table rows, explicit
calls and arithmetic. An additional open Sierra fixture replaces a literal
divisor with a declared nonzero parameter. The
[Lean probes](../../tools/check_automatic.lean) include out-of-range words,
zero divisors, malformed value shapes and both outcomes of branching tests.
Gas probes cover the largest admitted counter and refund and the first
excluded values. They swap token and observation bindings while preserving
the bytecode and exercise nested token transfers, duplication, dropping,
snapshotting and constants. The declaration controls change each property
in turn on products, tokens, constants and divisors. The
[open addition tests](../../tools/check_open_add.py) also check 20 property
changes against both typed and execution receipts after recomputing the
Sierra hash in the execution witness. The Lean probes pair 26 declarations
with all 26 candidate implementations, including different unsigned widths,
Boolean operators, jumps and AP tracking. Three additional controls retain
the original bytecode and backend proof while substituting a coupon refund,
a point unwrap or a snapshot on a product containing range-check pointers.
Both pinned metered cases must refuse omitted
or modified gas evidence and an unmetered replay of the charged code.
The negative controls preserve cell counts while changing the meaning of an
input, a callee result or a store on the second arm. They demonstrate why
layout alone cannot establish safety. A separate two-instruction closed
program exercises final RET. Changes to its bytecode, result, step count and
both saved pointers must fail. The generators and witnesses are outside the trusted base.

The traversal controls accept a call tree of exactly 4,096 leaves and refuse
the next leaf. The [enum controls](../../tools/check_typed_option.lean) check
both match encodings, constructor padding, nested data, selector ranges,
resource exclusion and nominal identity on real program declarations.
They also replay 35 complete Sierra evaluations across both encodings.

## Common semantic contract on both routes

[`Semantic.Accepted.sound`](../../checker/HairyCairoChecker/SierraCasm/Semantic.lean)
requires an inhabited input domain for each declared function and a complete
kernel proof for the same programs and metadata via `Accepted.complete`.
For every admissible input there is a typed outcome. In **every** Sierra
context there is no ill-typed execution and the possible grouped returns
are exactly the renderings of that outcome. Every machine execution
satisfying `Automatic.Run` selects one of these renderings on the stack
and restores the original frame. `Exact.unique` proves that a typed
interpretation of any legal return agrees with the outcome.

The deterministic policy proves a singleton raw return. The family
policy allows the address of an error array to vary. The checker tries
the stronger policy first, then the second one. A successful backend
replay alone is insufficient for either. `Accepted.placed` extends the
same result and safety property to every entry of the checked LIR with
that exact target, in both directions. It starts after placement.

```sh
hc-check sierra-casm-semantic program.sierra.json program.casm.json cert.json \
  --meta meta.json --costs costs.json --json
hc-check sierra-casm-semantic program.sierra.json program.casm.json cert.json \
  --lir lir.json lir-cert.json --meta meta.json --costs costs.json --json
```

The first command requires the matching reference CASM label. The second
requires metered LIR replay, its exact Sierra target and unlabelled native
CASM. Both decode the instruction list up to the certified code size.
The complete kernel separately reconstructs all trailing constants and
circuit tables. An omitted instruction or an unexplained trailing word
fails verification. The `hc-check/semantic/v1` receipt explicitly leaves
machine existence, source preservation and production approval open.
Its `exactness` field is `deterministic` or `exact-up-to-allocation`, and
`exactness_theorem` names the theorem behind that value
([definition](02-trust-base.md#the-exactness-receipt-field)).

The outcome checker shares completed proofs at control-flow joins.
A cached interpreter is indexed by the actual strict semantics. Reuse
requires equality of the statement, every live variable with its type
and the full return postcondition. The interpreter is proved correct on
every compatible environment. A hit still costs one leaf and its original
depth must fit. An unfinished proof can never satisfy a recursive lookup.
This permits all 511 statements of the inlined native `i128_math` to be
checked within the existing limits. Each reference image has a separate
multiplication function and 230 statements.

### Terminal branches and totality

The [terminal interpreter](../../checker/HairyCairoChecker/SierraCasm/Terminal.lean)
is a separate checked analysis for deterministic Sierra with
`unsafe_panic`. Run `make lean` to build both the installed checker and
this module. `Terminal.check` requires the complete backend certificate,
consistent type properties and a plan for every function. Its visitor
uses the same `Automatic.applyRule` proofs for ordinary instructions.
It constructs both sides of a branch and checks the callee and the
suspended caller independently.

| Interpreter result | Proof obtained |
| --- | --- |
| `.ok (some vs)` | All execution contexts return exactly these typed values. An empty return has `vs = []`. |
| `.ok none` | A finite path must reach the zero-branch panic instruction. The input is well typed. No context admits a return. |
| `.error reason` | No proof. Unsupported inputs, unknown rules and exhausted search belong here. |

`Analysis.sound` covers every admissible input. `Analysis.machine`
uses the backend invariant to show any qualifying returning CASM run
has exactly the computed stack contents and a linear Sierra execution.
`evaluate_panic` excludes both a returning machine execution under these
hypotheses and a total semantic certificate for the program. It does
not prove that a particular runtime correctly implements panic effects.

The [paired metered controls](../../tools/check_narrowing.lean) apply
the analysis to [unreachable_branch](../../conformance/corpus/unreachable_branch/program.cairo)
on both releases. The closed caller passes 13 and returns 13. The helper
is also a declared entry. Its input zero forces a panic, which rules out
the current requirement of a returning result at every admissible input.
Tests also exercise malformed arguments, a missing panic and an invented
continuation. This analysis has its own proof type and earns no credit
toward the total-return count or the source proof requirement.

### Ownership at every reachable statement

[Linear.verify](../../checker/HairyCairoChecker/SierraCasm/Linear.lean)
uses the backend’s live environments and the actual strict Sierra meaning.
It compares **multisets** of names. Operands and suspended bindings must
partition the incoming frame. Each successor must carry the same remainder
and its exact branch results. Calls also check the callee entry, the
continuation and the extra consumed coupon when present. All names in a
live frame must be distinct. Even names with zero memory cells count.

`check_linear` makes this check mandatory for complete certificates.
`Linear.Prefix.ready` constructs the operand vector and proves disjoint use
after any finite prefix from a declared entry with the correct argument
count. This includes recursive calls and prefixes with no later return.
`Linear.at_entry` lifts a terminating derivation to one that consumes every
frame. These theorems concern binding ownership. Two different names may
still contain equal pointers.

[Semantic.Accepted.ready](../../checker/HairyCairoChecker/SierraCasm/Semantic.lean)
adds the actual libfunc precondition at each reachable invocation on
admissible inputs. `Accepted.linear` proves both directions between linear
executions and the checked return family for every execution context.
Neither result assumes termination of the compiled machine.

### Construct a proof batch directly from metered artifacts

Run the following from the project root. Append `--lir lir.json lir-cert.json`
for the native route to bind the exact LIR and placement proof as well.

```sh
python3 -I tools/construct_entries.py checker/.lake/build/bin/hc-check \
  program.sierra.json program.casm.json cert.json meta.json costs.json
```

The command prints JSON containing `seeds` and the installed checker's
`receipt`. The digest in the receipt covers the seeds serialized with
sorted keys and compact separators, without a trailing newline. The
[constructor](../../tools/construct_entries.py) uses the ordered entry
table and the types of the actual arguments. It chooses an inhabitant,
executes the supported hint and CPU operations to propose memory, then
invokes Lean. There is no case-name table, expected result, known step
count or prewritten trial. An unsupported type or hint, inconsistent
assignment or failed Lean check stops the batch.

The coverage gate separately pins the generated receipts for every
program with a successful semantic proof, including the ten paired source
programs. The 500 automatically chosen calls below overlap the other
evidence and should be counted separately. This additional test makes
no claim of exhaustive input coverage.

| Configuration | Programs | Entries | Isolated payloads | Steps through RET |
| --- | ---: | ---: | ---: | ---: |
| 2.19.6 reference | 29 | 124 | 56 | 6,572 |
| 2.19.6 native | 29 | 126 | 61 | 6,467 |
| 2.22.0 reference | 29 | 124 | 56 | 6,580 |
| 2.22.0 native | 29 | 126 | 61 | 6,475 |

### Execution through RET at every proved entry

Add `--runs entry-runs.json` just before `--meta` in either command above.
The installed checker requires the metered semantic proof and validates
the entire batch. [`EntryRuns.Batch.sound`](../../checker/HairyCairoChecker/SierraCasm/EntryRuns.lean)
gives a legal input and a concrete execution **for every declared
function**, including helpers unreachable from the proposed main calls.
`Batch.every` proves each submitted call. The input groups occupy the
actual parameter cells, the machine reaches the specified return
instruction with the original frame, takes the final RET and has the
same result cells before and after it. The grouped result belongs to the
exact Sierra family in every context. For placed code `Covered.placed`
also gives an LIR execution returning that result.

The smaller input format `hc-execution-seeds/v1` takes `bindings` and
`calls`. Each call supplies exactly `index`, grouped `args` and sorted
sparse `cells`. Memory includes the program, stack and proposed hint
assignments. Lean recomputes the semantic outcome, resolves the entry
and finds the first certified RET of the initial frame. It derives the
word, pointer, registers, instruction count and rendered result. The
search bound is 4,096 steps before RET. Failure to construct any row
rejects the entire batch.

The full observation format `hc-executions/v1` additionally requires
exact equality with the reconstructed claim. Its `bindings` field is the
full `hc-check/semantic/v1` receipt without `--runs`. Each row of `calls`
binds the ordered index, function id, Sierra statement, certified word
offset, grouped parameters and results, sparse zero-default memory,
instruction count before RET, final PC, AP and FP, and the payload
pointer and optional word. The v1 reader limits AP to below 4096 and
reserves 1024 cells for range witnesses. A payload at 5120 needs an
explicit cell even when its value is zero. Repeating an input with a
different memory assignment cannot increase the count. An omitted
entry, changed result group or misplaced return fails the whole batch.

[Batch.owned](../../checker/HairyCairoChecker/SierraCasm/EntryRuns.lean)
ties the entry proof to this reconstruction and to a second
[CPU replay](../../checker/HairyCairoChecker/SierraCasm/Payload.lean)
with cell 5120 absent. For a payload, the checker identifies an adjacent
allocation and append in Sierra and matches their exact CASM locations,
frames and operands. The prefix, allocation and suffix through RET execute
even without the cell. The append settles a fresh one-word array in that
same execution. The checker separately bounds the largest range-check
consumption at each visited PC below the payload region. The proof concerns
the CPU and the supplied assignments. It does not verify an external hint
implementation or establish freshness in an arbitrary caller heap.

The [coverage gate](../../tools/entry_coverage.py) checks both input
formats against both producers and pins each full `hc-check/entry-runs/v2` receipt, including
the exact batch digest. Preflight recomputes this ledger. The ten
source proofs on 2.19.6 and twelve on 2.22.0 supply `EntryRuns.Covered` via `Complete.executions`
directly from their source executions. Their rows stay separate from
the finite samples. Counts below separate both releases.

| Route | All-source-input entries | Additional sampled entries | Sampled calls | Sampled steps including RET |
| --- | ---: | ---: | ---: | ---: |
| 2.19.6 reference | 23 | 101 | 209 | 11,245 |
| 2.19.6 native | 23 | 103 | 214 | 12,237 |
| 2.22.0 reference | 32 | 92 | 190 | 9,591 |
| 2.22.0 native | 32 | 94 | 195 | 10,583 |

The four routes total 390 sampled entry positions, 808 calls and 43,656 machine
steps including RET. Of those calls, 490 exercise the isolated append.
The 19 sampled programs on 2.19.6 and 17 on 2.22.0 have, on each route, all-input **Sierra** proofs.
Their sampled machine runs establish existence on those inputs. They
leave general machine progress, source preservation, and fresh allocation
in an arbitrary surrounding heap open. The new receipt has
`production: false`. No finite test changes the release standard.

### Coverage by route

`make assurance-coverage` checks all 100 pinned files on both routes
under each release. The table gives all-functions semantic typing. The
last two columns include only programs with one of these proofs.

| Release and route | Unique raw | Exact family | No proof | Functions | Statements |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2.19.6 reference | 13 | 26 | 61 | 208 of 650 | 6,006 of 26,612 |
| 2.19.6 native | 12 | 27 | 61 | 207 of 649 | 6,443 of 27,050 |
| 2.22.0 reference | 13 | 26 | 61 | 208 of 650 | 6,006 of 26,441 |
| 2.22.0 native | 12 | 27 | 61 | 207 of 649 | 6,443 of 26,907 |

The same 39 files qualify on all four configurations. Of the 26 reference families,
`u256_inv_mod` is accepted through the type-driven layout and nine through the
[book of all functions](#loops-and-recursive-functions). The runs of these ten are
constructed, one for each entry, because they have no hand-written profile. If a
run does not fit the layout, the constructor retries it with less gas, so some
runs follow the out-of-gas path. Native
`u512_divmod` inlines the product, tests both divisor limbs and has
a panic helper. It needs the exact-family policy. The [native controls](../../tools/check_native_wide_division.lean)
check that branch, nonzero propagation, all nine verifier links and
every statement. The reference version admits raw uniqueness. Neither
a shared name nor this typing result establishes equal observable behavior
between compilers.

The [coverage verifier](../../tools/semantic_coverage.py) recomputes
the denominators and validates each positive receipt or explicit semantic
refusal. The metered report uses `hc-automatic-coverage/v2`. Exact native
LIR, placement certificate, Sierra, backend and statement obligations
are pinned separately for both releases. Preflight additionally reconciles
all 100 native 2.22.0 programs with the independently produced compatibility
artifacts. To add a case, check each route and entry, update the affected
policy only with corresponding proof evidence, and rerun the negative
controls. A missing artifact, detached proof or changed target fails the
gate even if all totals stay constant.

## Explicit counter domains for charged calls

`sierra-casm-funded` is a separate, opt-in theorem for metered programs.
The original `sierra-casm-semantic` command keeps its unrestricted
input domain. Both commands use the complete kernel, the same price
solver, the actual CASM instruction boundaries and the release checks
above. The funded command additionally requires constant prices. A
schedule with runtime token charges needs a different proof.

```sh
hc-check sierra-casm-funded program.sierra.json program.casm.json cert.json \
  --meta meta.json --costs costs.json --json
hc-check sierra-casm-funded program.sierra.json program.casm.json cert.json \
  --lir lir.json lir-cert.json --meta meta.json --costs costs.json --json
```

The [entry theorem](../../checker/HairyCairoChecker/SierraCasm/Funded.lean)
gives one `limits` row for every declared function in order. The row
names the original function ID, Sierra entry statement, headroom and
solver wallet. Let `g` be the natural value of the gas parameter, the
second argument group. A payload helper has no gas parameter and uses
zero for this test. Use ordinary integer addition throughout.

* `Checked.entries_exact` proves that an input is accepted exactly when
  it is semantically typed and `g + headroom < 2^64`. It proves
  `headroom ≤ wallet < 2^64` at each index and identifies the wallet
  with the entry's actual solved reserve.
* `Checked.sound` rules out every ill-typed execution and determines all
  grouped Sierra returns in every heap context. Every returning machine
  under `Automatic.Run` selects one such result and restores the frame.
  `Checked.placed` gives this same family in both directions for verified
  native LIR. The location of a panic array can vary.
* `Checked.funded` applies when a caller starts with a budget below
  `2^64`, pays the wallet and passes the remainder as `g`. It proves
  admission and bounds each returned gas token by that budget. Before
  subtraction the caller must establish that the budget covers the
  wallet. The receipt makes no assertion about any external runner.
  It leaves source correctness, universal machine execution and
  production approval open.

The [net-refund proof](../../spec/HairyCairoSpec/Math/Charged.lean)
tracks the cumulative credit on each branch and requires a strict
counter decrease on each repeat. For these three layouts the helper,
closed caller and loop have the following bounds. Payload helpers require
zero extra headroom.

| Program | Withdrawal | Net headroom | Helper wallet | Main wallet | Loop wallet |
| --- | ---: | ---: | ---: | ---: | ---: |
| `felt_div` | 1,970 | 800 | 3,170 | 3,670 | 1,870 |
| `u16_math` | 3,890 | 700 | 3,070 | 3,570 | 1,870 |
| `u256_divmod` | 8,560 | 800 | 3,470 | 4,070 | 1,970 |

For each helper and loop the [boundary proof](../../checker/HairyCairoChecker/SierraCasm/ChargedRun.lean)
checks two complete machine executions with the same other inputs.
The last admitted example returns `2^64 - 1` gas. Raising its initial
counter by one returns `2^64`, outside the gas type. The latter input
is ordinarily typed but fails the published guard. A caller that pays
the solved wallet from a 64-bit budget cannot supply it. The controls
establish a real difference between the two domains. They do not
establish a defect in a funded runner.

The [recursive-call proof](../../spec/HairyCairoSpec/Refine/ChargedNetwork.lean)
requires room for the whole wallet. At a call, the live gas plus the
callee's reserve must be strictly smaller than the caller's entry gas
plus its reserve. The induction proves that evaluation never uses the
zero-rank fallback. A checked continuation handles the returned gas,
ordinary result or propagated panic, including across mutual calls.
This policy covers `closures`, `loop_break`, `loop_sum`,
`mutual_recursion` and `recursion_fib`.

For `recursion_fib`, a one-cell uninitialized tuple may contain any
field element. The [local-slot invariant](../../spec/HairyCairoSpec/Refine/ChargedLocal.lean)
allows arbitrary differences in the hidden cell. Allocation must be
correct for every residue, including across recursive calls. A program
can initialize the cell or discard it. Reading its previous contents
as an ordinary value is outside this policy.

On each release these eight additional programs cover 62 functions,
1,700 reference statements and 1,686 native statements. The
[installed checks](../../tools/funded_coverage.py) verify all 100
decisions on both routes, reconstruct each limit against the true
declaration order and pin all artifact bindings. The [execution
driver](../../tools/check_charged.lean) checks 66 admissible calls,
11,427 CPU steps through RET and 43 allocations over the first three
programs per release and route. Six additional boundary executions
per configuration remain excluded. Every assignment and exclusion
is bound to the [separate run ledger](../../tools/charged_runs.py).
The [recursive executions](../../tools/charged_network.py) add 82 calls,
1,852 instructions and 55 allocations at the 42 entries of the other
five programs. The native `closures` uses 239 statements and a different
argument order. Its reference uses 253 statements. Each has its own
binding. The gate checks execution at every declared function, including
out-of-gas paths, without requiring every `main` example to succeed.
Eight of these programs now also have an unrestricted
[book proof](#loops-and-recursive-functions). The funded check accepts such
a program only with its own complete `sierra-casm-semantic` receipt for the same
artifact, and every other program only with a refusal. It cannot discharge any source or unrestricted obligation
with a funded receipt.

## Pinned corpus coverage

The reference measurement uses the 100 pinned Sierra and CASM pairs for each
Cairo version. It generates registry certificates, gas metadata and local
costs with the corresponding release oracle. The native route separately
compiles each pinned Cairo file through placed LIR to Sierra and CASM. Every positive classification comes from the real
`hc-check` binary. The measurement checks the corpus manifests and the
complete receipt hashes.

| Cairo profile | Typed | Conditional only | Partial | Unsupported backend | Functions in typed programs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2.19.6 | 13 | 87 | 0 | 0 | 35 of 650 |
| 2.22.0 | 13 | 87 | 0 | 0 | 35 of 650 |

Both profiles admit `ap_revocation`, `boolean_ops`, `bounded_guarantees`, `bounded_nonzero`,
`conversions`, `felt_arith`, `gas_balance`, `i128_ops`, `int_consts`, `legacy_constants`, `sint_ops`,
`sn_addresses` and `u512_divmod`. Together they cover 1,219 statements per
profile. The regression gate pins both manifests, all 100 complete
backend checks, these thirteen specific all-functions proofs, and the program,
function and statement counts. A gain elsewhere cannot cancel a lost proof.
The [negative controls](../../tools/test_automatic_coverage.py) exercise
this rule. Conditional means the ordinary complete backend receipt succeeded
and the stronger semantic typing check refused the program. A partial result
requires acceptance in partial mode with explicit uncertified statements.
Unsupported backend means even the corresponding ordinary check refused the
evidence. A missing tool, stale pin, malformed report or failed metadata check
aborts measurement. These counts measure whole-program typing coverage.
They give no rate for CASM execution witnesses or source validation.

Within the 87 conditional rows, the separate outcome check covers
`u32_math`, `u64_math`, `u128_math`, `integer_sqrt`, `div_rem`,
`panic_path`, `wide_mul`, `tuple_struct`, `small_checks`, `u256_math`,
`u256_muldiv`, `i8_math`, `struct_option`, `i128_math`, `storage_roundtrip`
and `match_enum`. That is 89 functions and 2,137 statements per release.
All sixteen programs retain conditional
status in the deterministic table.
The [driver](../../tools/check_automatic_outcome.lean) checks 42 terminal
error arms in the open entries. It counts a selector of one only at the
declared error type. The Boolean constructors in `u128_math` at statement
11 and `tuple_struct` at 108 have their own controls. The latter program
also tests the caller's error propagation at 207 by forcing signed
overflow in the callee. For `small_checks`, the tests exercise all 65,536
`u16` values for the trim, increment, decrement and cast rules, and force
each of the two calls to fail in turn. In `u256_math` they check all
five product chains, division boundaries and forged product limbs.
In `u256_muldiv` they force each of three rounding failures and both
absent-option failures. The range pointer advances by 99 for each call
and the caller expands the panic padding from one to three cells.
The measurement
matches the installed receipt to the same files and checks the independently
recorded observation. Changing the helper, selector, padding, pointer
advance, declaration identity or proof scope must fail.

For `i8_math`, the [signed rules](../../spec/HairyCairoSpec/Refine/AutomaticSigned.lean)
separate the minimum signed integer before negation and split the dividend
at zero. The quotient and remainder bounds retain the divisor's nonzero
condition. The driver checks all 65,536 ordered byte pairs and all 65,536
signed 16-bit narrowings, including both failure directions. The caller
must check both child results even when the return types are identical.

For `struct_option`, a negative coordinate and a signed-minimum panic take
different paths. The checker distinguishes the successful empty option
from a panic and requires permission to drop the saved unsigned scalar
if the second call fails. The controls exercise failed conversions, zero
fallbacks, both nested panics and overflow in the final addition.

For `i128_math` the checker types all three multiplications in
`3*x*x - 17*x + 5`, the signed subtraction and addition, and the
subtraction in the closed caller. Controls distinguish upper and lower
overflow, the product witness, its verifier, result padding and the
saved values dropped on a nested failure. The mathematical test vectors
include both endpoints and values around low- and high-word boundaries.
The exact Sierra family proof covers all inputs. The polynomial formula
itself is compared on selected inputs.

The [wide division controls](../../tools/check_wide_division.lean)
evaluate all three Sierra functions in `u512_divmod`. They compare products,
remainders and range pointer advances with independent natural arithmetic,
including maximal limbs and a divisor with only its high limb set. The
closed entry must also reproduce the pinned result. Changes to the
declarations, domains, multiplication tokens and their consumers must fail.
The execution batches also check the physical range cells of four
reference calls and nine native calls per profile. A source preservation
proof and execution for all legal inputs remain open.

The [scalar controls](../../tools/check_wide_scalars.lean) check all 25
ordered width pairs, signed substitutions, floor roots at limb boundaries
and incorrect declarations. The deterministic checks of `div_rem` and
`integer_sqrt` both stop at the return type of a panic helper. Fourteen
[proof mutations](../../tools/check_source_mutations.py) alter carry
addition, maximum tests, singleton increments, limb extraction, product halves and consumers, quotient tokens,
remainder computation, root inputs and range pointer advances.

For the exact 63-word `bounded_guarantees` image, [CompiledSplit](../../checker/HairyCairoChecker/Source/CompiledSplit.lean)
constructs a 21-step execution through RET for **every** `u128` input,
including all four guarantee verifiers. [SplitLaw](../../checker/HairyCairoChecker/Source/SplitLaw.lean)
also quantifies over arbitrary returning executions under the checked layout
and `Automatic.Run` premises. It identifies the eight physical range cells
as the four little-endian limbs, each followed by that limb plus
`2^128 - 2^32`, and proves the pointer advances by eight.
This argument is independent of the choice of hint outputs.

The [guarantee controls](../../tools/check_guarantees.lean) check all eleven
inputs to `zero_test`, concrete split images, the physical range cells
and the closed caller's Sierra return on each profile.
A separate image decomposes `2^32` with low limb
`2^32` and three zero limbs. All 21 CPU steps through RET succeed.
The adjusted low limb equals `2^128`, so the physical range check fails
and the witness must be refused. Other changes exercise aliasing, skipped
or reordered verifiers, forged type properties and field-equivalent literals.

For `bounded_nonzero` the [interval controls](../../tools/check_bounded.lean)
also replay all 42 legal open inputs and the closed caller through RET
for each release. They check singleton and maximal positive intervals and
require 21 refusals, including unreduced out-of-range literals, duplicate
declarations and mismatched wrappers and conversions.

The [success controls](../../tools/check_success.lean) exercise payloads of
zero, one, two, three and five cells. Both releases replay five open
`felt_arith` inputs and the closed caller. They reject altered selectors,
padding, declaration flags, layouts and unsupported input domains.

The `boolean_ops` and `bounded_nonzero` rows also record
[finite source proofs](18-independent-assurance.md#finite-input-domains).
These require every open input and the closed caller, with exact nominal
types, raw cell values and checked execution through the final RET.

The `felt_arith` row additionally records a
[source preservation proof](18-independent-assurance.md#field-arithmetic-and-a-nested-call).
The measurement elaborates the test modules in a fresh directory and
checks the five backend digests against the typed receipt. It also checks
the original source and observation digests against the pinned files.
That check covers both entries on the full domain. Its ten replay samples
and 202 negative controls per release exercise the executable checker.
With `--hs` and `--rust` it repeats these controls on a fresh native
translation and checks the placed LIR and proof of agreement with the
reference image. The `make assurance-coverage` target requires both
producers and both releases.

In each profile, 49 of the 87 typed refusals stopped first at a parameter
or result type and 19 more at a callee return. The remaining 19 stopped
first at a missing rule or unsupported arguments. A separate pass over
**all** function declarations using the actual domain decoder found 481
unsupported signatures on 2.19.6 and 480 on 2.22.0, across 85 programs in
each. Only `debug_branch` and `unreachable_branch` have fully supported
signatures and still fail typing. They require `trace` and `unsafe_panic`,
respectively. The 64-bit `GasBuiltin` domain removes the three former
gas-only signature gaps. `boxed_enum_gas` still has a boxed parameter
at entry 0. The diagnostic keeps every parameter and all gas obligations intact.

To reproduce the [measurement](../../tools/check_automatic_coverage.py)
with the built release oracles and checker, run `make corpus` to materialize
2.22.0, then the first command for the release report. The second adds the
legacy 2.19.6 profile; its report is not a release report and
`make production-preflight` refuses it.

```sh
python3 -I tools/check_automatic_coverage.py --report build/automatic/metered-coverage.json
python3 -I tools/check_automatic_coverage.py --legacy --report build/automatic/legacy.json
make assurance-coverage
```

The JSON records each program's status, first refusal where applicable, and
the entry points and top-level type families of every unsupported signature.
`--current PATH` accepts another materialization only if the release
inventory and all pinned hashes match.
