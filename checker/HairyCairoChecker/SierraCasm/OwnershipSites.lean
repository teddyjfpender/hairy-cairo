import HairyCairoChecker.SierraCasm.Ownership
import HairyCairoChecker.SierraCasm.Obligations
import HairyCairoSpec.Refine.OwnershipCode

/-! # Heap footprint of each registry implementation

`Footprint.classify` is an exhaustive table: every `Impl` constructor names
how its code relates to heap reservations, so a new constructor needs an
explicit decision.

* `alloc`: starts a reservation (`array_new`, `into_box`).
* `extend`: writes the next cells of an existing reservation (`array_append`).
* `read`: reads cells of an existing reservation (boxes, indexed reads).
* `split`: derives a new descriptor of an existing reservation (pops, slices,
  spans) without writing heap cells.
* `frame`: works on frame cells (`alloc_local`, `store_local`, boxed locals).
* `stack`: touches no heap reservation. Pointer operands, if any, address a
  builtin segment such as the range check.
* `record`: addresses builtin records, circuit values or the builtin-cost
  table through a pointer the statement received (hashes, bitwise, curve and
  circuit builtins, priced gas).
* `dict`: addresses the segment arena and dictionary segments.
* `request`: addresses a system-call or cheatcode buffer.
* `unmodeled`: `blake2s`, whose opcode extension reads and writes memory that
  `Accesses` does not list. `HairyCairoSpec.Refine.OwnershipCell` covers its
  output words separately.

The ledger describes the heap reads of every class but `unmodeled`: for
`record`, `dict` and `request` the memory belongs to segments that existed
before the run (below the floor) or that a hint of the run made
(`AllocatorContract.access_owned`), not to a reservation this table names.

The table is a policy, not a premise of any soundness theorem. What a step can
claim is decided by its instruction (`Ledger.Placed.claim_instr`), whatever its
class. `writeSite` names, for the two writing implementations, the pointer
cell and base offset of the cells their stores claim, and `writeSite_claim`
proves that a claim at the `j`-th store is exactly `pointer + base + j`.

`classify_allocation` and `classify_arrayOwnership` relate the table to the
release gaps: the `allocation` proof scope is exactly `alloc` plus `blake2s`
(which is `unmodeled`), and the `array_new`/`array_append` rows are `alloc` for
`array_new` and `extend`. So the `blake2s` allocation sites are not covered by
the write lemmas; see `HairyCairoSpec.Refine.OwnershipCode` for why.

`demo_append_claim` is the non-vacuity witness: the real code of
`array_append` for a two-cell element, run for two steps, is certified with a
placed ledger, and `writeSite_claim` identifies the claimed cells.
-/

namespace HairyCairoChecker.V1.Own

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership

/-- How an implementation's code relates to heap reservations. -/
inductive Footprint where
  /-- Starts a reservation. -/
  | alloc
  /-- Writes the next cells of an existing reservation. -/
  | extend
  /-- Reads cells of an existing reservation. -/
  | read
  /-- Derives a descriptor of an existing reservation without writing. -/
  | split
  /-- Works on frame cells. -/
  | frame
  /-- Touches no heap reservation. -/
  | stack
  /-- Addresses builtin records, circuit values or the builtin-cost table. -/
  | record
  /-- Addresses the segment arena and dictionary segments. -/
  | dict
  /-- Addresses a system-call or cheatcode buffer. -/
  | request
  /-- Memory effect not described by the ledger. -/
  | unmodeled
  deriving DecidableEq, Repr

/-- Public spelling. -/
def Footprint.label : Footprint → String
  | .alloc => "alloc"
  | .extend => "extend"
  | .read => "read"
  | .split => "split"
  | .frame => "frame"
  | .stack => "stack"
  | .record => "record"
  | .dict => "dict"
  | .request => "request"
  | .unmodeled => "unmodeled"

/-- The class writes heap cells. -/
def Footprint.writes : Footprint → Bool
  | .alloc | .extend => true
  | _ => false

/-- Exhaustive footprint table. -/
def Footprint.classify : Impl → Footprint
  | .arrayNew | .intoBox _ => .alloc
  | .arrayAppend => .extend
  | .unbox _ | .arrayGet _ | .boxedStruct _ | .boxedEnum _ _ | .enumV2 _ _ _ | .staticBox _ _ _ => .read
  | .arrayPopFront _ _ | .arrayPopBack _ | .multiPop _ _ | .arraySlice _ | .arrayLen _
  | .spanFromTuple _ | .tupleFromSpan _ => .split
  | .allocLocal _ _ | .storeLocal | .finalizeLocals _ | .localBox _ _ => .frame
  | .blake _ => .unmodeled
  | .dictNew | .dictGet | .dictFinalize | .dictSquash => .dict
  | .syscallFrame _ | .diagnostic _ | .cheatcode _ => .request
  | .builtin _ | .byteReverse | .ecAddMul | .ecInit | .circuitInit _ | .circuitInput
  | .circuitDesc _ _ | .circuitOutput _ | .circuitEval _ | .circuitFailure | .u96Verify | .u96All _
  | .ecFinalize | .withdrawGasAll _ _ | .getBuiltinCosts _ | .pricedWithdrawal _ _ _
  | .pricedRefund _ _ _ _ => .record
  | .feltBinOp .. | .const .. | .rename | .dup | .drop | .storeTemp | .jump | .branchAlign ..
  | .feltIsZero | .u128Add | .smallAdd .. | .sub .. | .eq | .enumInit .. | .enumMatch ..
  | .enumMatchZero | .enumMatchOne .. | .passthrough | .revokeAp | .structConstruct
  | .structDeconstruct .. | .redepositGas .. | .withdrawGas .. | .divmod .. | .feltDiv | .wideMul ..
  | .downcast .. | .positiveCast .. | .trim .. | .enumMatchN .. | .constCells .. | .feltOpConst ..
  | .unspentGas .. | .intRangeTryNew | .intRangePop | .gasReserveCreate | .ecNeg | .ecIsZero
  | .boolNot | .unsafePanic | .boolBinary .. | .intDiff .. | .intWideMul | .uintSqrt | .verifyU32
  | .boundedDiv .. | .constantDiv .. | .wideDiv .. | .uint128Divmod | .uint128sFromFelt
  | .wideInterval .. | .narrowInterval .. | .verifyMul | .compactMul | .mulWitness | .indexEnum ..
  | .constrainInt .. | .downcastNonnegative .. | .signedOverflow .. | .downcastBoth ..
  | .doubleIsZero | .storageBase | .doubleRoot | .wordWitness | .doubleDiv | .quadDiv
  | .fieldDowncast .. | .ecTryNew | .ecAdd | .ecFromX | .u96Single | .u96Peel .. | .circuitModulus
  | .inverse | .qmBinary .. | .qmPack | .qmUnpack => .stack

/-- The writing classes are exactly `alloc` and `extend`. -/
theorem classify_writes (i : Impl) :
    (Footprint.classify i).writes = true ↔ i = .arrayNew ∨ (∃ n, i = .intoBox n) ∨ i = .arrayAppend := by
  cases i <;> simp [Footprint.classify, Footprint.writes]

/-- **The `allocation` proof scope.** It is exactly the `alloc` class plus
`blake2s`, which is `unmodeled`. -/
theorem classify_allocation (i : Impl) :
    ProofScope.classify i = some .allocation ↔
      Footprint.classify i = .alloc ∨ ∃ last, i = .blake last := by
  cases i <;> simp [ProofScope.classify, Footprint.classify]

/-- **The array-ownership rows.** `array_new` is `alloc`, `array_append` is
the only `extend`. -/
theorem classify_arrayOwnership (i : Impl) :
    (i = .arrayNew ∨ i = .arrayAppend) ↔
      (Footprint.classify i = .extend ∨ (Footprint.classify i = .alloc ∧ ∀ n, i ≠ .intoBox n)) := by
  cases i <;> simp [Footprint.classify]

/-- The pointer cell and the base offset of the cells a writing
implementation's stores claim, in the registers of its entry. -/
def writeSite (i : Impl) (ins : List RefExpr) : Option (CellRef × Nat) :=
  match i with
  | .arrayAppend =>
    match ins with
    | [[_, ee], _] => RefExpr.asBuffer [ee]
    | _ => none
  | .intoBox _ =>
    match ins with
    | [_] => some (tmp 0, 0)
    | _ => none
  | _ => none

theorem build_arrayAppend (T : Int) (ins : List RefExpr) :
    Impl.build .arrayAppend T ins = arrayAppendImpl ins := rfl

theorem build_intoBox (n : Nat) (T : Int) (ins : List RefExpr) :
    Impl.build (.intoBox n) T ins = intoBoxImpl n ins := rfl

/-- **Each store of a writing implementation claims the next cell.** For a
registry build with a write site `(p, k₀)`, entered at `s` with pointer `P` in
`p`, a claim of a placed ledger at the `j`-th store is cell `P + k₀ + j`. -/
theorem writeSite_claim {m : Memory} {tr : Nat → Registers} {n : Nat} {Lay : Layout} {L : Ledger}
    (h : L.Placed m tr n Lay) {i : Impl} {T : Int} {ins : List RefExpr} {c : Compiled}
    (built : i.build T ins = some c) {p : CellRef} {k₀ : Nat} (site : writeSite i ins = some (p, k₀))
    {s : Registers} (hl : Loaded m s.pc (wordsOf c.code)) {P : Felt} (hp : p.read m s = some P)
    {j : Nat} (hj : j < c.code.length) {k : Nat} (hk : tr k = s.afterAsserts (c.code.take j))
    {r j' cell : Nat} (cl : L.Claims r j' cell k) : cell = P.val + (k₀ + j) := by
  unfold writeSite at site
  split at site
  · split at site
    · rw [build_arrayAppend] at built
      exact arrayAppend_claim h built site hl hp hj hk cl
    · cases site
  · split at site
    · cases site
      rw [build_intoBox] at built
      rw [Nat.zero_add]
      exact intoBox_claim h built hl hp hj hk cl
    · cases site
  · cases site

/-! ## Non-vacuity: two stores of `array_append` -/

/-- The array `[fp+0], [fp+1]` and a two-cell element `[ap+0], [ap+1]`. -/
def demoAppendIns : List RefExpr :=
  [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩], [.deref ⟨.ap, 0⟩, .deref ⟨.ap, 1⟩]]

/-- `[ap+j] = [[fp+1]+j]`. -/
def demoStore (j : Int) : Instr := ⟨.assertEq ⟨.ap, j⟩ (.doubleDeref ⟨.fp, 1⟩ j), false⟩

/-- The registry's code for it: `[ap+0] = [[fp+1]+0]` and `[ap+1] = [[fp+1]+1]`. -/
def demoAppend : Compiled :=
  ⟨[demoStore 0, demoStore 1], [⟨.fallthrough, 0, 2, [[.deref ⟨.fp, 0⟩, .binOp .add ⟨.fp, 1⟩ (.imm 2)]]⟩],
    0, none⟩

theorem demoAppend_built : Impl.build .arrayAppend 0 demoAppendIns = some demoAppend := by decide

/-- Code at 0 and 1; the frame at `fp = 8` holds the empty array `[100, 100]`;
the element `7, 9` is on the stack at 10; the heap cells 100 and 101 receive it. -/
def demoAppendMemory : Memory := fun j =>
  match j with
  | 0 => some (Felt.ofInt ((demoStore 0).words[0]!))
  | 1 => some (Felt.ofInt ((demoStore 1).words[0]!))
  | 8 => some 100
  | 9 => some 100
  | 10 => some 7
  | 11 => some 9
  | 100 => some 7
  | 101 => some 9
  | _ => none

/-- Two steps, three states. -/
def demoAppendStates : List Registers := [⟨0, 10, 8⟩, ⟨1, 10, 8⟩, ⟨2, 10, 8⟩]

/-- Program `[0, 2)`, execution `[6, 20)`, heap from 64. -/
def demoAppendLayout : Layout := ⟨⟨0, 2⟩, ⟨6, 20⟩, [], [0, 1, 8, 9], 64⟩

/-- One reservation: cells 100 and 101, claimed by steps 0 and 1. -/
def demoAppendLedger : Ledger := [⟨100, [7, 9], [0, 1]⟩]

theorem demo_append_check :
    check demoAppendMemory demoAppendStates 2 demoAppendLayout demoAppendLedger = true := by decide

/-- **Non-vacuity of `writeSite_claim`.** The certified trace of the real
`array_append` code satisfies every hypothesis, the second store does claim
cell 101, and `writeSite_claim` forces every claim at that step to be
`100 + (0 + 1)`. -/
theorem demo_append_claim :
    demoAppendLedger.Placed demoAppendMemory (traceOf demoAppendStates) 2 demoAppendLayout ∧
      writeSite .arrayAppend demoAppendIns = some (⟨.fp, 1⟩, 0) ∧
      demoAppendLedger.Claims 0 1 101 1 ∧
      ∀ {r j' cell : Nat}, demoAppendLedger.Claims r j' cell 1 → cell = 101 := by
  have v := check_sound demo_append_check
  have site : writeSite .arrayAppend demoAppendIns = some (⟨.fp, 1⟩, 0) := by decide
  refine ⟨v, site, ⟨by decide, by decide, rfl, rfl⟩, fun {r j' cell} cl => ?_⟩
  have hl : Loaded demoAppendMemory (traceOf demoAppendStates 0).pc (wordsOf demoAppend.code) := by
    show Loaded demoAppendMemory 0 (wordsOf demoAppend.code)
    unfold Loaded
    decide
  have hp : CellRef.read demoAppendMemory (traceOf demoAppendStates 0) ⟨.fp, 1⟩ = some 100 := rfl
  have := writeSite_claim v demoAppend_built site hl hp (j := 1) (by decide) (k := 1) (by decide) cl
  rw [this]; rfl

end HairyCairoChecker.V1.Own
