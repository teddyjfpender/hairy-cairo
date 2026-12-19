import HairyCairoChecker.Math.NarrowSite
import HairyCairoSpec.Refine.MathDowncast

/-! # Strict unsigned downcast at an actual checked two-way site -/

namespace HairyCairoChecker.Math.Downcast

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine V1
open HairyCairoSpec.Math.Narrowing MathDowncast MathNarrowing NarrowSource

/-- Three independently resolved nominal endpoints and two widths. -/
structure Signature where
  /-- RangeCheck type ID. -/
  rc : Nat
  /-- Source type ID. -/
  src : Nat
  /-- Target type ID. -/
  dst : Nat
  /-- Source width. -/
  input : Nat
  /-- Target width. -/
  output : Nat
  deriving DecidableEq, Repr

/-- The open upper bounds, in declaration order. -/
def Signature.op (k : Signature) := Impl.downcast (2^k.input) (2^k.output)

/-- Exactly the canonical machine types, with strict narrowing. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Prop :=
  d.generic = "downcast" ∧ types d = some [k.src,k.dst] ∧
    k.input ∈ [8,16,32,64,128] ∧ k.output ∈ [8,16,32,64] ∧ k.output < k.input ∧
    Scalar p k.rc "RangeCheck" false ∧ Scalar p k.src s!"u{k.input}" true ∧
    Scalar p k.dst s!"u{k.output}" true ∧ Legal (2^k.input) (2^k.output)

instance (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Decidable (Declared p d k) := by
  unfold Declared
  infer_instance

private def width (p : V1.Sierra) (id : Nat) : Option Nat := do
  let ty ← p.types.lookup id
  [8,16,32,64,128].find? fun n => ty.generic == s!"u{n}"

/-- Resolve every argument before the implementation loses its type names. -/
def signature (p : V1.Sierra) (d : V1.Decl) : Option {k // Declared p d k} := do
  let [x,y] ← types d | none
  let k : Signature := ⟨← scalarId p "RangeCheck" false,x,y,← width p x,← width p y⟩
  if h : Declared p d k then return ⟨k,h⟩ else none

/-- Only copying an unsigned operand, materializing a range-check pointer
or an earlier exact narrowing may introduce these inputs. -/
def producers (p : V1.Sierra) (d : V1.Decl) : Option Role := do
  if d.generic == "dup" then
    let [id] ← types d | none
    let bits ← width p id
    guard (decide (Scalar p id s!"u{bits}" true))
    return ⟨.dup,[id],[[id,id]]⟩
  if d.generic == "store_temp" then
    let [id] ← types d | none
    guard (decide (Scalar p id "RangeCheck" false))
    return ⟨.storeTemp,[id],[[id]]⟩
  let k := (← signature p d).val
  return NarrowSite.role k.op k.rc k.src k.dst

/-- Exact text of the checked less-than-or-equal hint. Its result is
untrusted even when this text agrees with the artifact. -/
def hints (dst : Nat) : NarrowSite.Hints :=
  let h := "Core(Core(TestLessThanOrEqual { lhs: Immediate(BigIntAsHex { value: " ++
    toString (2^128 : Nat) ++ " }), rhs: BinOp(BinOpOperand { op: Add, a: CellRef { register: FP, " ++
    "offset: -3 }, b: Immediate(BigIntAsHex { value: -" ++ toString dst ++
    " }) }), dst: CellRef { register: AP, offset: 0 } }))"
  ⟨[(0,h)],"HairyCairoSpec.Refine.downcastImpl_sound"⟩

/-- The assertion tested by the arithmetic controls. The integer is
checked before embedding. The nominal argument and result IDs remain visible. -/
def check (rules : String) (k : Signature) (p : Felt) (x : Nat) (args : List Nat)
    (a : MathUnsigned.Answer) (ids checks : List Nat) : Bool :=
  decide (rules = version ∧ x < 2^k.input ∧ args = [k.rc,k.src] ∧
    a = answer (2^k.output) 1 p (Felt.ofNat' x) ∧
    ids = (if x < 2^k.output then [k.rc,k.dst] else [k.rc]) ∧
    checks = [word (2^k.output) x])

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {site : Option Site}

/-- Exact declaration and layout. Both predecessors of every join are
checked by the input provenance derivations in the evidence below. -/
def Placed (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx) (row : NarrowSite.Row)
    (k : Signature) (l : Layout) : Prop :=
  Declared p d k ∧ p.implFor d ctx = some k.op ∧
    NarrowSite.Source p b.site (producers p) row (NarrowSite.role k.op k.rc k.src k.dst) ∧
    NarrowSite.Placed p ctx b.md b.site b.checked.val row k.op (refs l) 17
      (compiled l (2^k.output)) (hints (2^k.output))

instance (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx) (row : NarrowSite.Row)
    (k : Signature) (l : Layout) : Decidable (Placed b d ctx row k l) := by
  unfold Placed
  infer_instance

/-- The same artifact supplies arithmetic admission, physical references,
nominal provenance and every byte of the constructive execution. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {atSite : Option Site}
    (b : LocalStore.Bound p atSite) (row : NarrowSite.Row) (k : Signature) (l : Layout) : Prop :=
  Placed b d ctx row k l ∧
    NarrowSite.Inputs (NarrowSite.context b (producers p)) b.site.index row k.rc k.src ∧
    let src := 2^k.input
    let dst := 2^k.output
    (0 < src ∧ branch dst 0 = 0 ∧ dst < src ∧ branch dst dst = 1) ∧
      ∀ ptr x, x.val < src →
        let a := answer dst 1 ptr x
        MathUnsigned.Exact (Sierra.downcast src dst) [[ptr],[x]] a ∧
        check version k ptr x.val [k.rc,k.src] a
          (if x.val < dst then [k.rc,k.dst] else [k.rc]) [word dst x.val] ∧
        AllExits (compiled l dst) (refs l) (Sierra.downcast src dst) dst 1 (columns dst) ptr x ∧
        Realized (compiled l dst) (refs l) (Sierra.downcast src dst) dst 1 (columns dst) x

theorem complete {b : LocalStore.Bound p site} {row : NarrowSite.Row} {k : Signature} {l : Layout}
    (placed : Placed b d ctx row k l)
    (inputs : NarrowSite.Inputs (NarrowSite.context b (producers p)) b.site.index row k.rc k.src) :
    Evidence p d ctx b row k l := by
  obtain ⟨_, _, _, _, _, _, _, _, legal⟩ := placed.1
  refine ⟨placed, inputs, both legal, ?_⟩
  intro ptr x hx
  refine ⟨MathUnsigned.downcast_exact hx, ?_, allExits l legal ptr hx, realized l legal hx⟩
  have identity : Felt.ofNat' x.val = x :=
    Fin.ext (MathUnsigned.read_nat x.isLt (Nat.le_refl _))
  simp only [check, decide_eq_true_eq, identity, hx, and_self]

/-- First demand the exact artifact. Only then traverse incoming edges. -/
def resolve (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx) :
    Option {q : NarrowSite.Row × Signature × Layout // Evidence p d ctx b q.1 q.2.1 q.2.2} := do
  let k := (← signature p d).val
  let row ← NarrowSite.read p b.site.index
  let l := if LocalStore.binding b.checked.val b.site.index row.rc == some [.deref ⟨.fp,-4⟩]
    then Layout.initial else Layout.joined
  if h : Placed b d ctx row k l then
    let ok ← NarrowSite.inputs (NarrowSite.context b (producers p)) b.site.index row k.rc k.src
    return ⟨(row,k,l), complete h ok.down⟩
  else none

end HairyCairoChecker.Math.Downcast
