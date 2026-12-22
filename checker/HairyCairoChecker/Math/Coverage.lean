import HairyCairoChecker.Math.Packed
import HairyCairoChecker.Math.Reinterpret
import HairyCairoChecker.Math.Jump
import HairyCairoChecker.Math.Tracking
import HairyCairoChecker.Math.Frame
import HairyCairoChecker.Math.LocalBox
import HairyCairoChecker.Math.GasRead
import HairyCairoChecker.Math.Align
import HairyCairoChecker.Math.Array
import HairyCairoChecker.Math.Cast
import HairyCairoChecker.Math.Downcast
import HairyCairoChecker.Math.Address
import HairyCairoChecker.Math.WordWitness
import HairyCairoChecker.Math.Boolean
import HairyCairoChecker.Math.Bounded
import HairyCairoChecker.Math.BoundedArithmetic
import HairyCairoChecker.Math.Literal
import HairyCairoChecker.Math.Enumeration
import HairyCairoChecker.Math.PairConstant
import HairyCairoChecker.Math.Store
import HairyCairoChecker.Math.StoreResult
import HairyCairoChecker.Math.StoreCursor
import HairyCairoChecker.Math.Struct
import HairyCairoChecker.Math.Structural
import HairyCairoChecker.Math.Composite
import HairyCairoChecker.Math.Dispatch
import HairyCairoChecker.Math.Trim
import HairyCairoChecker.Math.Withdraw
import HairyCairoChecker.Math.MulVerify
import HairyCairoChecker.Math.MulWitness
import HairyCairoChecker.Math.ArrayRead
import HairyCairoChecker.Math.ArrayBuild
import HairyCairoChecker.Math.Box
import HairyCairoChecker.Math.ArraySpan
import HairyCairoChecker.Math.SiteRules
import HairyCairoChecker.Math.Interval
import HairyCairoChecker.Math.Division
import HairyCairoChecker.Math.WordPair
import HairyCairoChecker.Math.CurvePoint
import HairyCairoChecker.Math.Token
import HairyCairoChecker.Math.StorageKey
import HairyCairoChecker.Math.Reserve
import HairyCairoChecker.Math.SnapshotMatch
import HairyCairoChecker.Math.BuiltinRecord
import HairyCairoChecker.Math.DictAccess
import HairyCairoChecker.Math.BoxedMatch
import HairyCairoChecker.Math.Accumulator
import HairyCairoChecker.Math.CircuitData
import HairyCairoChecker.Math.Coefficients
import HairyCairoChecker.Math.HostRequest
import HairyCairoChecker.Math.WideDivision
import HairyCairoChecker.Math.BlakeRound
import HairyCairoChecker.Math.ByteOrder
import HairyCairoChecker.Math.PricedGas
import HairyCairoChecker.Math.ProgramPointer
import HairyCairoChecker.Math.SyscallRecord
import HairyCairoChecker.Math.CircuitRun
import HairyCairoChecker.Math.CurveRoot
import HairyCairoChecker.Math.ModularInverse
import HairyCairoChecker.Math.DictSquash
import HairyCairoChecker.Math.HostReply
import HairyCairoChecker.Math.Unwrap

/-! # Mathematical coverage of concrete Sierra invocations

An operation name is insufficient. Resolve the declaration with all its
generic arguments in this program and the builder's actual statement
context. Retain an inhabited domain and a proof of standalone execution for
the resolved specialization. Composition of local frames is a separate goal.
-/

namespace HairyCairoChecker.Math.Coverage

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx}

/-- A versioned rule supports this exact declaration. The execution proof
is for the standalone frame of the operation. -/
inductive Evidence (program : V1.Sierra) (decl : V1.Decl) (context : ImplCtx) : String → Prop
  /-- Signed relocation, actual jump words and exact instruction execution. -/
  | jump (pos : Jump.Edge) (h : Jump.Evidence program decl context pos) :
      Evidence program decl context HairyCairoSpec.Math.Jump.version
  /-- Zero instruction width and the exact known or revoked AP marker. -/
  | tracking (op : HairyCairoSpec.Math.Tracking.Op) (s : Site)
      (located : Tracking.Located program s op) (h : Tracking.Evidence program decl context op) :
      Evidence program decl context HairyCairoSpec.Math.Tracking.version
  /-- All allocations and the final AP advance on a common memory. -/
  | frame (s : Site) (u : Frame.Plan) (h : Frame.Evidence program decl context s u) :
      Evidence program decl context HairyCairoSpec.Math.Frame.version
  /-- An initialized FP cell, with a checked allocation and source. -/
  | initialized {site : Option Site} (b : LocalStore.Bound program site) (q : LocalStore.Instance)
      (h : LocalStore.Evidence program decl context b q) :
      Evidence program decl context HairyCairoSpec.Math.LocalStore.version
  /-- All cells of the same typed unbox result, in order. -/
  | initializedBox {site : Option Site} (b : LocalStore.Bound program site) (q : LocalBox.Instance)
      (h : LocalBox.Evidence program decl context b q) :
      Evidence program decl context HairyCairoSpec.Math.LocalStore.version
  /-- Exact solved static credit under explicit 64-bit counter headroom. -/
  | credit {site : Option Site} (b : Redeposit.Bound program site) (q : Redeposit.Instance)
      (h : Redeposit.Evidence program decl context b q) :
      Evidence program decl context HairyCairoSpec.Math.Redeposit.version
  /-- The original token and an independently priced and typed observation. -/
  | gasObservation {site : Option Site} (b : Redeposit.Bound program site) (q : GasRead.Instance)
      (h : GasRead.Evidence program decl context b q) :
      Evidence program decl context HairyCairoSpec.Math.GasRead.version
  /-- Checked local AP adjustment and exact empty result. -/
  | align (h : Align.Evidence program decl context) : Evidence program decl context Align.version
  /-- Raw array descriptor and physical instruction effect. Ownership is separate. -/
  | fieldArray (k : Array.Signature) (h : Array.Certified program decl context k) :
      Evidence program decl context HairyCairoSpec.Math.Array.version
  /-- Integers and field operations, including signed immediate operands. -/
  | integer (k : Integer.Primitive) (selected : Integer.resolve program decl context = some k)
      (inhabited : ∃ xs, Integer.Domain k xs ∧ Integer.Placed k xs)
      (total : ∀ xs, Integer.Domain k xs → Integer.Placed k xs →
        ∃ a, Integer.check k.rules program decl context xs a ∧ Integer.Realized k xs a) :
      Evidence program decl context k.rules
  /-- Exact assembly and disassembly of nominal products. -/
  | product (k : Struct.Signature) (selected : Struct.Declared program decl k)
      (inhabited : ∃ ms, Struct.Domain k ms)
      (total : ∀ xs : List (HairyCairoSpec.Math.Struct.Packet Felt),
        xs.map Prod.fst = k.inputIds → TypedFlow.Typed k.arguments (xs.map Prod.snd) →
        ∃ ms, Struct.Domain k ms ∧ xs = HairyCairoSpec.Math.Struct.input k.op k.layout ms ∧
          program.implFor decl context = some k.impl ∧
          Struct.check HairyCairoSpec.Math.Struct.version program decl xs
            (HairyCairoSpec.Math.Struct.answer k.op k.layout ms) ∧
          MathStruct.Realized k.op k.layout ms) :
      Evidence program decl context HairyCairoSpec.Math.Struct.version
  /-- Stack materialization for the exact ordinary input domain. -/
  | store (k : Store.Signature) (selected : Store.Declared program decl k)
      (inhabited : ∃ x, k.ty.Valid x)
      (total : ∀ x, k.ty.Valid x →
        program.implFor decl context = some .storeTemp ∧
        Store.check HairyCairoSpec.Math.Store.version program decl [(k.id,x)] (MathStore.answer k.id x) ∧
        MathStore.Realized k.id x) :
      Evidence program decl context HairyCairoSpec.Math.Store.version
  /-- A linear cursor store at the actual physical references, with
  the nominal type checked again at the unique following use. -/
  | cursorStore {site : Option Site} (b : LocalStore.Bound program site) (q : StoreCursor.Instance)
      (h : StoreCursor.Evidence program decl context b q) :
      Evidence program decl context StoreCursor.version
  /-- The nominal single-field result. Covers both physical arms, without
  interpreting the contents of an error descriptor. -/
  | resultStore (k : StoreResult.Signature) (selected : StoreResult.Declared program decl k)
      (total : ∀ v : MathStoreResult.Physical,
        let x := MathStoreResult.cells v
        program.implFor decl context = some .storeTemp ∧
        StoreResult.check HairyCairoSpec.Math.Store.version program decl [(k.id,x)]
          (MathStore.answer k.id x) ∧ MathStore.Realized k.id x) :
      Evidence program decl context HairyCairoSpec.Math.Store.version
  /-- A literal is a zero-argument, zero-step deferred reference. -/
  | literal (n : Int) (checked : Literal.predict program context decl [] = some (Literal.answer n))
      (execution : ∃ c mem, (Impl.const n).build 1000 [] = some c ∧
        c.Setting (felt252Const n) [] mem LocalWitness.plain [] ∧
        RunIn mem (InRange 0 c.size) 0 LocalWitness.plain LocalWitness.plain ∧
        ¬ InRange 0 c.size LocalWitness.plain.pc ∧
        c.Outcome (felt252Const n) mem LocalWitness.plain LocalWitness.plain 0 []
          (Literal.answer n).branch (Literal.answer n).outputs) :
      Evidence program decl context Literal.version
  /-- Every input of the nominal Boolean operation. -/
  | boolean (k : HairyCairoSpec.Math.Boolean.Op) (n : Nat)
      (selected : Boolean.resolve program decl context = some (k,n))
      (total : ∀ x y, Boolean.check HairyCairoSpec.Math.Boolean.version program decl context
        (MathBoolean.inputs k x y) (MathBoolean.answer k x y) ∧
          Boolean.Realized k (MathBoolean.inputs k x y) (MathBoolean.answer k x y)) :
      Evidence program decl context HairyCairoSpec.Math.Boolean.version
  /-- A raw four-cell witness family. This row grants no settlement. -/
  | rawWord (checked : WordWitness.Certified program decl context) :
      Evidence program decl context HairyCairoSpec.Math.WordWitness.version
  /-- Closed intervals, with the exact token bounds for verification. -/
  | bounded (k : HairyCairoSpec.Math.Bounded.Op) (selected : Bounded.Declared program decl k)
      (inhabited : ∃ z, HairyCairoSpec.Math.Bounded.Admits k z)
      (total : ∀ z, HairyCairoSpec.Math.Bounded.Admits k z → ∀ rc,
        program.implFor decl context = some (Bounded.impl k) ∧
        Bounded.check HairyCairoSpec.Math.Bounded.version program decl context
          (MathBounded.inputs k rc z) (MathBounded.answer k rc z) ∧ Bounded.Realized k z) :
      Evidence program decl context HairyCairoSpec.Math.Bounded.version
  /-- Arithmetic on two independently checked operand types with an
  exact BoundedInt result, including recovery of the original integer. -/
  | arithmetic (s : BoundedArithmetic.Signature)
      (selected : BoundedArithmetic.Declared program decl s)
      (inhabited : ∃ x y, HairyCairoSpec.Math.BoundedArithmetic.Admits s.rule x y)
      (total : ∀ x y, HairyCairoSpec.Math.BoundedArithmetic.Admits s.rule x y →
        let a := MathBoundedArithmetic.answer s.rule.op x y
        program.implFor decl context = some (BoundedArithmetic.impl s.rule.op) ∧
        BoundedArithmetic.check HairyCairoSpec.Math.BoundedArithmetic.version program decl context
          (MathBoundedArithmetic.inputs x y) a ∧
        (∃ z, a.outputs = [[z]] ∧
          MathBoundedArithmetic.integer (HairyCairoSpec.Math.BoundedArithmetic.output s.rule) z =
            HairyCairoSpec.Math.BoundedArithmetic.value s.rule.op x y) ∧
        BoundedArithmetic.Realized s.rule.op x y) :
      Evidence program decl context HairyCairoSpec.Math.BoundedArithmetic.version
  /-- Two unboxed variants or the restricted first-arm result constructor.
  Both selectors have witnesses whenever a match is reported. -/
  | enumeration (s : Enumeration.Spec) (declared : Enumeration.Declared program decl context s)
      (inhabited : ∃ x, s.argument.Valid x)
      (both : ∀ q, s.op = .inspect q → ∀ tag, ∃ v, Enumeration.Ready s tag v)
      (total : ∀ x, s.argument.Valid x → ∃ tag v, Enumeration.Ready s tag v ∧
        HairyCairoSpec.Math.Enumeration.input s.op s.layout tag v = (s.inputId,x) ∧
        Enumeration.check HairyCairoSpec.Math.Enumeration.version program decl context [(s.inputId,x)]
          (HairyCairoSpec.Math.Enumeration.result s.op s.layout tag v) ∧
        Enumeration.Realized context s tag v) :
      Evidence program decl context HairyCairoSpec.Math.Enumeration.version

  /-- Typed whole values, including zero-sized operands. -/
  | structural (s : Structural.Spec) (declared : Structural.Declared program decl s)
      (inhabited : ∃ v, s.ty.Valid v)
      (total : ∀ v, s.ty.Valid v →
        program.implFor decl context = some (Structural.impl s.op) ∧
        Structural.check HairyCairoSpec.Math.Structural.version program decl context [(s.id,v)]
          (HairyCairoSpec.Math.Structural.effect s.op s.id v) ∧ Structural.Realized s.op v) :
      Evidence program decl context HairyCairoSpec.Math.Structural.version

  /-- Exact unsigned narrowing, both branches and the mandatory RC word. -/
  | narrowing {site : Option Site} (b : LocalStore.Bound program site) (row : NarrowSite.Row)
      (k : Downcast.Signature) (l : MathDowncast.Layout) (h : Downcast.Evidence program decl context b row k l) :
      Evidence program decl context HairyCairoSpec.Math.Narrowing.version
  /-- Nominal ContractAddress and ClassHash checks and projections. -/
  | address {site : Option Site} (b : LocalStore.Bound program site)
      (h : Address.Evidence program decl context b) :
      Evidence program decl context HairyCairoSpec.Math.Address.version
  /-- M31 or QM31 arithmetic with reduced input coefficients. -/
  | packed (k : Bool × Qm.Op) (h : PackedArithmetic.Evidence program decl context k) :
      Evidence program decl context PackedArithmetic.version
  /-- One value changes nominal type while retaining its full physical representation. -/
  | representation (k : Reinterpret.Signature) (h : Reinterpret.Evidence program decl context k) :
      Evidence program decl context Reinterpret.version
  /-- Nominal endpoint conversions with whole-interval inclusion or exact unwrapping. -/
  | conversion (s : Cast.Signature) (selected : Cast.Declared program decl s)
      (dispatch : program.implFor decl context = some .passthrough)
      (inhabited : ∃ z, HairyCairoSpec.Math.Cast.Input PRIME s.rule z)
      (total : ∀ z, HairyCairoSpec.Math.Cast.Input PRIME s.rule z →
        Cast.check HairyCairoSpec.Math.Cast.version program decl context (Cast.inputs s z) (Cast.effect s z) ∧
        MathCast.Preserved s.rule z (MathCast.cells s.rule.source z) (MathCast.answer s.rule z) ∧
        MathCast.Realized s.rule z) :
      Evidence program decl context HairyCairoSpec.Math.Cast.version
  /-- Physical representation only, with checked nominal producer slots.
  The claim makes no assertion of heap ownership. -/
  | packet {site : Option Site} (b : LocalStore.Bound program site) (g : Composite.Graph program)
      (q : Composite.Instance) (h : Composite.Evidence (Composite.scope g b) decl context q) :
      Evidence program decl context (Composite.version q.rule)
  /-- A layout rule at this checked statement, with typed derivations of its
  operands and the kernel's own fragment. No producer's value claim is implied. -/
  | sited {site : Option Site} (b : LocalStore.Bound program site) (g : Composite.Graph program)
      (D : Direct.Rule) (named : Sited.rules.lookup decl.generic = some D) (q : Sited.Instance D)
      (h : Sited.Evidence D (Composite.scope g b) decl context q) :
      Evidence program decl context D.version
  /-- A scalar type-level Const and its exact one-cell payload. -/
  | scalarConstant (s : ScalarConstant.Signature) (selected : ScalarConstant.Declared program decl s)
      (dispatch : program.implFor decl context = some (.const s.raw))
      (checked : ScalarConstant.check HairyCairoSpec.Math.ScalarConstant.version program decl context
        [] (MathScalarConstant.answer s.raw))
      (encoded : ScalarConstant.Encoded s (MathScalarConstant.answer s.raw))
      (execution : ScalarConstant.Realized s.raw) :
      Evidence program decl context PairConstant.familyVersion
  /-- A nominal u256 Const or its NonZero wrapper and both ordered cells. -/
  | pairConstant (s : PairConstant.Signature) (selected : PairConstant.Declared program decl s)
      (dispatch : program.implFor decl context = some (.constCells [s.lo, s.hi]))
      (checked : PairConstant.check HairyCairoSpec.Math.PairConstant.version program decl context
        [] (MathPairConstant.answer s.lo s.hi))
      (encoded : MathPairConstant.Encoded s.inner.isSome s.lo s.hi (MathPairConstant.answer s.lo s.hi))
      (execution : MathPairConstant.Realized s.lo s.hi) :
      Evidence program decl context PairConstant.familyVersion
  /-- A receipt-free layout family. The family's meaning is proved once
  over all layouts; this row only evaluated its decidable admission. -/
  | family (F : Layout.Family) (l : F.L) (admits : F.Admits program decl context l)
      (meaning : F.Meaning program decl context l) :
      Evidence program decl context (F.version decl)

private theorem integer_total {k : Integer.Primitive} (selected : Integer.resolve p d ctx = some k)
    (xs : List Sierra.Value) (dom : Integer.Domain k xs) (placed : Integer.Placed k xs) :
    ∃ a, Integer.check k.rules p d ctx xs a ∧ Integer.Realized k xs a := by
  obtain ⟨e, he⟩ := Integer.total dom
  have checked : Integer.check k.rules p d ctx xs e.answer := by
    unfold Integer.check
    rw [decide_eq_true_iff]
    simp [Integer.expected, selected, Integer.predict, he]
  exact ⟨_, checked, Integer.check_realized checked selected placed⟩

private def integer (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Integer.resolve p d ctx with
  | some (.immediate op n) =>
    if legal : op = .div → MathField.constant n ≠ 0 then
      some ⟨_, .integer _ h ⟨[[0]], .immediate legal, by intro he; contradiction⟩ (integer_total h)⟩
    else none
  | some k =>
    if hk : k ∈ Integer.inventory then
      some ⟨_, .integer k h (Integer.frame_inhabited hk) (integer_total h)⟩
    else none
  | none => none

private def product (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Struct.resolve p d with
  | none => none
  | some k =>
    let hd := Struct.resolve_iff.mp h
    some ⟨_, .product k hd (Struct.inhabited k) (fun _ ids typed => Struct.total ctx hd ids typed)⟩

private def cursorStore (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (receipt : Option (LocalStore.Bound p site)) :
    Option {v // Evidence p d ctx v} := do
  let b ← receipt
  let q ← StoreCursor.resolve p d ctx b
  return ⟨_, .cursorStore b q.val (StoreCursor.complete q.property)⟩

private def store (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Store.resolve p d with
  | none =>
    match hs : StoreResult.resolve p d with
    | none => none
    | some k =>
      let hd := StoreResult.resolve_iff.mp hs
      some ⟨_, .resultStore k hd (StoreResult.complete ctx hd)⟩
  | some k =>
    let hd := Store.resolve_iff.mp h
    some ⟨_, .store k hd (Store.inhabited k) (fun _ valid => Store.complete ctx hd valid)⟩

private def fieldArray (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Array.resolve p d with
  | none => none
  | some k => some ⟨_,.fieldArray k (Array.certified ctx (Array.resolve_iff.mp h))⟩

private def literal (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Literal.predict p ctx d [] with
  | none => none
  | some a => some ⟨_, by
    obtain ⟨_, _, _, n, _, _, _, _, rfl⟩ := Literal.binding h
    exact .literal n h (Literal.realized n)⟩

private def boolean (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Boolean.resolve p d ctx with
  | none => none
  | some (k,n) => some ⟨_, .boolean k n h (by
    obtain ⟨rfl, nominal, sig⟩ := Boolean.resolve_iff.mp h
    exact Boolean.complete ctx nominal sig)⟩

private def rawWord (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : WordWitness.resolve p d ctx with
  | none => none
  | some _ => some ⟨_, .rawWord (WordWitness.complete ctx (WordWitness.resolve_iff.mp h))⟩

private def bounded (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Bounded.resolve p d ctx with
  | none => none
  | some k =>
    let hd := Bounded.resolve_iff.mp h
    some ⟨_, .bounded k hd ⟨k.lo, Int.le_refl _, hd.2.2.1.2.1⟩
      (fun _ hz => Bounded.complete ctx hd hz)⟩

private def arithmetic (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : BoundedArithmetic.resolve p d ctx with
  | none => none
  | some s =>
    let hd := BoundedArithmetic.resolve_iff.mp h
    let legal := hd.2.2.2.1
    some ⟨_, .arithmetic s hd
      ⟨s.rule.left.lo, s.rule.right.lo,
        ⟨Int.le_refl _, legal.1.2.1⟩, ⟨Int.le_refl _, legal.2.1.2.1⟩⟩
      (fun _ _ inside => by
        obtain ⟨selected, checked, _, decoded, executed⟩ := BoundedArithmetic.complete ctx hd inside
        exact ⟨selected, checked, decoded, executed⟩)⟩

private def enumeration (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Enumeration.resolve p d ctx with
  | none => none
  | some s =>
    let hd := Enumeration.resolve_iff.mp h
    some ⟨_, .enumeration s hd (Enumeration.inhabited s) (fun _ => Enumeration.both hd)
      (Enumeration.complete hd)⟩

private def structural (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Structural.resolve p d ctx with
  | none => none
  | some s =>
    let hd := Structural.resolve_iff.mp h
    some ⟨_, .structural s hd (Structural.inhabited s) (fun _ => Structural.complete ctx hd)⟩

private def narrowing (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (receipt : Option (LocalStore.Bound p site)) :
    Option {v // Evidence p d ctx v} := do
  let b ← receipt
  let q ← Downcast.resolve b d ctx
  return ⟨_, .narrowing b _ _ _ q.property⟩

private def address (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (receipt : Option (LocalStore.Bound p site)) :
    Option {v // Evidence p d ctx v} := do
  let b ← receipt
  let q ← Address.resolve b d ctx
  return ⟨_, .address b q.down⟩

private def conversion (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : Cast.resolve p d ctx with
  | none => none
  | some s =>
    let hd := Cast.resolve_iff.mp h
    some ⟨_, .conversion s hd (Cast.selected ctx hd) (HairyCairoSpec.Math.Cast.inhabited hd.2.2.2.2.1)
      (fun _ inside => by
        obtain ⟨_, checked, preserved, _, run⟩ := Cast.complete ctx hd inside
        exact ⟨checked, preserved, run⟩)⟩

private def scalarConstant (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : ScalarConstant.resolve p d ctx with
  | none => none
  | some s =>
    let hd := ScalarConstant.resolve_iff.mp h
    some ⟨_, by
      obtain ⟨chosen, checked, encoded, _, executed⟩ := ScalarConstant.complete ctx hd
      exact .scalarConstant s hd chosen checked encoded executed⟩

private def pairConstant (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  match h : PairConstant.resolve p d ctx with
  | none => none
  | some s =>
    let hd := PairConstant.resolve_iff.mp h
    some ⟨_, by
      obtain ⟨chosen, checked, encoded, _, executed⟩ := PairConstant.complete ctx hd
      exact .pairConstant s hd chosen checked encoded executed⟩

private def jump (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (position : Option Jump.Edge) :
    Option {v // Evidence p d ctx v} := do
  let pos ← position
  if h : Jump.Located d ctx pos then some ⟨_,.jump pos (Jump.complete p h)⟩ else none

private def tracking (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (site : Option Site)
    (op : HairyCairoSpec.Math.Tracking.Op) : Option {v // Evidence p d ctx v} := do
  let s ← site
  if h : Tracking.Admitted d ctx op ∧ Tracking.Located p s op then
    some ⟨_, .tracking op s h.2 (Tracking.complete p h.1)⟩
  else none

private def frame (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (site : Option Site) :
    Option {v // Evidence p d ctx v} := do
  let s ← site
  let u ← Frame.resolve p d ctx s
  return ⟨_, .frame s u.val (Frame.complete u.property)⟩

private def localStore (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (receipt : Option (LocalStore.Bound p site)) :
    Option {v // Evidence p d ctx v} := do
  let b ← receipt
  if let some q := LocalStore.resolve p d ctx b then
    return ⟨_, .initialized b q.val (LocalStore.complete q.property.1 q.property.2)⟩
  let q ← LocalBox.resolve p d ctx b
  return ⟨_, .initializedBox b q.val (LocalBox.complete q.property.1 q.property.2)⟩

private def redeposit (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (funded : Option (Redeposit.Bound p site)) :
    Option {v // Evidence p d ctx v} := do
  let b ← funded
  let q ← Redeposit.resolve p d ctx b
  return ⟨_, .credit b q.val (Redeposit.complete q.property)⟩

private def gasRead (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (funded : Option (Redeposit.Bound p site)) :
    Option {v // Evidence p d ctx v} := do
  let b ← funded
  let q ← GasRead.resolve p d ctx b
  return ⟨_, .gasObservation b q.val (GasRead.complete q.property)⟩

private def packet (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (receipt : Option (LocalStore.Bound p site)) (g : Composite.Graph p) :
    Option {v // Evidence p d ctx v} := do
  let b ← receipt
  let q ← Composite.resolve p d ctx b g
  return ⟨_, .packet b g q.val (Composite.complete q.property)⟩

private def sited (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    {site : Option Site} (receipt : Option (LocalStore.Bound p site)) (g : Composite.Graph p) :
    Option {v // Evidence p d ctx v} := do
  let b ← receipt
  match h : Sited.rules.lookup d.generic with
  | none => none
  | some D =>
    let q ← Sited.resolve D p d ctx b g
    return ⟨_, .sited b g D h q.val (Sited.complete q.property)⟩

private def representation (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} := do
  match h : Reinterpret.resolve p d with
  | none => none
  | some k =>
    if dispatch : p.implFor d ctx = some .passthrough then
      return ⟨_, .representation k (Reinterpret.complete h dispatch)⟩
    else none

private def independent (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  if h : Align.Admitted d ctx then some ⟨_, .align (Align.complete p h)⟩ else
  fieldArray p d ctx <|> product p d ctx <|> store p d ctx <|> structural p d ctx <|> enumeration p d ctx <|>
    integer p d ctx <|> literal p d ctx <|> boolean p d ctx <|> rawWord p d ctx <|>
    bounded p d ctx <|>
    arithmetic p d ctx <|> conversion p d ctx <|> scalarConstant p d ctx <|> pairConstant p d ctx <|>
    representation p d ctx <|>
    (PackedArithmetic.certify p d ctx).map fun k => ⟨_, .packed k.val k.property⟩

/-- Every generic layout family, in order of preference. -/
def families : List Layout.Family :=
  [Dispatch.family, Trim.family, Withdraw.family, MulVerify.family, MulWitness.family,
    ArrayRead.family, ArrayBuild.family, Box.family, ArraySpan.family, Interval.family,
    Division.family, WordPair.family, CurvePoint.family, Token.family, StorageKey.family, Reserve.family, SnapshotMatch.family,
    BuiltinRecord.family, DictAccess.family, BoxedMatch.family, Accumulator.family,
    CircuitData.family, Coefficients.family, HostRequest.family, WideDivision.family, BlakeRound.family,
    ByteOrder.family, PricedGas.family, ProgramPointer.family, SyscallRecord.family, CircuitRun.family,
    CurveRoot.family, ModularInverse.family, DictSquash.family, HostReply.family, Unwrap.family]

private def layoutFrom (w : Layout.Withhold) (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    List Layout.Family → Option {v // Evidence p d ctx v}
  | [] => none
  | F :: rest =>
    Layout.gate w F.key ((Layout.resolve F p d ctx).map fun l =>
      ⟨_, .family F l.val l.property (Layout.complete l.property)⟩) <|> layoutFrom w p d ctx rest

/-- Receipt-free family route. -/
private def layout (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) : Option {v // Evidence p d ctx v} :=
  layoutFrom {} p d ctx families

private def independentWith (w : Layout.Withhold) (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {v // Evidence p d ctx v} :=
  if h : Align.Admitted d ctx then some ⟨_, .align (Align.complete p h)⟩ else
  Layout.gate w "fieldArray" (fieldArray p d ctx) <|> Layout.gate w "product" (product p d ctx) <|>
    Layout.gate w "store" (store p d ctx) <|> Layout.gate w "structural" (structural p d ctx) <|>
    Layout.gate w "enumeration" (enumeration p d ctx) <|>
    Layout.gate w "integer" (integer p d ctx) <|> Layout.gate w "literal" (literal p d ctx) <|>
    Layout.gate w "boolean" (boolean p d ctx) <|> Layout.gate w "rawWord" (rawWord p d ctx) <|>
    Layout.gate w "bounded" (bounded p d ctx) <|>
    Layout.gate w "arithmetic" (arithmetic p d ctx) <|> Layout.gate w "conversion" (conversion p d ctx) <|>
    Layout.gate w "scalarConstant" (scalarConstant p d ctx) <|>
    Layout.gate w "pairConstant" (pairConstant p d ctx) <|>
    Layout.gate w "representation" (representation p d ctx) <|>
    Layout.gate w "packed" ((PackedArithmetic.certify p d ctx).map fun k => ⟨_, .packed k.val k.property⟩)

/-- Select by exact declaration and statement context, with no default
rule for unknown specializations or an alias of a supported builder. -/
def classify (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    (position : Option Jump.Edge := none) (site : Option Site := none)
    (receipt : Option (LocalStore.Bound p site) := none)
    (funded : Option (Redeposit.Bound p site) := none)
    (g : Composite.Graph p := Composite.graph p) :
    Option {v // Evidence p d ctx v} :=
  if d.generic = "jump" then jump p d ctx position else
  if let some op := Tracking.ofName d.generic then tracking p d ctx site op else
  if d.generic = "alloc_local" ∨ d.generic = "finalize_locals" then frame p d ctx site else
  if d.generic = "store_local" then
    localStore p d ctx receipt <|> sited p d ctx receipt g else
  if d.generic = "redeposit_gas" then redeposit p d ctx funded else
  if StoreCursor.applies p d then cursorStore p d ctx receipt else
  if d.generic = "get_available_gas" ∨ d.generic = "get_unspent_gas" then gasRead p d ctx funded else
  if d.generic = "downcast" then narrowing p d ctx receipt <|> sited p d ctx receipt g else
  if (Address.family d.generic).isSome then
    address p d ctx receipt <|> sited p d ctx receipt g else
  independent p d ctx <|> layout p d ctx <|> packet p d ctx receipt g

/-- Generic names that `classify` routes before the independent rules. -/
def routed (p : V1.Sierra) (d : V1.Decl) : Bool :=
  d.generic == "jump" || (Tracking.ofName d.generic).isSome ||
    d.generic == "alloc_local" || d.generic == "finalize_locals" || d.generic == "store_local" ||
    d.generic == "redeposit_gas" || StoreCursor.applies p d ||
    d.generic == "get_available_gas" || d.generic == "get_unspent_gas" ||
    d.generic == "downcast" || (Address.family d.generic).isSome

/-- The classifier with named rules or families withheld, for held-out
tests only. Routed names are unaffected. See `classify_eq`. -/
def classifyWith (w : Layout.Withhold) (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx)
    (position : Option Jump.Edge := none) (site : Option Site := none)
    (receipt : Option (LocalStore.Bound p site) := none)
    (funded : Option (Redeposit.Bound p site) := none)
    (g : Composite.Graph p := Composite.graph p) :
    Option {v // Evidence p d ctx v} :=
  if routed p d then classify p d ctx position site receipt funded g else
  independentWith w p d ctx <|> layoutFrom w p d ctx families <|> packet p d ctx receipt g

/-- The production classifier is the empty withholding. -/
theorem classify_eq (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (position : Option Jump.Edge)
    (site : Option Site) (receipt : Option (LocalStore.Bound p site))
    (funded : Option (Redeposit.Bound p site)) (g : Composite.Graph p) :
    classify p d ctx position site receipt funded g =
      classifyWith {} p d ctx position site receipt funded g := by
  unfold classifyWith
  split
  · rfl
  · next h =>
    simp only [routed, Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_ne_none, ne_eq,
      not_or] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨j,t⟩,a⟩,f⟩,s⟩,r⟩,c⟩,ga⟩,gu⟩,dc⟩,ad⟩ := h
    have t' : Tracking.ofName d.generic = none := by simpa using t
    have c' : StoreCursor.applies p d = false := by simpa using c
    have ad' : (Address.family d.generic).isSome = false := by simpa using ad
    simp only [classify, j, t', a, f, s, r, c', ga, gu, dc, ad', or_self, Bool.false_eq_true,
      ↓reduceIte]
    rfl

/-- Keep the original position and libfunc ID, including unsupported invocations. -/
inductive Row where
  /-- No primitive occurs at a return. -/
  | returned
  /-- No declaration at the referenced position. -/
  | invalid
  /-- A missing rules version is an uncovered specialization. -/
  | invoked (id : Nat) (generic : String) (rules : Option String)

private def atIndex (p : V1.Sierra) (c : V1.Casm) (t : Cert) (m : Meta)
    (receipt : Option (LocalStore.Checked p c t m)) (pricing : Option (Redeposit.Pricing p m))
    (i : Nat) (g : Composite.Graph p := Composite.graph p) : Row :=
  match p.stmts[i]? with
  | some (.ret _) => .returned
  | some (.invoke lf args brs) =>
    match p.libfuncs.lookup lf with
    | none => .invalid
    | some d => .invoked lf d.generic
        ((classify p d (implCtx m c t i) (Jump.edge p t i args brs)
          (some ⟨c, t, i, args, brs⟩)
          (receipt.map fun h => ⟨⟨c, t, i, args, brs⟩, rfl, m, h⟩)
          (receipt.bind fun h => pricing.map fun paid =>
            ⟨⟨⟨c,t,i,args,brs⟩, rfl, m, h⟩,paid⟩) g).map Subtype.val)
  | none => .invalid

/-- Report every statement, including untaken branches. Without a
complete kernel receipt local stores, cursor stores, gas reads, refunds
and the expanded packet proofs are ineligible.
Gas reads and refunds also require a solver receipt. -/
def rows (p : V1.Sierra) (c : V1.Casm) (t : Cert) (m : Meta)
    (receipt : Option (LocalStore.Checked p c t m) := none)
    (pricing : Option (Redeposit.Pricing p m) := none) : List Row :=
  let g := Composite.graph p
  (List.range p.stmts.size).map fun i => atIndex p c t m receipt pricing i g

variable {p : V1.Sierra} {c : V1.Casm} {t : Cert} {m : Meta} {i : Nat}
variable {receipt : Option (LocalStore.Checked p c t m)} {pricing : Option (Redeposit.Pricing p m)}

theorem length : (rows p c t m receipt pricing).length = p.stmts.size := by simp [rows]

private theorem row_at (hi : i < p.stmts.size) :
    (rows p c t m receipt pricing)[i]? = some (atIndex p c t m receipt pricing i) := by
  simp [rows, hi]

/-- A published rules version proves support for the exact invocation at
this index, under the builder's own metadata, code and certificate context. -/
theorem supported {lf : Nat} {name rules : String}
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf name (some rules))) :
    ∃ args brs d, p.stmts[i]? = some (.invoke lf args brs) ∧
      p.libfuncs.lookup lf = some d ∧ d.generic = name ∧ Evidence p d (implCtx m c t i) rules := by
  have hi := List.getElem?_eq_some_iff.mp h |>.choose
  rw [length] at hi
  rw [row_at hi] at h
  simp only [Option.some.injEq, atIndex] at h
  split at h <;> try contradiction
  next id args brs step =>
    split at h <;> try contradiction
    next d decl =>
      obtain ⟨rfl, rfl, ver⟩ := Row.invoked.inj h
      obtain ⟨proof, _, rfl⟩ := Option.map_eq_some_iff.mp ver
      exact ⟨args, brs, d, step, decl, rfl, proof.property⟩

/-- Every jump report recovers the actual Sierra target index, the word
addresses in the certificate and the exact signed kernel displacement. -/
theorem jump_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic = "jump")
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    rules = HairyCairoSpec.Math.Jump.version ∧
    ∃ pos, Jump.Evidence p d (implCtx m c t i) pos ∧ pos.displacement = jumpOffset t i brs ∧
      pos.pc = pcOfCert t i ∧ pos.next = pcOfCert t (i+1) ∧ args = [] ∧
      ∃ j, brs = [⟨some j,[]⟩] ∧ j < p.stmts.size ∧ pos.target = pcOfCert t j := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and,
    classify, ite_eq_left name] at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨pos, edge, found⟩ := Option.bind_eq_some_iff.mp hv
  split at found <;> try contradiction
  next ok =>
    cases found
    exact ⟨rfl, pos, Jump.complete p ok, Jump.displacement_eq edge⟩

/-- Tracking evidence recovers the actual zero-width fallthrough and AP
marker at this statement, even if other statements share its PC. -/
theorem tracking_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    {op : HairyCairoSpec.Math.Tracking.Op}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic = op.name)
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    rules = HairyCairoSpec.Math.Tracking.version ∧
    Tracking.Evidence p d (implCtx m c t i) op ∧ Tracking.Located p ⟨c, t, i, args, brs⟩ op := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have notJump : d.generic ≠ "jump" := by rw [name]; cases op <;> decide
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and, classify,
    notJump, (Tracking.identify _ op).mpr name, tracking, Option.bind_eq_bind, Option.bind_some, ↓reduceIte] at h
  split at h <;> try contradiction
  next ok =>
    cases h
    exact ⟨rfl, Tracking.complete p ok.1, ok.2⟩

/-- Recover the whole checked prefix from any one covered row in it. -/
theorem frame_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic = "alloc_local" ∨ d.generic = "finalize_locals")
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    rules = HairyCairoSpec.Math.Frame.version ∧
      ∃ u, Frame.Evidence p d (implCtx m c t i) ⟨c, t, i, args, brs⟩ u := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have notJump : d.generic ≠ "jump" := by rcases name with a|b <;> simp [*]
  have notTracking : Tracking.ofName d.generic = none := by
    rcases name with a|b <;> simp only [*] <;> decide
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and, classify,
    notJump, notTracking, name, frame, Option.bind_eq_bind, Option.bind_some, ↓reduceIte] at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨u, _, eq⟩ := Option.bind_eq_some_iff.mp hv
  cases eq
  exact ⟨rfl, u.val, Frame.complete u.property⟩

private theorem orElse_cases {α : Type} {x y : Option α} {v : α} (h : (x <|> y) = some v) :
    x = some v ∨ y = some v := by
  cases x with
  | none => exact .inr h
  | some _ => exact .inl h

/-- What a site rule leaves behind at a statement: the complete receipt, the
layout rule's meaning with a typed derivation of every operand, and the
kernel's own fragment refining the relation there. -/
def SitedAt (D : Direct.Rule) (p : V1.Sierra) (c : V1.Casm) (t : Cert) (m : Meta)
    (receipt : Option (LocalStore.Checked p c t m)) (i : Nat) (args : List Nat) (brs : List SBranch)
    (d : V1.Decl) : Prop :=
  ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    let u : Composite.Scope p := ⟨Composite.graph p,⟨c,t,i,args,brs⟩,m,checked.val⟩
    ∃ q, Sited.Evidence D u d (implCtx m c t i) q ∧
      compAt p c t m checked.val.envs i = some q.compiled

private theorem sited_at {args : List Nat} {brs : List SBranch} {checked : LocalStore.Checked p c t m}
    {D : Direct.Rule} (named : Sited.rules.lookup d.generic = some D)
    {v : {v // Evidence p d (implCtx m c t i) v}}
    (h : sited p d (implCtx m c t i) (site := some ⟨c,t,i,args,brs⟩)
      (some ⟨⟨c,t,i,args,brs⟩,rfl,m,checked⟩) (Composite.graph p) = some v) :
    v.val = D.version ∧ SitedAt D p c t m (some checked) i args brs d := by
  simp only [sited, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · cases h
  next E found =>
    cases Option.some.inj (found.symm.trans named)
    obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ev := Sited.complete q.property
    exact ⟨rfl, checked, rfl, q.val, ev, Sited.placed ev⟩

/-- A covered store always recovers the complete report and the kernel
fragment from this exact invocation, with no unchecked fallback. -/
theorem local_store_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic = "store_local")
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    (rules = HairyCairoSpec.Math.LocalStore.version ∧
    ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    let b : LocalStore.Bound p (some ⟨c,t,i,args,brs⟩) := ⟨⟨c,t,i,args,brs⟩, rfl, m, checked⟩
    (∃ q, LocalStore.Evidence p d (implCtx m c t i) b q ∧
      compAt p c t m checked.val.envs i = some (MathLocalStore.fragment q.access)) ∨
    (∃ q, LocalBox.Evidence p d (implCtx m c t i) b q ∧
      compAt p c t m checked.val.envs i = some (MathLocalBox.fragment q.access) ∧
      compAt p c t m checked.val.envs q.source.producer = some (LocalBox.deferred q.access))) ∨
    (rules = LocalCells.version ∧ SitedAt LocalCells.rule p c t m receipt i args brs d) := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have notJump : d.generic ≠ "jump" := by rw [name]; decide
  have notFrame : ¬ (d.generic = "alloc_local" ∨ d.generic = "finalize_locals") := by
    rw [name]; decide
  have notTracking : Tracking.ofName d.generic = none := by rw [name]; decide
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and, classify,
    notJump, notTracking, notFrame, ite_eq_left name, ↓reduceIte] at h
  cases receipt with
  | none => contradiction
  | some checked =>
    simp only [Option.map_some] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases orElse_cases hv with hv | hv
    · refine .inl ?_
      simp only [localStore, Option.bind_eq_bind, Option.bind_some] at hv
      split at hv
      next q _ =>
        cases hv
        exact ⟨rfl, checked, rfl, .inl ⟨q.val, LocalStore.complete q.property.1 q.property.2,
          LocalStore.compiled q.property.1 q.property.2 inv decl⟩⟩
      next =>
        obtain ⟨q, _, eq⟩ := Option.bind_eq_some_iff.mp hv
        cases eq
        obtain ⟨_,_,_,_,_,_,_,_,_,_,opened⟩ := LocalBox.guarantees q.property.1
        exact ⟨rfl, checked, rfl, .inr ⟨q.val, LocalBox.complete q.property.1 q.property.2,
          LocalBox.compiled q.property.1 q.property.2 inv decl, opened⟩⟩
    · exact .inr (sited_at (by rw [name]; rfl) hv)

/-- Recover a complete verifier receipt, the actual meter solution, source meaning,
and kernel fragment at this statement. Neither receipt can be omitted. -/
theorem redeposit_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic = "redeposit_gas")
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    rules = HairyCairoSpec.Math.Redeposit.version ∧
    ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    ∃ paid : Redeposit.Pricing p m, pricing = some paid ∧
    let b : Redeposit.Bound p (some ⟨c,t,i,args,brs⟩) := ⟨⟨⟨c,t,i,args,brs⟩,rfl,m,checked⟩,paid⟩
    ∃ q, Redeposit.Evidence p d (implCtx m c t i) b q ∧
      compAt p c t m checked.val.envs i = some (MathRedeposit.fragment q.cell q.amount) ∧
      strictMeaning p m i = some (.invoke (fun _ => Sierra.redepositGas q.amount)
        [q.input] [(i+1,[q.result])]) := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have notJump : d.generic ≠ "jump" := by rw [name]; decide
  have notFrame : ¬ (d.generic = "alloc_local" ∨ d.generic = "finalize_locals") := by
    rw [name]; decide
  have notTracking : Tracking.ofName d.generic = none := by rw [name]; decide
  have notStore : d.generic ≠ "store_local" := by rw [name]; decide
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and, classify,
    notJump, notTracking, notFrame, notStore, ite_eq_left name, redeposit, ↓reduceIte] at h
  cases receipt with
  | none => contradiction
  | some checked =>
    cases pricing with
    | none => contradiction
    | some paid =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨q, _, eq⟩ := Option.bind_eq_some_iff.mp hv
      cases eq
      exact ⟨rfl,checked,rfl,paid,rfl,q.val,Redeposit.complete q.property,
        Redeposit.compiled (s := ⟨c,t,i,args,brs⟩) (r := checked.val) (md := m)
          q.property.2.1 inv decl,
        Redeposit.source (s := ⟨c,t,i,args,brs⟩) (r := checked.val) (md := m)
          q.property.2.1 q.property.2.2 inv decl⟩

/-- A cursor specialization has no unchecked store fallback. Recover the
kernel's actual fragment, the complete receipt and the verified use path. -/
theorem cursor_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (cursor : StoreCursor.applies p d)
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    rules = StoreCursor.version ∧
    ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    let b : LocalStore.Bound p (some ⟨c,t,i,args,brs⟩) := ⟨⟨c,t,i,args,brs⟩, rfl, m, checked⟩
    ∃ q, StoreCursor.Evidence p d (implCtx m c t i) b q ∧
      compAt p c t m checked.val.envs i = some (MathStoreCursor.fragment q.access) := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have name : d.generic = "store_temp" := by
    have h := cursor
    simp only [StoreCursor.applies, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have notJump : d.generic ≠ "jump" := by rw [name]; decide
  have notRefund : d.generic ≠ "redeposit_gas" := by rw [name]; decide
  have notLocal : d.generic ≠ "store_local" := by rw [name]; decide
  have notFrame : ¬ (d.generic = "alloc_local" ∨ d.generic = "finalize_locals") := by
    rw [name]; decide
  have notTracking : Tracking.ofName d.generic = none := by rw [name]; decide
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and, classify,
    notJump, notTracking, notFrame, notLocal, notRefund, cursor, cursorStore, ↓reduceIte] at h
  cases receipt with
  | none => contradiction
  | some checked =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q, _, eq⟩ := Option.bind_eq_some_iff.mp hv
    cases eq
    exact ⟨rfl, checked, rfl, q.val, StoreCursor.complete q.property,
      StoreCursor.compiled (s := ⟨c,t,i,args,brs⟩) (md := m) (r := checked.val)
        (q := q.val) q.property.2.2.1 inv decl⟩

/-- Both gas observations require the actual solver and replay receipts.
The theorem recovers the selected rule and checked operands at the site. -/
theorem gas_read_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic = "get_available_gas" ∨ d.generic = "get_unspent_gas")
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    rules = HairyCairoSpec.Math.GasRead.version ∧
    ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    ∃ paid : Redeposit.Pricing p m, pricing = some paid ∧
    let b : Redeposit.Bound p (some ⟨c,t,i,args,brs⟩) := ⟨⟨⟨c,t,i,args,brs⟩,rfl,m,checked⟩,paid⟩
    ∃ q, GasRead.Evidence p d (implCtx m c t i) b q ∧
      compAt p c t m checked.val.envs i = some (MathGasRead.fragment q.cell q.op) ∧
      strictMeaning p m i = some (.invoke (fun _ => MathGasRead.sem q.op)
        [q.input] [(i+1,[q.token,q.value])]) := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have exclusions : d.generic ≠ "jump" ∧ Tracking.ofName d.generic = none ∧
      ¬ (d.generic = "alloc_local" ∨ d.generic = "finalize_locals") ∧
      d.generic ≠ "store_local" ∧ d.generic ≠ "redeposit_gas" ∧ d.generic ≠ "store_temp" := by
    rcases name with n | n <;> rw [n] <;> decide
  obtain ⟨jump,tracking,frame,store,refund,temp⟩ := exclusions
  have notCursor : StoreCursor.applies p d = false := by
    simp [StoreCursor.applies,temp]
  rw [row_at hi] at h
  simp only [atIndex,inv,decl,Option.some.injEq,Row.invoked.injEq,true_and,classify,
    jump,tracking,frame,store,refund,notCursor,ite_eq_left name,gasRead,↓reduceIte] at h
  cases receipt with
  | none => contradiction
  | some checked =>
    cases pricing with
    | none => contradiction
    | some paid =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some] at h
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨q,_,eq⟩ := Option.bind_eq_some_iff.mp hv
      cases eq
      exact ⟨rfl,checked,rfl,paid,rfl,q.val,GasRead.complete q.property,
        GasRead.compiled (s := ⟨c,t,i,args,brs⟩) (r := checked.val) (md := m)
          q.property.2.1 inv decl,
        GasRead.source (s := ⟨c,t,i,args,brs⟩) (r := checked.val) (md := m)
          q.property.2.1 q.property.2.2 inv decl⟩

private theorem orElse_some {α : Type} {a b : Option α} {v : α} (h : (a <|> b) = some v) :
    a = some v ∨ b = some v := by
  cases a with
  | none => exact .inr h
  | some _ => exact .inl h

private theorem gate_some {α : Type} {w : Layout.Withhold} {name : String} {x : Option α} {v : α}
    (h : Layout.gate w name x = some v) : x = some v := by
  unfold Layout.gate at h
  split at h
  · cases h
  · exact h

/-- A family row names the family that admitted the declaration and its version. -/
theorem layoutFrom_sound {w : Layout.Withhold} {ctx : ImplCtx} {fs : List Layout.Family}
    {v : {v // Evidence p d ctx v}} (h : layoutFrom w p d ctx fs = some v) :
    ∃ F ∈ fs, ∃ l, F.Admits p d ctx l ∧ v.val = F.version d := by
  induction fs with
  | nil => cases h
  | cons F rest ih =>
    rcases orElse_some h with hg | hr
    · obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.mp (gate_some hg)
      exact ⟨F, .head _, l.val, l.property, rfl⟩
    · obtain ⟨G, mem, l, ad, e⟩ := ih hr
      exact ⟨G, .tail _ mem, l, ad, e⟩

/-! ## Evidence strength

A version string says which kind of evidence stands behind a row. The
receipt-bound versions below are reported only by rules that hold a checked
kernel receipt, and no declaration-only rule or layout family reports one. -/

/-- Versions whose rows rest on the complete kernel receipt of this program. -/
def receiptBound : List String :=
  [HairyCairoSpec.Math.LocalStore.version, HairyCairoSpec.Math.Redeposit.version,
    HairyCairoSpec.Math.GasRead.version, StoreCursor.version,
    HairyCairoSpec.Math.Narrowing.version, HairyCairoSpec.Math.Address.version] ++
    Composite.versions ++ Sited.versions

/-- The primitive inventory reports three declaration-only versions. -/
private theorem primitive_free (k : Integer.Primitive) : k.rules ∉ receiptBound := by
  unfold Integer.Primitive.rules
  split <;> first | decide | (split <;> decide)

/-- No layout family can report a receipt-bound version, on any declaration. -/
theorem families_free : ∀ F ∈ families, ∀ d, F.version d ∉ receiptBound := by
  intro F mem d
  simp only [families, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact (by decide : Dispatch.version ∉ receiptBound)
  · exact (by decide : Trim.version ∉ receiptBound)
  · exact (by decide : Withdraw.version ∉ receiptBound)
  · exact (by decide : MulVerify.version ∉ receiptBound)
  · exact (by decide : MulWitness.version ∉ receiptBound)
  · exact (by decide : ArrayRead.version ∉ receiptBound)
  · exact (by decide : ArrayBuild.version ∉ receiptBound)
  · exact (by decide : Box.version ∉ receiptBound)
  · exact (by decide : ArraySpan.version ∉ receiptBound)
  · exact (by decide : Interval.version ∉ receiptBound)
  · exact (by decide : Division.version ∉ receiptBound)
  · exact (by decide : WordPair.version ∉ receiptBound)
  · exact (by decide : CurvePoint.version ∉ receiptBound)
  · exact (by decide : Token.version ∉ receiptBound)
  · exact (by decide : StorageKey.version ∉ receiptBound)
  · exact (by decide : Reserve.version ∉ receiptBound)
  · exact (by decide : SnapshotMatch.version ∉ receiptBound)
  · exact (by decide : BuiltinRecord.version ∉ receiptBound)
  · exact (by decide : DictAccess.version ∉ receiptBound)
  · exact (by decide : BoxedMatch.version ∉ receiptBound)
  · exact (by decide : Accumulator.version ∉ receiptBound)
  · exact (by decide : CircuitData.version ∉ receiptBound)
  · exact (by decide : Coefficients.version ∉ receiptBound)
  · exact (by decide : HostRequest.version ∉ receiptBound)
  · exact (by decide : WideDivision.version ∉ receiptBound)
  · exact (by decide : BlakeRound.version ∉ receiptBound)
  · exact (by decide : ByteOrder.version ∉ receiptBound)
  · exact (by decide : PricedGas.version ∉ receiptBound)
  · exact (by decide : ProgramPointer.version ∉ receiptBound)
  · exact (by decide : SyscallRecord.version ∉ receiptBound)
  · exact (by decide : CircuitRun.version ∉ receiptBound)
  · exact (by decide : CurveRoot.version ∉ receiptBound)
  · exact (by decide : ModularInverse.version ∉ receiptBound)
  · exact (by decide : DictSquash.version ∉ receiptBound)
  · exact (by decide : HostReply.version ∉ receiptBound)
  · exact (by decide : Unwrap.version ∉ receiptBound)

private theorem layout_free {ctx : ImplCtx} {v : {v // Evidence p d ctx v}}
    (h : layout p d ctx = some v) : v.val ∉ receiptBound := by
  obtain ⟨F, mem, _, _, e⟩ := layoutFrom_sound h
  rw [e]
  exact families_free F mem d

/-- Every declaration-only rule reports a receipt-free version. -/
private theorem independent_free {ctx : ImplCtx} {v : {v // Evidence p d ctx v}}
    (h : independent p d ctx = some v) : v.val ∉ receiptBound := by
  unfold independent at h
  split at h
  · cases h; dsimp only; decide
  rcases orElse_some h with h | h
  · unfold fieldArray at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold product at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold store at h
    split at h
    · split at h <;> cases h
      dsimp only; decide
    · cases h; dsimp only; decide
  rcases orElse_some h with h | h
  · unfold structural at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold enumeration at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold integer at h
    split at h
    · split at h <;> cases h
      dsimp only [Integer.Primitive.rules]; decide
    · split at h <;> cases h
      exact primitive_free _
    · cases h
  rcases orElse_some h with h | h
  · unfold literal at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold boolean at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold rawWord at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold bounded at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold arithmetic at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold conversion at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold scalarConstant at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold pairConstant at h
    split at h <;> cases h
    dsimp only; decide
  rcases orElse_some h with h | h
  · unfold representation at h
    split at h
    · cases h
    · split at h <;> cases h
      dsimp only; decide
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  dsimp only; decide

private theorem packet_bound {ctx : ImplCtx} {site : Option Site}
    {receipt : Option (LocalStore.Bound p site)} {g : Composite.Graph p} {v : {v // Evidence p d ctx v}}
    (h : packet p d ctx receipt g = some v) : v.val ∈ receiptBound := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact List.mem_append_left _ (List.mem_append_right _ (Composite.version_mem q.val.rule))

private theorem named_mem {α : Type} {β : Type _} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k,v) ∈ xs
  | (a,b) :: xs, h => by
    rw [List.lookup_cons] at h
    split at h
    · next eq => cases h; rw [eq_of_beq eq]; exact .head _
    · exact .tail _ (named_mem h)

private theorem sited_bound {ctx : ImplCtx} {site : Option Site}
    {receipt : Option (LocalStore.Bound p site)} {g : Composite.Graph p} {v : {v // Evidence p d ctx v}}
    (h : sited p d ctx receipt g = some v) : v.val ∈ receiptBound := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  next D named =>
    obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact List.mem_append_right _ (Sited.version_mem (_,D) (named_mem named))

/-- The two strengths never mix. Whatever the classifier reports, a
receipt-bound version means that the same call without receipts reports
nothing, and any other version is reported identically without them. -/
theorem classify_strength {ctx : ImplCtx} {position : Option Jump.Edge} {site : Option Site}
    {receipt : Option (LocalStore.Bound p site)} {funded : Option (Redeposit.Bound p site)}
    {g : Composite.Graph p} {v : {v // Evidence p d ctx v}}
    (h : classify p d ctx position site receipt funded g = some v) :
    (v.val ∈ receiptBound ∧ classify p d ctx position site none none g = none) ∨
      (v.val ∉ receiptBound ∧ classify p d ctx position site none none g = some v) := by
  unfold classify at h ⊢
  split at h
  next name =>
    refine .inr ⟨?_, by simpa only [name, ↓reduceIte] using h⟩
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    dsimp only; decide
  next jumps =>
  simp only [jumps, ↓reduceIte]
  split at h
  next op named =>
    refine .inr ⟨?_, by simpa only [named] using h⟩
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    dsimp only; decide
  next =>
  split at h
  next name =>
    refine .inr ⟨?_, by simpa only [name, ↓reduceIte] using h⟩
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    dsimp only; decide
  next frames =>
  simp only [frames, ↓reduceIte]
  split at h
  next name =>
    refine .inl ⟨?_, by simp only [name, ↓reduceIte]; rfl⟩
    rcases orElse_some h with h | h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h; dsimp only; decide
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h; dsimp only; decide
    · exact sited_bound h
  next locals =>
  simp only [locals, ↓reduceIte]
  split at h
  next name =>
    refine .inl ⟨?_, by simp only [name, ↓reduceIte]; rfl⟩
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; dsimp only; decide
  next refunds =>
  simp only [refunds, ↓reduceIte]
  split at h
  next name =>
    refine .inl ⟨?_, by simp only [name, ↓reduceIte]; rfl⟩
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; dsimp only; decide
  next cursors =>
  simp only [cursors]
  split at h
  next name =>
    refine .inl ⟨?_, by simp only [name, ↓reduceIte]; rfl⟩
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; dsimp only; decide
  next reads =>
  simp only [reads, ↓reduceIte]
  split at h
  next name =>
    refine .inl ⟨?_, by simp only [name, ↓reduceIte]; rfl⟩
    rcases orElse_some h with h | h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; dsimp only; decide
    · exact sited_bound h
  next casts =>
  simp only [casts, ↓reduceIte]
  split at h
  next name =>
    refine .inl ⟨?_, by simp only [name, ↓reduceIte]; rfl⟩
    rcases orElse_some h with h | h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; dsimp only; decide
    · exact sited_bound h
  next addresses =>
  simp only [addresses]
  cases direct : independent p d ctx with
  | some w =>
    rw [direct] at h
    replace h : some w = some v := h
    cases h
    exact .inr ⟨independent_free direct, rfl⟩
  | none =>
  cases family : layout p d ctx with
  | some w =>
    rw [direct, family] at h
    replace h : some w = some v := h
    cases h
    exact .inr ⟨layout_free family, rfl⟩
  | none =>
    rw [direct, family] at h
    exact .inl ⟨packet_bound h, rfl⟩

/-- The report cannot overstate its evidence. A row carries a receipt-bound
version exactly when the same program without a receipt has no rule here,
so a result that needs no receipt can never be reported as receipt-bound. -/
theorem strength_at {lf : Nat} {name rules : String}
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf name (some rules))) :
    rules ∈ receiptBound ↔ (rows p c t m)[i]? = some (.invoked lf name none) := by
  have hi := List.getElem?_eq_some_iff.mp h |>.choose
  rw [length] at hi
  rw [row_at hi] at h ⊢
  simp only [Option.some.injEq, atIndex] at h ⊢
  split at h <;> try contradiction
  next id args brs step =>
    split at h <;> try contradiction
    next d decl =>
      obtain ⟨rfl, rfl, ver⟩ := Row.invoked.inj h
      obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp ver
      simp only [Row.invoked.injEq, true_and, Option.map_none, Option.bind_none,
        Option.map_eq_none_iff]
      rcases classify_strength found with ⟨bound, none⟩ | ⟨free, same⟩
      · exact ⟨fun _ => none, fun _ => bound⟩
      · refine ⟨fun bound => absurd bound free, fun none => ?_⟩
        rw [same] at none
        contradiction

/-- Without a receipt no row reports a receipt-bound version. -/
theorem receiptless {lf : Nat} {name rules : String}
    (h : (rows p c t m)[i]? = some (.invoked lf name (some rules))) : rules ∉ receiptBound := by
  intro bound
  have none := (strength_at h).mp bound
  rw [h] at none
  cases none

/-- The report identifies the precise unsigned cast at this statement,
including the sharing of its receipt, branch positions and RC observations. -/
theorem downcast_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic = "downcast")
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    (rules = HairyCairoSpec.Math.Narrowing.version ∧
    ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    let b : LocalStore.Bound p (some ⟨c,t,i,args,brs⟩) := ⟨⟨c,t,i,args,brs⟩, rfl, m, checked⟩
    ∃ row k l, Downcast.Evidence p d (implCtx m c t i) b row k l ∧
      compAt p c t m checked.val.envs i = some (MathDowncast.compiled l (2^k.output))) ∨
    (rules = ShortCast.version ∧ SitedAt ShortCast.rule p c t m receipt i args brs d) := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have notJump : d.generic ≠ "jump" := by rw [name]; decide
  have notRefund : d.generic ≠ "redeposit_gas" := by rw [name]; decide
  have notLocal : d.generic ≠ "store_local" := by rw [name]; decide
  have notFrame : ¬ (d.generic = "alloc_local" ∨ d.generic = "finalize_locals") := by
    rw [name]; decide
  have notTracking : Tracking.ofName d.generic = none := by rw [name]; decide
  have notRead : ¬ (d.generic = "get_available_gas" ∨ d.generic = "get_unspent_gas") := by
    rw [name]; decide
  have notCursor : StoreCursor.applies p d = false := by simp [StoreCursor.applies, name]
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and, classify,
    notJump, notTracking, notFrame, notLocal, notRefund, notCursor, notRead, ite_eq_left name,
    ↓reduceIte] at h
  cases receipt with
  | none => contradiction
  | some checked =>
    simp only [Option.map_some] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases orElse_cases hv with hv | hv
    · simp only [narrowing, Option.bind_eq_bind, Option.bind_some] at hv
      obtain ⟨q, _, eq⟩ := Option.bind_eq_some_iff.mp hv
      cases eq
      exact .inl ⟨rfl, checked, rfl, _, _, _, q.property,
        NarrowSite.compiled (s := ⟨c,t,i,args,brs⟩) (r := checked.val) q.property.1.2.2.2⟩
    · exact .inr (sited_at (by rw [name]; rfl) hv)

/-- Neither address family nor either projection can use an unrelated
identity proof. Recover the exact location and producer evidence. -/
theorem address_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic ∈ ["contract_address_try_from_felt252","class_hash_try_from_felt252",
      "contract_address_to_felt252","class_hash_to_felt252"])
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    (rules = HairyCairoSpec.Math.Address.version ∧
    ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    let b : LocalStore.Bound p (some ⟨c,t,i,args,brs⟩) := ⟨⟨c,t,i,args,brs⟩, rfl, m, checked⟩
    Address.Evidence p d (implCtx m c t i) b) ∨
    (rules = AddressSite.version ∧ SitedAt AddressSite.rule p c t m receipt i args brs d) := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have route : d.generic ≠ "jump" ∧ Tracking.ofName d.generic = none ∧
      ¬ (d.generic = "alloc_local" ∨ d.generic = "finalize_locals") ∧
      d.generic ≠ "store_local" ∧ d.generic ≠ "redeposit_gas" ∧ d.generic ≠ "store_temp" ∧
      ¬ (d.generic = "get_available_gas" ∨ d.generic = "get_unspent_gas") ∧
      d.generic ≠ "downcast" ∧ (Address.family d.generic).isSome := by
    generalize d.generic = n at name ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at name
    rcases name with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨notJump,notTracking,notFrame,notLocal,notRefund,notStore,notRead,notDowncast,cast⟩ := route
  have named : Sited.rules.lookup d.generic = some AddressSite.rule := by
    generalize d.generic = n at name ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at name
    rcases name with rfl | rfl | rfl | rfl <;> rfl
  have notCursor : StoreCursor.applies p d = false := by simp [StoreCursor.applies, notStore]
  rw [row_at hi] at h
  simp only [atIndex, inv, decl, Option.some.injEq, Row.invoked.injEq, true_and, classify,
    notJump, notTracking, notFrame, notLocal, notRefund, notCursor, notRead, notDowncast,
    cast, ↓reduceIte] at h
  cases receipt with
  | none => contradiction
  | some checked =>
    simp only [Option.map_some] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases orElse_cases hv with hv | hv
    · simp only [address, Option.bind_eq_bind, Option.bind_some] at hv
      obtain ⟨q, _, eq⟩ := Option.bind_eq_some_iff.mp hv
      cases eq
      exact .inl ⟨rfl, checked, rfl, q.down⟩
    · exact .inr (sited_at named hv)

/-- Recover a packet proof at the reported position when no existing
ordinary declaration rule applies. Cursor stores have their own theorem. -/
theorem packet_at {lf : Nat} {args : List Nat} {brs : List SBranch} {rules : String}
    (inv : p.stmts[i]? = some (.invoke lf args brs)) (decl : p.libfuncs.lookup lf = some d)
    (name : d.generic ∈ Composite.families) (notCursor : StoreCursor.applies p d = false)
    (ordinary : (rows p c t m)[i]? = some (.invoked lf d.generic none))
    (h : (rows p c t m receipt pricing)[i]? = some (.invoked lf d.generic (some rules))) :
    ∃ checked : LocalStore.Checked p c t m, receipt = some checked ∧
    let u : Composite.Scope p := ⟨Composite.graph p,⟨c,t,i,args,brs⟩,m,checked.val⟩
    ∃ q, rules = Composite.version q.rule ∧ Composite.Evidence u d (implCtx m c t i) q ∧
      compAt p c t m checked.val.envs i = some q.compiled := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  have route : d.generic ≠ "jump" ∧ Tracking.ofName d.generic = none ∧
      ¬ (d.generic = "alloc_local" ∨ d.generic = "finalize_locals") ∧
      d.generic ≠ "store_local" ∧ d.generic ≠ "redeposit_gas" ∧
      ¬ (d.generic = "get_available_gas" ∨ d.generic = "get_unspent_gas") ∧
      d.generic ≠ "downcast" ∧ (Address.family d.generic).isSome = false := by
    generalize d.generic = n at name ⊢
    simp only [Composite.families,List.mem_cons,List.not_mem_nil,or_false] at name
    rcases name with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨notJump,notTracking,notFrame,notLocal,notRefund,notRead,notDowncast,notAddress⟩ := route
  rw [row_at hi] at h ordinary
  simp only [atIndex,inv,decl,Option.some.injEq,Row.invoked.injEq,true_and,classify,
    notJump,notTracking,notFrame,notLocal,notRefund,notCursor,notRead,notDowncast,notAddress,
    ↓reduceIte] at h ordinary
  cases baseline : independent p d (implCtx m c t i) with
  | some v => simp [baseline] at ordinary
  | none =>
  cases family : layout p d (implCtx m c t i) with
  | some v => simp [baseline,family] at ordinary
  | none =>
    simp only [baseline,family,packet] at h
    cases receipt with
    | none => contradiction
    | some checked =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some] at h
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨q,_,eq⟩ := Option.bind_eq_some_iff.mp hv
      cases eq
      exact ⟨checked,rfl,q.val,rfl,Composite.complete q.property,q.property.2.2.1.2.2.2.2.1⟩

/-- A missing instance cannot be hidden by treating an invocation as a return. -/
theorem returned {lf args brs} (inv : p.stmts[i]? = some (.invoke lf args brs)) :
    (rows p c t m receipt pricing)[i]? ≠ some .returned := by
  have hi := Array.getElem?_eq_some_iff.mp inv |>.choose
  rw [row_at hi]
  simp only [atIndex, inv]
  split <;> simp

/-- Fail closed on a missing declaration or a missing specialization. -/
def Row.covered : Row → Bool
  | .returned | .invoked _ _ (some _) => true
  | _ => false

/-- Checking every row discharges every invocation, without restricting
the claim to the paths taken by a runner. -/
theorem all_supported (checked : (rows p c t m receipt pricing).all Row.covered = true)
    {lf args brs} (inv : p.stmts[i]? = some (.invoke lf args brs)) :
    ∃ d rules, p.libfuncs.lookup lf = some d ∧ Evidence p d (implCtx m c t i) rules := by
  have hi : i < (rows p c t m receipt pricing).length := by
    rw [length]
    exact (Array.getElem?_eq_some_iff.mp inv).choose
  have ok := List.all_eq_true.mp checked _ (List.getElem_mem hi)
  have atRow := List.getElem?_eq_getElem hi
  generalize (rows p c t m receipt pricing)[i] = r at ok atRow
  cases r with
  | returned => exact False.elim (returned inv atRow)
  | invalid => contradiction
  | invoked _ _ ver =>
    cases ver with
    | none => contradiction
    | some v =>
      obtain ⟨_, _, d, step, decl, _, evidence⟩ := supported atRow
      rw [inv] at step
      cases step
      exact ⟨d, v, decl, evidence⟩

/-- A null row is a return. A null rule on an invocation is a gap. -/
def Row.json : Row → Lean.Json
  | .returned => .null
  | .invalid => .str "invalid"
  | .invoked id name ver => .arr #[.num id, .str name, Lean.toJson ver]

end HairyCairoChecker.Math.Coverage
