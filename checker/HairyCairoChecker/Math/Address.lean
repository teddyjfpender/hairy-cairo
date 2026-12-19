import HairyCairoChecker.Math.NarrowSite
import HairyCairoSpec.Refine.MathAddress

/-! # Nominal checked conversions for ContractAddress and ClassHash

The two kinds have identical numerical ranges but distinct constructors,
projections, declaration IDs and producer slots. Follow the actual input
through every incoming edge before awarding credit to either operation.
-/

namespace HairyCairoChecker.Math.Address

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine V1
open HairyCairoSpec.Math.Address MathAddress NarrowSource

/-- Neither 251-bit family can stand in for the other. -/
inductive Family where
  /-- Starknet ContractAddress. -/
  | contract
  /-- Starknet ClassHash. -/
  | classHash
  deriving DecidableEq, Repr

/-- Sierra type name. -/
def Family.name : Family → String
  | .contract => "ContractAddress"
  | .classHash => "ClassHash"

/-- Common prefix of the corresponding actual declarations. -/
def Family.stem : Family → String
  | .contract => "contract_address"
  | .classHash => "class_hash"

/-- Resolve only the four closed checked cast and projection IDs. -/
def family (name : String) : Option Family :=
  [Family.contract, .classHash].find? fun k =>
    name == k.stem ++ "_try_from_felt252" || name == k.stem ++ "_to_felt252"

/-- An address type, the field type and their two raw nominal IDs. -/
structure Signature where
  /-- The two distinct families. -/
  kind : Family
  /-- Nominal address ID. -/
  addr : Nat
  /-- Nominal felt252 ID. -/
  field : Nat
  deriving DecidableEq, Repr

/-- Both endpoint types have exactly one definition with the required flags. -/
def Declared (p : V1.Sierra) (k : Signature) : Prop :=
  Scalar p k.addr k.kind.name true ∧ Scalar p k.field "felt252" true ∧ k.addr ≠ k.field

instance (p : V1.Sierra) (k : Signature) : Decidable (Declared p k) := by
  unfold Declared
  infer_instance

/-- IDs come only from this Sierra program. -/
def signature (p : V1.Sierra) (name : String) : Option Signature := do
  let f ← family name
  return ⟨f, ← scalarId p f.name true, ← scalarId p "felt252" true⟩

/-- Parse the exact checked cast or a literal of this specific type.
Literal bounds are checked before field reduction. -/
def producers (p : V1.Sierra) (k : Signature) (d : V1.Decl) : Option Role := do
  if d.generic == k.kind.stem ++ "_try_from_felt252" then
    guard d.args.isEmpty
    return NarrowSite.role (.wideInterval limit) (← scalarId p "RangeCheck" false) k.field k.addr
  guard (d.generic == k.kind.stem ++ "_const")
  let [a] := d.args | none
  guard (a.getObj?.toOption.any fun obj => obj.size == 1)
  let n ← valueArg a
  guard (0 ≤ n && n < limit)
  return ⟨.const n, [], [[k.addr]]⟩

private def immediate (n : Nat) :=
  "Immediate(BigIntAsHex { value: " ++ toString n ++ " })"

private def linear (operand : String) (bound : Nat) (i : Int) : String :=
  "Core(Core(LinearSplit { value: Deref(CellRef { register: " ++ operand ++ " }), scalar: " ++
    immediate (bound / top) ++ ", max_x: " ++ immediate top ++
    ", x: CellRef { register: AP, offset: " ++ toString i ++
    " }, y: CellRef { register: AP, offset: " ++ toString (i+1) ++ " } }))"

/-- Exact signed code is accompanied by three prescribed hints. The
arithmetic proof independently verifies all possible witness choices. -/
def hints : NarrowSite.Hints :=
  let flag := "Core(Core(TestLessThan { lhs: Deref(CellRef { register: FP, offset: -3 }), rhs: " ++
    immediate limit ++ ", dst: CellRef { register: AP, offset: 4 } }))"
  ⟨[(0,flag), (4,linear "AP, offset: 3" (PRIME-limit) (-2)), (14,linear "FP, offset: -3" limit (-1))],
    "HairyCairoSpec.Refine.wideIntervalImpl_sound"⟩

/-- The three observed RC values, the nominal endpoint and the complete answer. -/
def checkCast (rules : String) (k : Signature) (rc : Nat) (ptr : Felt) (x : Nat)
    (args : List Nat) (a : MathUnsigned.Answer) (ids checks : List Nat) : Bool :=
  decide (rules = version ∧ args = [rc,k.field] ∧
    a = MathNarrowing.answer limit 3 ptr (Felt.ofNat' x) ∧
    ids = (if x < limit then [rc,k.addr] else [rc]) ∧ accepts PRIME x a.branch checks)

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {site : Option Site}

/-- Both branches of the physical cast in their actual source position. -/
def Placed (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx)
    (row : NarrowSite.Row) (k : Signature) (rc : Nat) : Prop :=
  Declared p k ∧ Scalar p rc "RangeCheck" false ∧
    d.generic = k.kind.stem ++ "_try_from_felt252" ∧ d.args = [] ∧
    p.implFor d ctx = some (.wideInterval limit) ∧
    NarrowSite.Source p b.site (producers p k) row (NarrowSite.role (.wideInterval limit) rc k.field k.addr) ∧
    NarrowSite.Placed p ctx b.md b.site b.checked.val row (.wideInterval limit) refs 28 compiled hints

instance (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx)
    (row : NarrowSite.Row) (k : Signature) (rc : Nat) : Decidable (Placed b d ctx row k rc) := by
  unfold Placed
  infer_instance

/-- All operands and all traces. Both branches have concrete field inputs. -/
def CheckedCast (k : Signature) (rc : Nat) : Prop :=
  (∃ x y : Felt, x.val < limit ∧ limit ≤ y.val) ∧
    ∀ ptr x, let a := MathNarrowing.answer limit 3 ptr x
      MathUnsigned.Exact (Sierra.intoInterval 0 limit 3 3) [[ptr],[x]] a ∧
      (∃ checks, checkCast version k rc ptr x.val [rc,k.field] a
        (if x.val < limit then [rc,k.addr] else [rc]) checks) ∧
      MathNarrowing.AllExits compiled refs (Sierra.intoInterval 0 limit 3 3) limit 3 columns ptr x ∧
      MathNarrowing.Realized compiled refs (Sierra.intoInterval 0 limit 3 3) limit 3 columns x

theorem checkedCast (k : Signature) (rc : Nat) : CheckedCast k rc := by
  refine ⟨⟨0, Felt.ofNat' limit, by decide, by decide⟩, ?_⟩
  intro ptr x a
  have run := realized x
  refine ⟨MathUnsigned.fromField_exact, ?_, allExits ptr x, run⟩
  obtain ⟨_, _, _, _, _, _, _, hi, lo, z, _, _, _, cells⟩ := run
  have identity : Felt.ofNat' x.val = x := Fin.ext (MathUnsigned.read_nat x.isLt (Nat.le_refl _))
  refine ⟨[hi.val,lo.val,z.val], ?_⟩
  unfold a
  simp only [checkCast, decide_eq_true_eq, identity, MathNarrowing.answer_eq, true_and]
  exact cells

/-- Exact address, field result and full single-branch effect. -/
def checkProjection (rules : String) (k : Signature) (l : Placement) (x : Nat)
    (id : Nat) (a : MathUnsigned.Answer) (out : Nat) : Bool :=
  decide (rules = version ∧ Admitted l x ∧ id = k.addr ∧ out = k.field ∧
    embed x = some x ∧ a = ⟨0,[[Felt.ofNat' x]]⟩)

/-- A single physical operand and a single replacement, preserving order. -/
structure Projection where
  /-- Actual invocation. -/
  lf : Nat
  /-- Input variable. -/
  input : Nat
  /-- Field result variable. -/
  output : Nat
  /-- Placement determined by the checked reference. -/
  layout : Placement
  deriving DecidableEq, Repr

/-- Exact reference forms supported by the standalone executions. -/
def project (p : V1.Sierra) (r : Report) (i : Nat) : Option Projection := do
  let .invoke lf [x] [⟨none,[y]⟩] ← p.stmts[i]? | none
  match ← LocalStore.binding r i x with
  | [.deref ⟨.fp,-3⟩] => return ⟨lf,x,y,.parameter⟩
  | [.imm n] =>
    guard (0 ≤ n && n < limit)
    return ⟨lf,x,y,.literal n.toNat⟩
  | _ => none

/-- Zero code, the same physical input and output expression, no type
alias, and no alternative address parameter to bypass the producer. -/
def Preserves (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx)
    (k : Signature) (q : Projection) : Prop :=
  let s := b.site
  Declared p k ∧ d.generic = k.kind.stem ++ "_to_felt252" ∧ d.args = [] ∧
    p.implFor d ctx = some .passthrough ∧ project p b.checked.val s.index = some q ∧ q.lf < 2^64 ∧
    (p.libfuncs.map Prod.fst).Nodup ∧
    (p.libfuncs.lookup q.lf).map (fun f => (f.generic,f.args.length)) = some (d.generic,0) ∧
    (p.libfuncs.filter fun (_,f) => f.generic == d.generic).map Prod.fst = [q.lf] ∧
    s.args = [q.input] ∧ s.branches.map (·.results) = [[q.output]] ∧
    Messages.owner p s.index = Messages.owner p (s.index+1) ∧
    p.funcs.all (fun f => f.entry != Messages.owner p s.index || f.params.all (·.2 != k.addr)) ∧
    s.Fallthrough p .passthrough 1 0 (some 0) [q.layout.ref] ∧ ctx.outs = [[q.layout.ref]] ∧
    LocalStore.binding b.checked.val s.index q.input = some q.layout.ref ∧
    LocalStore.binding b.checked.val (s.index+1) q.output = some q.layout.ref ∧
    compAt p s.image s.cert b.md b.checked.val.envs s.index = some (projection q.layout)

instance (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx)
    (k : Signature) (q : Projection) : Decidable (Preserves b d ctx k q) := by
  unfold Preserves
  dsimp only
  infer_instance

/-- A fixed literal has a singleton domain. Both layouts require an
inhabited source, and every source integer must be preserved exactly. -/
def CheckedProjection (k : Signature) (l : Placement) : Prop :=
  (∃ x, Admitted l x) ∧ ∀ x, Admitted l x →
    checkProjection version k l x k.addr ⟨0,[[Felt.ofNat' x]]⟩ k.field ∧
    Preserved l x ∧ Projected l x

theorem checkedProjection (k : Signature) {l : Placement} (sample : ∃ x, Admitted l x) :
    CheckedProjection k l := by
  refine ⟨sample, ?_⟩
  intro x inside
  exact ⟨decide_eq_true ⟨rfl,inside,rfl,rfl,embed_iff.mpr ⟨inside.1,rfl⟩,rfl⟩,
    preserved inside, projected inside⟩

/-- Distinguish the type check with mandatory range columns from the
zero-word conversion of a value produced at the exact address type. -/
inductive Evidence (program : V1.Sierra) (decl : V1.Decl) (ctx : ImplCtx) {where_ : Option Site}
    (receipt : LocalStore.Bound program where_) : Prop
  /-- Checked membership in the 251-bit interval. -/
  | cast (row : NarrowSite.Row) (k : Signature) (rc : Nat) (h : Placed receipt decl ctx row k rc)
      (inputs : NarrowSite.Inputs (NarrowSite.context receipt (producers program k))
        receipt.site.index row rc k.field)
      (exact : CheckedCast k rc)
  /-- Identity at the exact successful type or an in-range literal. -/
  | project (q : Projection) (k : Signature) (h : Preserves receipt decl ctx k q)
      (source : Origin (NarrowSite.context receipt (producers program k))
        receipt.site.index q.input k.addr)
      (exact : CheckedProjection k q.layout)

/-- A checked annotation is mandatory for either operation. -/
def resolve (b : LocalStore.Bound p site) (d : V1.Decl) (ctx : ImplCtx) :
    Option (PLift (Evidence p d ctx b)) := do
  let k ← signature p d.generic
  let u := NarrowSite.context b (producers p k)
  if d.generic == k.kind.stem ++ "_try_from_felt252" then
    let rc ← scalarId p "RangeCheck" false
    let row ← NarrowSite.read p b.site.index
    if h : Placed b d ctx row k rc then
      let inputs ← NarrowSite.inputs u b.site.index row rc k.field
      return ⟨.cast row k rc h inputs.down (checkedCast k rc)⟩
    else none
  else
    let q ← project p b.checked.val b.site.index
    let sample := match q.layout with | .parameter => 0 | .literal n => n
    if h : Preserves b d ctx k q ∧ Admitted q.layout sample ∧
        verify u (b.site.index+1) b.site.index q.input k.addr then
      return ⟨.project q k h.1 (verified h.2.2) (checkedProjection k ⟨_,h.2.1⟩)⟩
    else none

end HairyCairoChecker.Math.Address
