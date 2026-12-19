import HairyCairoSpec.Refine.MathStore
import HairyCairoChecker.SierraCasm.AutomaticRegistry
import HairyCairoChecker.SierraCasm.Executable

/-! # Declaration-bound mathematical checks for store_temp

A materialization consumes and returns one value of the same nominal type.
Use the ordinary automatic domain even at a store. A success-only result
shape, an unverified token or an unsupported type cannot be used as a
standalone input. Reject ambiguous or inconsistent nested declarations.
-/

namespace HairyCairoChecker.Math.Store

open HairyCairoSpec HairyCairoSpec.Math.Store HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.TypedFlow

/-- The actual declared type and its full semantic domain. -/
structure Signature where
  /-- The concrete Sierra type ID, never inferred from the width. -/
  id : Nat
  /-- The domain, including any relational constraints between cells. -/
  ty : Ty
  deriving DecidableEq

/-- Storage and zero-size facts passed to the independent model. -/
def Signature.shape (k : Signature) : Shape :=
  ⟨k.id, k.ty.cells.length, true, k.ty.cells.isEmpty⟩

/-- A well-formed nominal argument must resolve to this exact type and value. -/
def Signature.accepts (k : Signature) (x : Packet Felt) : Prop :=
  x.1 = k.id ∧ k.ty.Valid x.2

instance (k : Signature) (x : Packet Felt) : Decidable (k.accepts x) := by
  unfold Signature.accepts
  infer_instance

private inductive Key where
  | ty (id : Nat)
  | value (n : Int)
  | user (id : Nat)
  deriving DecidableEq

private def key (a : Lean.Json) : Option Key := do
  let [(tag, v)] := (← a.getObj?.toOption).toList | none
  match tag with
  | "Type" => return .ty (← (V1.idOf v).toOption)
  | "UserType" => return .user (← (V1.magnitudeOfJson (← (v.getObjVal? "id").toOption)).toOption)
  | "Value" => return .value (← V1.valueArg a)
  | _ => none

private def child : Key → Option Nat
  | .ty n => some n
  | _ => none

/-- Follow precisely the stored type's dependencies with bounded recursion.
Each declaration must be unique, ignoring presentation names. Recursively
check the storage, drop, copy and zero-size properties on the entire tree. -/
def checkedTree (p : V1.Sierra) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, budget, id => Id.run do
    let some d := p.types.lookup id | return false
    let some args := d.args.mapM key | return false
    let ids := args.filterMap child
    unless budget > 0 && ids.length ≤ budget && V1.Automatic.propertiesMatch p id do return false
    unless (p.sizes.lookup id).any (fun l => l.storable && l.size ≤ Sierra.maxTypeSize) do return false
    let matchesId := p.types.filter fun (_, other) =>
      d.generic == other.generic && other.args.mapM key == some args
    return matchesId.map Prod.fst == [id] &&
      ids.all (checkedTree p fuel (budget / ids.length))

private def flags (p : V1.Sierra) (k : Signature) : Bool :=
  match V1.Automatic.properties p k.id with
  | some [true, _, _, z] => z == k.ty.cells.isEmpty && V1.Automatic.propertiesMatch p k.id
  | _ => false

/-- Require the actual automatic registry to consume and produce one value
of precisely this domain. -/
def signature (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Bool :=
  (V1.Automatic.ruleFor p d .storeTemp).any fun r =>
    decide (r.inputs = [k.ty] ∧ r.outputs = [[k.ty]])

/-- The rule is restricted to the verified ordinary domains. Any supplied
type properties must agree with the domain, even for nested arguments. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Prop :=
  d.generic = "store_temp" ∧ d.args.mapM V1.typeArg = some [k.id] ∧
  d.args.mapM key = some [.ty k.id] ∧ k.id < 2^64 ∧
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
  V1.Automatic.domain p k.id = some k.ty ∧
  ((p.sizes.map Prod.fst).Nodup ∧ p.sizes.lookup k.id = some ⟨k.ty.cells.length, true⟩) ∧
  MathStore.Fits k.ty.cells.length ∧ flags p k ∧ checkedTree p 64 4096 k.id ∧ signature p d k

instance (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Decidable (Declared p d k) := by
  unfold Declared
  infer_instance

variable {p : V1.Sierra} {d : V1.Decl} {k : Signature} {x : List Felt}

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  guard (d.generic == "store_temp")
  let [id] ← d.args.mapM V1.typeArg | none
  return ⟨id, ← V1.Automatic.domain p id⟩

/-- Return only the exact specialization justified by the declaration. -/
def resolve (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let k ← candidate p d
  if Declared p d k then return k else none

theorem resolve_iff : resolve p d = some k ↔ Declared p d k := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp h
    split at ha <;> try contradiction
    cases ha
    assumption
  · intro hd
    have found : candidate p d = some k := by
      obtain ⟨name, id, _, _, _, _, dom, _⟩ := hd
      simp [candidate, guard, name, id, dom]
    simp [resolve, found, hd]

theorem sized (hd : Declared p d k) :
    p.typeSize k.id = some k.ty.cells.length ∧
    p.sizes.lookup k.id = some ⟨k.ty.cells.length, true⟩ := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, size⟩, _⟩ := hd
  exact ⟨by simp [V1.Sierra.typeSize, Sierra.TypeSizes.size?, size], size⟩

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d k) :
    p.implFor d ctx = some .storeTemp := by
  cases d with
  | mk name args =>
    have eq : name = "store_temp" := hd.1
    subst name
    rfl

/-- Storage is permitted and any explicit flags agree exactly with the
inferred drop and copy permissions. Neither is assumed to be unrestricted. -/
theorem permissions (hd : Declared p d k) :
    ∃ drop copy, V1.Automatic.properties p k.id = some [true, drop, copy, k.ty.cells.isEmpty] ∧
      ∀ supplied, p.declared.lookup k.id = some supplied →
        supplied = [true, drop, copy, k.ty.cells.isEmpty] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ok, _⟩ := hd
  unfold flags at ok
  split at ok <;> try contradiction
  rename_i dr cp z eq
  simp only [V1.Automatic.propertiesMatch, eq, Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl, accept⟩ := ok
  exact ⟨dr, cp, eq, by simpa [Option.all_eq_true] using accept⟩

theorem inhabited (k : Signature) : ∃ x, k.ty.Valid x := by
  obtain ⟨_, hp⟩ := Typed.inhabited [k.ty]
  obtain ⟨x, _, h⟩ := oneValid hp
  exact ⟨x,h⟩


private theorem model_legal (k : Signature) : Legal k.shape := by
  simp [Legal, Signature.shape]

/-- Resolve the full type before checking any proposed effect. -/
def predict (p : V1.Sierra) (d : V1.Decl) (xs : List (Packet Felt)) : Option (Effect Felt) := do
  let k ← resolve p d
  let [arg] := xs | none
  if k.accepts arg then run k.shape xs else none

/-- Require all effects, including every written cell and the original tag. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (xs : List (Packet Felt))
    (e : Effect Felt) : Bool :=
  decide (rules = version ∧ predict p d xs = some e)

variable {rules : String} {xs : List (Packet Felt)} {e : Effect Felt}

theorem binding : check rules p d xs e ↔ rules = version ∧ ∃ k, Declared p d k ∧
    ∃ x, k.ty.Valid x ∧ xs = [(k.id,x)] ∧ e = MathStore.answer k.id x := by
  unfold check
  rw [decide_eq_true_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro ok
    obtain ⟨k, selected, h⟩ := Option.bind_eq_some_iff.mp ok
    have hd := resolve_iff.mp selected
    split at h <;> try contradiction
    next arg =>
      split at h <;> try contradiction
      next valid =>
        obtain ⟨id, v⟩ := arg
        obtain ⟨same, valid⟩ := valid
        change id = k.id at same
        subst id
        change k.ty.Valid v at valid
        exact ⟨k, hd, v, valid, rfl, Option.some.inj
          (h.symm.trans (MathStore.model k.shape (model_legal k) valid.good.length))⟩
  · rintro ⟨k, hd, x, hx, rfl, rfl⟩
    have legal : k.accepts (k.id, x) := ⟨rfl, hx⟩
    simp only [predict, resolve_iff.mpr hd, Option.bind_eq_bind, Option.bind_some, ite_eq_left legal]
    exact MathStore.model k.shape (model_legal k) hx.good.length

/-- The emitted nominal output is the sole legal result in any context. -/
theorem evaluator {i : Impl} (ctx : V1.ImplCtx) (ok : check rules p d xs e)
    (chosen : p.implFor d ctx = some i) (R : RunContext) (fresh : Felt) :
    let args := xs.map Prod.snd
    let outs := e.outputs.map Prod.snd
    (i.sem R).pre args ∧
      (∀ b ys, (i.sem R).rel b args ys ↔ b = e.branch ∧ ys = outs) ∧
      Executable.run R fresh i args = some (e.branch, outs) := by
  obtain ⟨_, k, hd, x, _, rfl, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  exact ⟨⟨x,rfl⟩, fun _ _ => MathStore.relation_iff k.id .., rfl⟩

/-- Exactly one matching replacement appears on the unique branch, even
when the stored type is a linear resource. No duplication is required. -/
theorem typed_execution (hd : Declared p d k) (hx : k.ty.Valid x) :
    ∃ r, V1.Automatic.ruleFor p d .storeTemp = some r ∧
      r.inputs = [k.ty] ∧ r.outputs = [[k.ty]] ∧ r.eval [x] = (0,[x]) ∧ Typed [k.ty] [x] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sig⟩ := hd
  simp only [signature, Option.any_eq_true] at sig
  obtain ⟨r, found, shapes⟩ := sig
  obtain ⟨args, outs⟩ := of_decide_eq_true shapes
  have valid : Typed [k.ty] [x] := .cons hx .nil
  obtain ⟨_, _, _, exactStep⟩ := r.valid [x] (args.symm ▸ valid)
  obtain ⟨b, ys⟩ := (MathStore.relation_iff k.id ..).mp (exactStep ⟨fun _ => none, 0⟩).2.2
  exact ⟨r, found, args, outs, Prod.ext b ys, valid⟩

/-- All exiting runs of the chosen builder agree on the complete frame
effect. The input reference need not already point into the stack. -/
theorem check_casm {ctx : V1.ImplCtx} {i : Impl} {target : Int} {rs : List RefExpr}
    {c : Compiled} {mem : Memory} {s t : Registers} {steps limit : Nat}
    (ok : check rules p d xs e) (chosen : p.implFor d ctx = some i)
    (built : i.build target rs = some c)
    (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem s (xs.map Prod.snd))
    (trace : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ x, xs.map Prod.snd = [x] ∧ MathStore.Corresponds c mem s t steps x e := by
  obtain ⟨_, k, hd, x, _, rfl, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  exact ⟨x, rfl, MathStore.all_exits k.id built setting trace exit⟩

/-- The local standalone witness exists on the actual built instructions
for every input in the admitted domain. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d k) (hx : k.ty.Valid x) :
    p.implFor d ctx = some .storeTemp ∧
    check version p d [(k.id,x)] (MathStore.answer k.id x) ∧ MathStore.Realized k.id x := by
  refine ⟨selected ctx hd, binding.mpr ⟨rfl, k, hd, x, hx, rfl, rfl⟩, MathStore.realized k.id ?_⟩
  rw [hx.good.length]
  obtain ⟨_, _, _, _, _, _, _, _, fit, _⟩ := hd
  exact fit


end HairyCairoChecker.Math.Store
