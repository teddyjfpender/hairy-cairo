import HairyCairoSpec.Refine.MathStoreResult
import HairyCairoChecker.Math.Store
import HairyCairoChecker.Math.Structural

/-! # Stack materialization for the nominal single-field PanicResult

This checker deals only in the cells that a store moves. In particular,
the two words of an error descriptor are never followed or duplicated.
The ordinary input domains and the success postcondition remain separate.
-/

namespace HairyCairoChecker.Math.StoreResult

open HairyCairoSpec HairyCairoSpec.Math.Store HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.TypedFlow MathStoreResult

/-- Serialized UserType of `core::panics::PanicResult::<(felt252,)>`. -/
def resultId := [3781419609,1294779531,2850182087,4225787322,3600103873,2077540448,3810641450,1056827]

/-- The six concrete type ids in the two-arm result. -/
structure Signature where
  /-- Complete result. -/
  id : Nat
  /-- Singleton data tuple. -/
  data : Nat
  /-- Error tuple. -/
  error : Nat
  /-- Empty panic marker. -/
  marker : Nat
  /-- Array descriptor. -/
  array : Nat
  /-- Payload field, also the array element type. -/
  field : Nat
  deriving DecidableEq

/-- The interpreter uses this narrower success-only postcondition. -/
def Signature.success (k : Signature) := successTy k.id (.mk (some k.data) [.field])

-- A fixed concrete UserType cannot designate a second shape. The generic
-- Tuple tag instead recurs with different arguments, checked by checkedTree.
private def uniqueUser (p : V1.Sierra) (n : Nat) : Bool := Id.run do
  let some d := p.types.lookup n | return false
  let some key := V1.Automatic.userId d | return false
  return p.types.all fun (i,t) => i == n || V1.Automatic.userId t != some key

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  guard (d.generic == "store_temp")
  let [id] ← d.args.mapM Structural.reference | none
  let [data,error] ← Structural.dependencies p id | none
  let [field] ← Structural.dependencies p data | none
  let [marker,array] ← Structural.dependencies p error | none
  return ⟨id,data,error,marker,array,field⟩

/-- Every concrete edge and size in the result type. The shared success
layout checks the canonical tuple and marker tags, while the ordinary
checked tree validates each structural identity and its permissions. -/
def Nominal (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Prop :=
  d.args.mapM Structural.reference = some [k.id] ∧
  Structural.dependencies p k.id = some [k.data,k.error] ∧
  Structural.dependencies p k.data = some [k.field] ∧
  Structural.dependencies p k.error = some [k.marker,k.array] ∧
  Structural.dependencies p k.marker = some [] ∧
  (p.types.lookup k.id).bind V1.Automatic.userId = some resultId ∧
  uniqueUser p k.id ∧ uniqueUser p k.marker ∧
  (p.types.lookup k.data).bind V1.Automatic.userId =
    (p.types.lookup k.error).bind V1.Automatic.userId ∧
  V1.plainType p k.field "felt252" ∧
  (p.types.lookup k.array).any (fun arr =>
    arr.generic == "Array" && arr.args.mapM Structural.reference == some [k.field]) ∧
  V1.Automatic.successLayout p k.id = some (.mk (some k.data) [.field], k.error, k.array) ∧
  [k.field,k.data,k.marker,k.array,k.error,k.id].mapM p.typeSize = some [1,1,0,2,2,3] ∧
  Store.checkedTree p 64 4096 k.id

instance (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Decidable (Nominal p d k) := by
  unfold Nominal
  infer_instance

/-- Exact declaration, nominal layout, storage flags and disjointness from
the ordinary automatic input domain. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Prop :=
  d.generic = "store_temp" ∧ Nominal p d k ∧
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧ (p.sizes.map Prod.fst).Nodup ∧
  p.sizes.lookup k.id = some ⟨3,true⟩ ∧ V1.Automatic.domain p k.id = none ∧
  V1.Automatic.properties p k.id = some [true,true,false,false] ∧
  (p.declared.lookup k.id).all (· == [true,true,false,false]) ∧
  Store.signature p d ⟨k.id,k.success⟩

instance (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Decidable (Declared p d k) := by
  unfold Declared
  infer_instance

variable {p : V1.Sierra} {d : V1.Decl} {k : Signature}

/-- Specialize only the exact three-cell store. -/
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
    obtain ⟨ref, arms, ok, err, _⟩ := hd.2.1
    have found : candidate p d = some k := by
      simp [candidate, hd.1, guard, ref, arms, ok, err]
    simp [resolve, found, hd]

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d k) :
    p.implFor d ctx = some .storeTemp := by
  cases d with
  | mk name args =>
    have eq : name = "store_temp" := hd.1
    subst name
    rfl

/-- The declared ABI is storable and non-copyable. This specialization
does not authorize the type as an ordinary argument, even on success. -/
theorem permissions (hd : Declared p d k) :
    p.sizes.lookup k.id = some ⟨3,true⟩ ∧ V1.Automatic.domain p k.id = none ∧
    V1.Automatic.properties p k.id = some [true,true,false,false] ∧
    ∀ flags, p.declared.lookup k.id = some flags → flags = [true,true,false,false] := by
  obtain ⟨_, _, _, _, _, size, ordinary, inferred, supplied, _⟩ := hd
  exact ⟨size, ordinary, inferred, by simpa [Option.all_eq_true] using supplied⟩

/-- Even for a well-formed reference to this exact type, this result
layout cannot furnish an ordinary copy, snapshot, drop or rename rule. -/
theorem no_structural (hd : Declared p d k) {a : Lean.Json} (ref : V1.typeArg a = some k.id) :
    V1.Automatic.ruleFor p ⟨"dup",[a]⟩ .dup = none ∧
    V1.Automatic.ruleFor p ⟨"snapshot_take",[a]⟩ .dup = none ∧
    V1.Automatic.ruleFor p ⟨"drop",[a]⟩ .drop = none ∧
    V1.Automatic.ruleFor p ⟨"rename",[a]⟩ .rename = none := by
  have blocked (i : Impl) (next : Ty → Option (Rule i.sem)) :
      ((V1.typeArg a).bind fun n => (V1.Automatic.domain p n).bind next) = none := by
    simp [ref, (permissions hd).2.1]
  exact ⟨blocked .dup _, blocked .dup _, blocked .drop _, blocked .rename _⟩

/-- The deterministic interpreter still requires the canonical zero-padded
success. It forwards exactly one replacement of that same nominal type. -/
theorem automatic (hd : Declared p d k) :
    ∃ r, V1.Automatic.ruleFor p d .storeTemp = some r ∧
      r.inputs = [k.success] ∧ r.outputs = [[k.success]] ∧
      ∀ x, Typed r.inputs [x] ↔ ∃ a, x = cells (.success 0 a) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, sig⟩ := hd
  simp only [Store.signature, Option.any_eq_true] at sig
  obtain ⟨r, found, shapes⟩ := sig
  obtain ⟨args, outs⟩ := of_decide_eq_true shapes
  refine ⟨r, found, args, outs, fun x => ?_⟩
  change r.inputs = [k.success] at args
  rw [args, ← post_iff k.id k.data]
  constructor
  · intro h
    cases h with
    | cons ok _ => exact ok
  · exact fun h => .cons h .nil

/-- Verify the raw selector and width, then apply the unchanged nominal move law. -/
def predict (p : V1.Sierra) (d : V1.Decl) (xs : List (Packet Felt)) : Option (Effect Felt) := do
  let k ← resolve p d
  let [(i,x)] := xs | none
  let _ ← MathStoreResult.read x
  run ⟨k.id,3,true,false⟩ [(i,x)]

/-- Require the whole effect including the address-ordered writes. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (xs : List (Packet Felt))
    (e : Effect Felt) : Bool :=
  decide (rules = version ∧ predict p d xs = some e)

variable {rules : String} {xs : List (Packet Felt)} {e : Effect Felt}

theorem binding : check rules p d xs e ↔ rules = version ∧
    ∃ k v, Declared p d k ∧ xs = [(k.id,cells v)] ∧ e = MathStore.answer k.id (cells v) := by
  unfold check
  rw [decide_eq_true_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro ok
    obtain ⟨k, found, h⟩ := Option.bind_eq_some_iff.mp ok
    split at h <;> try contradiction
    next i x =>
      obtain ⟨v, read, moved⟩ := Option.bind_eq_some_iff.mp h
      cases read_iff.mp read
      obtain ⟨_, _, same, _, _⟩ := (run_iff ..).mp moved
      cases same
      exact ⟨k, v, resolve_iff.mp found, rfl, Option.some.inj
        (moved.symm.trans (MathStoreResult.model k.id v))⟩
  · rintro ⟨k, v, hd, rfl, rfl⟩
    simp only [predict, resolve_iff.mpr hd, Option.bind_eq_bind, Option.bind_some,
      read_iff.mpr (rfl : cells v = cells v)]
    exact MathStoreResult.model k.id v

/-- Every accepted effect is exactly the Sierra relation and executable result. -/
theorem evaluator {i : Impl} (ctx : V1.ImplCtx) (ok : check rules p d xs e)
    (chosen : p.implFor d ctx = some i) (R : RunContext) (fresh : Felt) :
    let args := xs.map Prod.snd
    let outs := e.outputs.map Prod.snd
    (i.sem R).pre args ∧
      (∀ b ys, (i.sem R).rel b args ys ↔ b = e.branch ∧ ys = outs) ∧
      Executable.run R fresh i args = some (e.branch, outs) := by
  obtain ⟨_, k, v, hd, rfl, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  exact ⟨⟨cells v,rfl⟩, fun _ _ => MathStore.relation_iff k.id .., rfl⟩

/-- All exiting machine traces for the selected builder preserve the complete
physical representation, including the inactive pad or the opaque pointers. -/
theorem check_casm {ctx : V1.ImplCtx} {i : Impl} {target : Int} {rs : List RefExpr}
    {c : Compiled} {mem : Memory} {s t : Registers} {steps limit : Nat}
    (ok : check rules p d xs e) (chosen : p.implFor d ctx = some i)
    (built : i.build target rs = some c)
    (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem s (xs.map Prod.snd))
    (trace : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ v, xs.map Prod.snd = [cells v] ∧ MathStore.Corresponds c mem s t steps (cells v) e ∧
      t.ap = s.ap + 3 ∧ steps = 3 ∧
        ([s.ap+0,s.ap+1,s.ap+2].mapM mem).bind MathStoreResult.read = some v := by
  obtain ⟨_, k, v, hd, rfl, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  have h := MathStore.all_exits (x := cells v) k.id built setting trace exit
  exact ⟨v, rfl, h, MathStoreResult.frame h⟩

/-- Both arms have actual standalone runs for all physical arguments. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d k) (v : Physical) :
    p.implFor d ctx = some .storeTemp ∧
    check version p d [(k.id,cells v)] (MathStore.answer k.id (cells v)) ∧
    MathStore.Realized k.id (cells v) :=
  ⟨selected ctx hd, binding.mpr ⟨rfl, k, v, hd, rfl, rfl⟩, realized k.id v⟩

end HairyCairoChecker.Math.StoreResult
