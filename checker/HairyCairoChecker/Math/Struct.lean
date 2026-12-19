import HairyCairoSpec.Refine.MathStruct
import HairyCairoChecker.Math.Store

/-! # Nominal product declarations and typed execution

Use ordinary automatic domains and their checked declaration trees.
The aggregate and every member have exact nominal identities, widths,
permissions and cell domains. The automatic rule must recover the same
ordered types. A copyable snapshot is its original type. A wrapped
snapshot would require separately identified input and output types.
-/

namespace HairyCairoChecker.Math.Struct

open HairyCairoSpec HairyCairoSpec.Math.Struct HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.TypedFlow

/-- Field information including the identity erased by a scalar semantic type. -/
structure Member where
  /-- Concrete type ID. -/
  id : Nat
  /-- Semantic domain. -/
  ty : Ty
  /-- Normalization of a snapshot depends on this permission. -/
  copy : Bool
  deriving DecidableEq

/-- Concrete operation with the user tag and all fields in declaration order. -/
structure Signature where
  /-- Direction of the product operation. -/
  op : Op
  /-- Nominal ID of the aggregate. -/
  id : Nat
  /-- Exact magnitude of the declaration's user tag. -/
  tag : Nat
  /-- One entry per field, including repeated and zero-width types. -/
  fields : List Member
  deriving DecidableEq

/-- Generic libfunc name. -/
def name : Op → String
  | .pack => "struct_construct"
  | .unpack => "struct_deconstruct"
  | .snapshot => "struct_snapshot_deconstruct"

/-- The complete ordered list of member domains. -/
def Signature.types (k : Signature) := k.fields.map Member.ty

/-- Nominal representation used by the independent evaluator. -/
def Signature.layout (k : Signature) : Layout :=
  ⟨k.id, k.fields.map (fun f => (f.id, f.ty.cells.length)), k.fields.all Member.copy⟩

/-- The aggregate retains its concrete tag in the automatic registry. -/
def Signature.aggregate (k : Signature) : Ty :=
  .mk (some k.id) (k.types.flatMap Ty.cells)

/-- Widths including every zero. -/
def Signature.widths (k : Signature) := k.layout.fields.map Prod.snd

/-- The actual input types. -/
def Signature.arguments (k : Signature) :=
  if k.op = .pack then k.types else [k.aggregate]

/-- The actual result types. -/
def Signature.results (k : Signature) :=
  if k.op = .pack then [k.aggregate] else k.types

/-- Implementation with the full member partition. -/
def Signature.impl (k : Signature) : Impl :=
  if k.op = .pack then .structConstruct else .structDeconstruct k.widths

private def strictType (a : Lean.Json) : Option Nat := do
  let [("Type", _)] := (← a.getObj?.toOption).toList | none
  V1.typeArg a

/-- The first argument is the nominal user tag. All remaining arguments must be type IDs. -/
def record (p : V1.Sierra) (id : Nat) : Option (Nat × List Nat) := do
  let d ← p.types.lookup id
  guard (d.generic == "Struct")
  let u :: rest := d.args | none
  let [("UserType", _)] := (← u.getObj?.toOption).toList | none
  let arg ← (u.getObjVal? "UserType").toOption
  let tag ← (V1.magnitudeOfJson (← (arg.getObjVal? "id").toOption)).toOption
  let ids ← rest.mapM strictType
  guard (V1.Automatic.members d "Struct" == some ids)
  return (tag, ids)

private def field (p : V1.Sierra) (id : Nat) : Option Member := do
  let t ← V1.Automatic.domain p id
  let [true, _, copy, _] ← V1.Automatic.properties p id | none
  return ⟨id, t, copy⟩

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let op ← [Op.pack, .unpack, .snapshot].find? (fun op => d.generic == name op)
  let [id] ← d.args.mapM strictType | none
  let (tag, ids) ← record p id
  return ⟨op, id, tag, ← ids.mapM (field p)⟩

/-- The ordinary domains have matching copy and drop permissions.
Keep both explicit so a contradictory declaration cannot authorize a snapshot. -/
def exactType (p : V1.Sierra) (n : Nat) (t : Ty) (copy : Bool) : Bool :=
  decide (n < 2^64 ∧ V1.Automatic.domain p n = some t ∧
    p.sizes.lookup n = some ⟨t.cells.length, true⟩ ∧
    V1.Automatic.properties p n = some [true, copy, copy, t.cells.isEmpty] ∧
    V1.Automatic.propertiesMatch p n)

private def registered (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Bool :=
  (V1.Automatic.ruleFor p d k.impl).any fun r =>
    decide (r.inputs = k.arguments ∧ r.outputs = [k.results])

private def noContext : V1.ImplCtx := { align := 0, code := fun _ => [], outs := [] }

/-- Every dependency is checked, including the exact tag, field identities
and nested permissions. A flat aggregate must never erase a relational premise. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Prop :=
  candidate p d = some k ∧ d.generic = name k.op ∧ d.args.mapM strictType = some [k.id] ∧
  record p k.id = some (k.tag, k.fields.map Member.id) ∧
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧ (p.sizes.map Prod.fst).Nodup ∧
  Store.checkedTree p 64 4096 k.id ∧ exactType p k.id k.aggregate k.layout.copy ∧
  k.fields.all (fun m => exactType p m.id m.ty m.copy) ∧ k.types.all Ty.flat ∧
  k.widths.sum ≤ Sierra.maxTypeSize ∧ Legal k.op k.layout ∧
  p.implFor d noContext = some k.impl ∧ registered p d k

instance (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Decidable (Declared p d k) := by
  unfold Declared
  infer_instance

/-- Classify only fully checked ordinary specializations. -/
def resolve (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let k ← candidate p d
  if Declared p d k then return k else none

variable {p : V1.Sierra} {d : V1.Decl} {k : Signature} {ms : List (Packet Felt)}

theorem resolve_iff : resolve p d = some k ↔ Declared p d k := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp h
    split at ha <;> try contradiction
    cases ha
    assumption
  · intro h
    simp [resolve, h.1, h]

private theorem type_ids {args : List Lean.Json} {ids : List Nat} (h : args.mapM strictType = some ids) :
    args.mapM V1.typeArg = some ids := by
  induction args generalizing ids with
  | nil => cases h; rfl
  | cons a args ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, ok, ns, tail, rfl⟩ := h
    have arg : V1.typeArg a = some n := by
      unfold strictType at ok
      obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok <;> first | exact ok | contradiction
    simp [List.mapM_cons, arg, ih tail]

/-- The signature binds to the actual Sierra type argument and the declared
ordered members, even when several members have indistinguishable domains. -/
theorem identity (hd : Declared p d k) :
    d.generic = name k.op ∧ d.args.mapM V1.typeArg = some [k.id] ∧
      ∃ sd, p.types.lookup k.id = some sd ∧ sd.generic = "Struct" ∧
        V1.Automatic.members sd "Struct" = some (k.fields.map Member.id) ∧
        ∃ u, sd.args.head? = some u ∧
          ((u.getObjVal? "UserType").toOption >>= fun a =>
            (a.getObjVal? "id").toOption >>= fun j => (V1.magnitudeOfJson j).toOption) = some k.tag := by
  obtain ⟨_, name, arg, recordOk, _⟩ := hd
  refine ⟨name, type_ids arg, ?_⟩
  unfold record at recordOk
  obtain ⟨sd, found, ok⟩ := Option.bind_eq_some_iff.mp recordOk
  obtain ⟨_, guardName, ok⟩ := Option.bind_eq_some_iff.mp ok
  have kind : sd.generic = "Struct" := by simpa [guard] using guardName
  split at ok <;> try contradiction
  next u rest declared =>
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    next =>
      obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨j, hj, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n, hn, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ids, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, members, ret⟩ := Option.bind_eq_some_iff.mp ok
      cases ret
      refine ⟨sd, found, kind, ?_, u, by simp [declared], ?_⟩
      · simpa [guard] using members
      · simp [ha, hj, hn]

/-- The dispatch of these three generic IDs never depends on caller-supplied context. -/
theorem selected (ctx : V1.ImplCtx) (hd : Declared p d k) :
    p.implFor d ctx = some k.impl := by
  obtain ⟨_, id, _, _, _, _, _, _, _, _, _, _, _, chosen, _⟩ := hd
  suffices eq : p.implFor d ctx = p.implFor d noContext from eq.trans chosen
  cases d with
  | mk n args =>
    change n = name k.op at id
    subst n
    cases k.op <;> rfl

/-- Own-type snapshots have copy permission on the aggregate and every field. -/
theorem snapshot_permission (hd : Declared p d k) (snap : k.op = .snapshot) :
    V1.Automatic.properties p k.id = some [true,true,true,k.aggregate.cells.isEmpty] ∧
      ∀ m ∈ k.fields, V1.Automatic.properties p m.id = some [true,true,true,m.ty.cells.isEmpty] := by
  obtain ⟨_, _, _, _, _, _, _, _, root, fields, _, _, legal, _⟩ := hd
  unfold exactType at root
  have copy := legal snap
  refine ⟨by simpa [copy] using (of_decide_eq_true root).2.2.2.1, ?_⟩
  intro m hm
  have good := List.all_eq_true.mp fields m hm
  have yes := List.all_eq_true.mp (show k.fields.all Member.copy from copy) m hm
  unfold exactType at good
  simpa [yes] using (of_decide_eq_true good).2.2.2.1

/-- A legal decomposition tracks the packet IDs, widths and every field constraint. -/
def Domain (k : Signature) (ms : List (Packet Felt)) : Prop :=
  ms.map stamp = k.layout.fields ∧ Typed k.types (ms.map Prod.snd)

theorem widths (k : Signature) : k.types.map (·.cells.length) = k.widths := by
  simp [Signature.types, Signature.widths, Signature.layout, Function.comp_def]

theorem sized (hd : Declared p d k) :
    p.sizes.lookup k.id = some ⟨k.widths.sum,true⟩ ∧
      ∀ m ∈ k.fields, p.sizes.lookup m.id = some ⟨m.ty.cells.length,true⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, root, fields, _⟩ := hd
  unfold exactType at root
  refine ⟨?_, ?_⟩
  · simpa [Signature.aggregate, Ty.cells, ← widths] using (of_decide_eq_true root).2.2.1
  · intro m hm
    exact (of_decide_eq_true (List.all_eq_true.mp fields m hm)).2.2.1

private theorem tag {fields : List Member} {vs : List Sierra.Value}
    (typed : Typed (fields.map Member.ty) vs) :
    ∃ ms : List (Packet Felt), ms.map stamp = fields.map (fun f => (f.id, f.ty.cells.length)) ∧
      ms.map Prod.snd = vs := by
  induction fields generalizing vs with
  | nil => cases typed; exact ⟨[], rfl, rfl⟩
  | cons m fields ih =>
    cases typed with
    | @cons _ _ v vs hv h =>
      obtain ⟨ms, shape, eq⟩ := ih h
      exact ⟨(m.id, v) :: ms, by simp [stamp, hv.good.length, shape], by simp [eq]⟩

/-- There is a legal input even for a fieldless product or repeated empty fields. -/
theorem inhabited (k : Signature) : ∃ ms, Domain k ms := by
  obtain ⟨vs, typed⟩ := Typed.inhabited k.types
  obtain ⟨ms, shape, eq⟩ := tag (fields := k.fields) typed
  exact ⟨ms, shape, eq.symm ▸ typed⟩

theorem Domain.lengths (h : Domain k ms) : (ms.map Prod.snd).map List.length = k.widths :=
  h.2.sizes.trans (widths k)

private theorem typed_iff (hd : Declared p d k) (shape : ms.map stamp = k.layout.fields) :
    Typed k.arguments ((input k.op k.layout ms).map Prod.snd) ↔ Typed k.types (ms.map Prod.snd) := by
  rw [MathStruct.input_cells]
  unfold Signature.arguments MathStruct.inputs
  split
  · rfl
  · constructor
    · intro typed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, flat, _⟩ := hd
      have len : (ms.map Prod.snd).map List.length = k.widths := by
        unfold Signature.widths
        rw [← shape, List.map_map, List.map_map]
        rfl
      cases typed with
      | cons h _ =>
        have cells : Good (k.types.flatMap Ty.cells) (ms.map Prod.snd).flatten := h
        have byMember := cells.members flat
        rw [widths, ← len, MathStruct.partition] at byMember
        exact byMember
    · intro typed
      exact .cons typed.flatten .nil

private theorem typed_outputs (h : Domain k ms) :
    Typed k.results ((answer k.op k.layout ms).outputs.map Prod.snd) := by
  rw [MathStruct.output_cells]
  unfold Signature.results MathStruct.outputs
  split
  · exact .cons h.2.flatten .nil
  · exact h.2

/-- The mathematical rule is applied to the exact nominal and semantic inputs. -/
def predict (p : V1.Sierra) (d : V1.Decl) (xs : List (Packet Felt)) : Option (Effect Felt) := do
  let k ← resolve p d
  if Typed k.arguments (xs.map Prod.snd) then run k.op k.layout xs else none

/-- Verify both the rule version and the complete reference effect. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (xs : List (Packet Felt))
    (e : Effect Felt) : Bool :=
  decide (rules = version ∧ predict p d xs = some e)

variable {rules : String} {xs : List (Packet Felt)} {e : Effect Felt}

/-- Both directions use the same lawful member sequence. -/
theorem binding : check rules p d xs e ↔ rules = version ∧ ∃ k, Declared p d k ∧
    ∃ ms, Domain k ms ∧ xs = input k.op k.layout ms ∧ e = answer k.op k.layout ms := by
  unfold check
  rw [decide_eq_true_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro ok
    obtain ⟨k, selected, h⟩ := Option.bind_eq_some_iff.mp ok
    have hd := resolve_iff.mp selected
    split at h <;> try contradiction
    next typed =>
      obtain ⟨_, ms, shape, rfl, rfl⟩ := (run_iff ..).mp h
      exact ⟨k, hd, ms, ⟨shape, (typed_iff hd shape).mp typed⟩, rfl, rfl⟩
  · rintro ⟨k, hd, ms, h, rfl, rfl⟩
    have typed := (typed_iff hd h.1).mpr h.2
    simp only [predict, resolve_iff.mpr hd, Option.bind_eq_bind, Option.bind_some, ite_eq_left typed]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, legal, _⟩ := hd
    exact (run_iff ..).mpr ⟨legal, ms, h.1, rfl, rfl⟩

/-- The IDs in the input signature before erasing scalar tags. -/
def Signature.inputIds (k : Signature) : List Nat :=
  if k.op = .pack then k.fields.map Member.id else [k.id]

/-- The IDs in the output signature, retaining empty fields. -/
def Signature.outputIds (k : Signature) : List Nat :=
  if k.op = .pack then [k.id] else k.fields.map Member.id

theorem nominal (h : Domain k ms) :
    (input k.op k.layout ms).map Prod.fst = k.inputIds ∧
    (answer k.op k.layout ms).outputs.map Prod.fst = k.outputIds := by
  have ids : ms.map Prod.fst = k.fields.map Member.id := by
    have eq := congrArg (List.map Prod.fst) h.1
    simp only [Signature.layout, List.map_map] at eq
    exact eq
  by_cases pack : k.op = .pack <;>
    simp [Signature.inputIds, Signature.outputIds, input, answer, product, pack, ids, Signature.layout]

/-- Every argument in the declared typed input domain has a complete decomposition.
This rules out silently checking only a distinguished subset of the products. -/
theorem decompose (hd : Declared p d k) (ids : xs.map Prod.fst = k.inputIds)
    (typed : Typed k.arguments (xs.map Prod.snd)) :
    ∃ ms, Domain k ms ∧ xs = input k.op k.layout ms := by
  unfold Signature.inputIds at ids
  unfold Signature.arguments at typed
  unfold input
  by_cases pack : k.op = .pack
  · simp only [ite_eq_left pack] at ids typed ⊢
    have lengths := typed.sizes
    refine ⟨xs, ⟨?_, typed⟩, rfl⟩
    have eq : xs.map stamp = (xs.map Prod.fst).zip ((xs.map Prod.snd).map List.length) := by
      clear ids typed lengths
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.zip_cons_cons, ih]
        rfl
    rw [eq, ids, lengths]
    change _ = k.fields.map (fun f => (f.id, f.ty.cells.length))
    unfold Signature.types
    generalize k.fields = fs
    clear ids typed lengths
    induction fs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  · simp only [ite_eq_right pack] at ids typed ⊢
    match xs with
    | [] | _ :: _ :: _ => simp at ids
    | [(i, v)] =>
      have same : i = k.id := by simpa using ids
      subst i
      obtain ⟨_, _, _, _, _, _, _, _, _, _, flat, _⟩ := hd
      cases typed with
      | cons h _ =>
        have cells : Good (k.types.flatMap Ty.cells) v := h
        have members := cells.members flat
        obtain ⟨ms, shape, eq⟩ := tag (fields := k.fields) members
        have len : v.length = (k.types.map (·.cells.length)).sum := by simpa using cells.length
        refine ⟨ms, ⟨shape, ?_⟩, ?_⟩
        · rw [eq]
          exact members
        · simp [product, List.flatMap_def, eq, MathStruct.consume len, Signature.layout]

private theorem sem_eq (k : Signature) (R : RunContext) :
    k.impl.sem R = MathStruct.sem k.op k.widths := by
  unfold Signature.impl MathStruct.sem
  split <;> rfl

private theorem built_eq (k : Signature) (target : Int) (rs : List RefExpr) :
    k.impl.build target rs = MathStruct.build k.op k.widths rs := by
  unfold Signature.impl MathStruct.build
  split <;> rfl

private theorem executable (R : RunContext) (fresh : Felt) (h : Domain k ms) :
    Executable.run R fresh k.impl (MathStruct.inputs k.op (ms.map Prod.snd)) =
      some (0, MathStruct.outputs k.op (ms.map Prod.snd)) := by
  unfold Signature.impl MathStruct.inputs MathStruct.outputs
  split
  · rfl
  · let v := (ms.map Prod.snd).flatten
    have len : v.length = k.widths.sum := by unfold v; rw [List.length_flatten, h.lengths]
    have code : Executable.step R fresh (.structDeconstruct k.widths) [v] =
        if h : v.length = k.widths.sum then
          some ⟨0, splitBy k.widths v, ⟨v, rfl, h⟩, ⟨rfl, v, rfl, rfl⟩⟩
        else none := rfl
    rw [Executable.run, code, dite_eq_left len]
    change some (0, splitBy k.widths v) = _
    rw [← h.lengths, MathStruct.partition]

/-- Both the executable checker and the Sierra relation select exactly these values. -/
theorem evaluator {i : Impl} (ctx : V1.ImplCtx) (ok : check rules p d xs e)
    (chosen : p.implFor d ctx = some i) (R : RunContext) (fresh : Felt) :
    let args := xs.map Prod.snd
    let outs := e.outputs.map Prod.snd
    (i.sem R).pre args ∧
      (∀ b ys, (i.sem R).rel b args ys ↔ b = e.branch ∧ ys = outs) ∧
      Executable.run R fresh i args = some (e.branch, outs) := by
  obtain ⟨_, k, hd, ms, h, rfl, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  dsimp only
  rw [sem_eq, MathStruct.input_cells, MathStruct.output_cells]
  obtain ⟨pre, rel⟩ := MathStruct.relation k.op h.lengths
  exact ⟨pre, rel, executable R fresh h⟩

/-- The automatic rule has precisely the declared domains and evaluation. -/
theorem typed_execution (hd : Declared p d k) (h : Domain k ms) :
    let args := (input k.op k.layout ms).map Prod.snd
    let outs := (answer k.op k.layout ms).outputs.map Prod.snd
    ∃ r, V1.Automatic.ruleFor p d k.impl = some r ∧
      r.inputs = k.arguments ∧ r.outputs = [k.results] ∧ r.eval args = (0,outs) ∧
        Typed k.arguments args ∧ Typed k.results outs := by
  have typed := (typed_iff hd h.1).mpr h.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sig⟩ := hd
  simp only [registered, Option.any_eq_true] at sig
  obtain ⟨r, found, shapes⟩ := sig
  obtain ⟨args, outs⟩ := of_decide_eq_true shapes
  obtain ⟨_, _, _, exactStep⟩ := r.valid _ (args.symm ▸ typed)
  have result := (exactStep ⟨fun _ => none, 0⟩).2.2
  refine ⟨r, found, args, outs, ?_, typed, typed_outputs h⟩
  rw [sem_eq, MathStruct.input_cells] at result
  rw [MathStruct.input_cells, MathStruct.output_cells]
  obtain ⟨b, ys⟩ := (MathStruct.relation k.op h.lengths).2 _ _ |>.mp result
  exact Prod.ext b ys

/-- The selected implementation has the exact reference effect in all exiting CASM runs. -/
theorem check_casm {ctx : V1.ImplCtx} {i : Impl} {target : Int} {rs : List RefExpr}
    {c : Compiled} {mem : Memory} {s t : Registers} {steps limit : Nat}
    (ok : check rules p d xs e) (chosen : p.implFor d ctx = some i)
    (built : i.build target rs = some c)
    (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem s (xs.map Prod.snd))
    (trace : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ k, Declared p d k ∧ MathStruct.Corresponds k.op k.widths c rs mem s t steps
      (xs.map Prod.snd) e := by
  obtain ⟨_, k, hd, ms, h, rfl, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  rw [built_eq] at built
  rw [sem_eq] at setting
  exact ⟨k, hd, MathStruct.all_exits k.layout h.lengths built setting trace exit⟩

/-- Standalone execution with the exact builder and argument packets. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d k) (h : Domain k ms) :
    p.implFor d ctx = some k.impl ∧
      check version p d (input k.op k.layout ms) (answer k.op k.layout ms) ∧
      MathStruct.Realized k.op k.layout ms := by
  refine ⟨selected ctx hd, binding.mpr ⟨rfl, k, hd, ms, h, rfl, rfl⟩, MathStruct.realized k.op h.1 ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fit, _⟩ := hd
  exact fit

/-- Totality quantified over the declared inputs themselves. -/
theorem total (ctx : V1.ImplCtx) (hd : Declared p d k) (ids : xs.map Prod.fst = k.inputIds)
    (typed : Typed k.arguments (xs.map Prod.snd)) :
    ∃ ms, Domain k ms ∧ xs = input k.op k.layout ms ∧
      p.implFor d ctx = some k.impl ∧ check version p d xs (answer k.op k.layout ms) ∧
      MathStruct.Realized k.op k.layout ms := by
  obtain ⟨ms, h, rfl⟩ := decompose hd ids typed
  exact ⟨ms, h, rfl, complete ctx hd h⟩

end HairyCairoChecker.Math.Struct
