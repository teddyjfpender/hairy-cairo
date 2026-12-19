import HairyCairoSpec.Refine.MathStructural
import HairyCairoChecker.SierraCasm.AutomaticRegistry
import HairyCairoChecker.SierraCasm.Executable

/-! # Exact structural operations on a declared value

Check each concrete type and its dependencies, including storage, copying,
dropping and zero-size properties. Only a one-to-one rename may carry a
linear operand. An empty instruction sequence alone cannot justify a copy.
-/

namespace HairyCairoChecker.Math.Structural

open HairyCairoSpec HairyCairoSpec.Math.Structural HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open MathStructural MathUnsigned TypedFlow

/-- Only these exact generic ids use the structural policy. -/
def inventory : List Op := [.drop,.dup,.rename]

/-- Canonical declaration name. -/
def name : Op → String
  | .drop => "drop"
  | .dup => "dup"
  | .rename => "rename"

/-- The selected implementation, distinct for each operation. -/
def impl : Op → Impl
  | .drop => .drop
  | .dup => .dup
  | .rename => .rename

theorem inventory_unique : (inventory.map name).Nodup := by decide

/-- The specialization retains its concrete type id as well as the
semantic domain. Two identical lists of cells need not be the same type. -/
structure Spec where
  /-- Structural operation. -/
  op : Op
  /-- Numeric id of its declared operand type. -/
  id : Nat
  /-- The entire operand domain. -/
  ty : Ty
  deriving DecidableEq

private def tagged (j : Lean.Json) (tag : String) : Option Lean.Json := do
  guard ((V1.certFields j "generic argument" [tag]).isOk)
  let r ← (j.getObjVal? tag).toOption
  guard ((V1.certFields r "identifier" ["id"] ["debug_name"]).isOk)
  return r

/-- The only accepted generic argument is a single type reference. -/
def reference (j : Lean.Json) : Option Nat := do
  (V1.idOf (← tagged j "Type")).toOption

-- Ignore debug names when rejecting duplicate nominal declarations.
private structure Key where
  name : String
  tag : Nat
  args : List Nat
  bounds : List Int
  deriving BEq

private def key (d : V1.Decl) : Option Key := do
  let name := d.generic
  match name,d.args with
  | "Struct", u :: args | "Enum", u :: args =>
    let raw ← ((← tagged u "UserType").getObjVal? "id").toOption
    let tag ← (V1.magnitudeOfJson raw).toOption
    guard (tag < 2^256)
    return ⟨name,tag,← args.mapM reference,[]⟩
  | "NonZero", [a] => return ⟨name,0,[← reference a],[]⟩
  | "BoundedInt", [a,b] =>
    guard ([a,b].all fun x => (V1.certFields x "bound" ["Value"]).isOk)
    return ⟨name,0,[],[← V1.valueArg a,← V1.valueArg b]⟩
  | _, [] => return ⟨name,0,[],[]⟩
  | _, _ => none

/-- Check the entire finite type tree, including explicit flags at inner
declarations. Use the same depth and expansion bounds as automatic typing. -/
def eligible (p : V1.Sierra) (op : Op) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | depth+1, budget, n =>
    match (p.types.lookup n).bind key, V1.Automatic.domain p n with
    | some k, some t =>
      V1.Automatic.propertiesMatch p n &&
      (V1.Automatic.properties p n == some [true,true,true,t.cells.isEmpty] ||
        (op == .rename && V1.Automatic.properties p n == some [true,false,false,t.cells.isEmpty])) &&
      p.sizes.lookup n == some ⟨t.cells.length,true⟩ &&
      budget > 0 && k.args.length ≤ budget &&
      (p.types.all fun (i,other) =>
        i == n || k.name != other.generic || key other != some k) &&
      k.args.all (eligible p op depth (budget / k.args.length))
    | _, _ => false

/-- The same layout checks when both dropping and copying are required. -/
def unrestricted (p : V1.Sierra) : Nat → Nat → Nat → Bool := eligible p .dup

/-- The actual interpreter accepts exactly this operand and preserves
the same nominal type at every output position. -/
def signature (p : V1.Sierra) (d : V1.Decl) (s : Spec) : Bool :=
  (V1.Automatic.ruleFor p d (impl s.op)).any fun r =>
    decide (r.inputs = [s.ty] ∧ r.outputs = [result s.op s.ty])

/-- Declaration, type permissions and physical bounds required for one
FP-relative argument in the standalone frame. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (s : Spec) : Prop :=
  d.generic = name s.op ∧ d.args.mapM reference = some [s.id] ∧
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
  V1.Automatic.domain p s.id = some s.ty ∧ p.typeSize s.id = some s.ty.cells.length ∧
  s.ty.cells.length ≤ maxTypeSize ∧ (p.sizes.map Prod.fst).Nodup ∧
  eligible p s.op 64 4096 s.id ∧ signature p d s

instance (p : V1.Sierra) (d : V1.Decl) (s : Spec) : Decidable (Declared p d s) := by
  unfold Declared
  infer_instance

private def findSpec (p : V1.Sierra) (d : V1.Decl) : Option Spec := do
  let k ← inventory.find? (fun k => name k == d.generic)
  let [id] ← d.args.mapM reference | none
  return ⟨k,id,← V1.Automatic.domain p id⟩

/-- Resolve one declaration without accepting an alias of a supported builder. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Spec := do
  let s ← findSpec p d
  if Declared p d s ∧ p.implFor d ctx = some (impl s.op) then some s else none

variable {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {s : Spec}

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d s) :
    p.implFor d ctx = some (impl s.op) := by
  obtain ⟨k,id,t⟩ := s
  obtain ⟨n,args⟩ := d
  have eq : n = name k := hd.1
  subst n
  cases k <;> rfl

private theorem found (hd : Declared p d s) : findSpec p d = some s := by
  obtain ⟨k,id,t⟩ := s
  have hn := hd.1
  have ha := hd.2.1
  have ht := hd.2.2.2.2.1
  unfold findSpec
  rw [hn,ha]
  cases k <;> simp [inventory,name,ht]

theorem resolve_iff : resolve p d ctx = some s ↔ Declared p d s := by
  unfold resolve
  constructor
  · intro ok
    obtain ⟨k,_,res⟩ := Option.bind_eq_some_iff.mp ok
    split at res
    · cases res
      exact (by assumption : Declared p d s ∧ p.implFor d ctx = some (impl s.op)).1
    · cases res
  · intro hd
    simp [found hd,hd,selected ctx hd]

/-- A legal input always exists. The proof uses the semantic domain, including
all relations between the cells. -/
theorem inhabited (s : Spec) : ∃ v, s.ty.Valid v := by
  obtain ⟨_,h⟩ := Typed.inhabited [s.ty]
  obtain ⟨v,_,hv⟩ := oneValid h
  exact ⟨v,hv⟩


/-- Direct dependencies of a nominal declaration, after decoding its generic arguments. -/
def dependencies (p : V1.Sierra) (n : Nat) : Option (List Nat) :=
  ((p.types.lookup n).bind key).map (·.args)

/-- All immediate and nested concrete type arguments of the declaration. -/
inductive Member (p : V1.Sierra) (root : Nat) : Nat → Prop where
  /-- The declared operand type itself. -/
  | here : Member p root root
  /-- One more type argument, including an enum variant or wrapped type. -/
  | child {n m : Nat} (parent : Member p root n)
      (ref : (dependencies p n).any (·.contains m)) :
      Member p root m

private theorem subtree {n : Nat} (hd : Declared p d s) (h : Member p s.id n) :
    ∃ depth budget, eligible p s.op depth budget n := by
  induction h with
  | here =>
    obtain ⟨_, _, _, _, _, _, _, _, ok, _⟩ := hd
    exact ⟨_, _, ok⟩
  | child _ ref ih =>
    obtain ⟨args, decoded, mem⟩ := (Option.any_eq_true ..).mp ref
    obtain ⟨k, found, rfl⟩ := Option.map_eq_some_iff.mp decoded
    obtain ⟨depth, budget, ok⟩ := ih
    cases depth with
    | zero => contradiction
    | succ depth =>
      rw [eligible, found] at ok
      split at ok
      next _ _ eq _ =>
        cases eq
        exact ⟨depth, _, List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
          (List.contains_iff_mem.mp mem)⟩
      next => contradiction

/-- The whole tree must be storable and sized correctly. A linear
member forces a one-to-one rename, even when several levels deep. -/
theorem permitted {n : Nat} (hd : Declared p d s) (h : Member p s.id n) :
    ∃ t, V1.Automatic.domain p n = some t ∧ V1.Automatic.propertiesMatch p n ∧
      (V1.Automatic.properties p n = some [true,true,true,t.cells.isEmpty] ∨
        s.op = .rename ∧ V1.Automatic.properties p n = some [true,false,false,t.cells.isEmpty]) ∧
      p.sizes.lookup n = some ⟨t.cells.length,true⟩ := by
  obtain ⟨depth, budget, ok⟩ := subtree hd h
  cases depth with
  | zero => contradiction
  | succ depth =>
    rw [eligible] at ok
    split at ok
    next _ t _ dom =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨props, flags⟩, size⟩, _⟩, _⟩, _⟩, _⟩ := ok
      exact ⟨t, dom, props, flags, size⟩
    next => contradiction

/-- A value with a protected component occurs exactly once on output,
including when the top-level type looks identical to a copyable type. -/
theorem preserve_linear {n : Nat} (hd : Declared p d s) (h : Member p s.id n)
    (z : Bool) (linear : V1.Automatic.properties p n = some [true,false,false,z])
    {α : Type} (v : α) : s.op = .rename ∧ result s.op v = [v] := by
  obtain ⟨_, _, _, flags, _⟩ := permitted hd h
  rcases flags with free | ⟨same, _⟩
  · simp [linear] at free
  · exact ⟨same, by rw [same]; rfl⟩

variable {xs : List (Packet Felt)} {a : Effect Felt} {rules : String}

/-- Compute the mathematical result for a versioned declaration and a legal argument. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List (Packet Felt)) : Option (Effect Felt) := do
  let s ← resolve p d ctx
  if rules = version then predict s.op s.id s.ty xs else none

/-- Check all output cells, including arity at both levels of the representation. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List (Packet Felt)) (a : Effect Felt) : Bool :=
  decide (expected rules p d ctx xs = some a)

private theorem checked : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ s, Declared p d s ∧ predict s.op s.id s.ty xs = some a := by
  rw [check, decide_eq_true_eq]
  simp only [expected, Option.bind_eq_bind, Option.bind_eq_some_iff, resolve_iff]
  constructor
  · rintro ⟨s, hd, pred⟩
    split at pred
    · exact ⟨by assumption, s, hd, pred⟩
    · contradiction
  · rintro ⟨rfl, s, hd, pred⟩
    exact ⟨s, hd, by simp [pred]⟩

private theorem sem_eq (k : Op) (R : RunContext) : (impl k).sem R = sem k := by
  cases k <;> rfl

/-- Exact correspondence with the selected Sierra relation at this
specialization, including the entire input domain and value multiplicity. -/
theorem check_iff (R : RunContext) : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ s, Declared p d s ∧ p.implFor d ctx = some (impl s.op) ∧
      xs.map Prod.fst = [s.id] ∧ Typed [s.ty] (xs.map Prod.snd) ∧
      a.outputs.map Prod.fst = result s.op s.id ∧
      ((impl s.op).sem R).rel (erase a).branch (xs.map Prod.snd) (erase a).outputs := by
  rw [checked]
  constructor
  · rintro ⟨v, s, hd, pred⟩
    rw [typed_iff] at pred
    exact ⟨v, s, hd, selected ctx hd, by rw [sem_eq]; exact pred⟩
  · rintro ⟨v, s, hd, _, rel⟩
    rw [sem_eq] at rel
    exact ⟨v, s, hd, (typed_iff ..).mpr rel⟩

/-- Independently calculated whole-value results agree with the executable evaluator. -/
theorem evaluator (k : Op) (v : Sierra.Value) (R : RunContext) (fresh : Felt) :
    let a := answer k v
    Exact ((impl k).sem R) [v] a ∧
    Executable.run R fresh (impl k) [v] = some (a.branch, a.outputs) := by
  refine ⟨by rw [sem_eq]; exact exact_result k v, ?_⟩
  cases k <;> rfl

/-- Agreement with the typed interpreter, which also preserves the
concrete type of a non-flat value at every result position. -/
theorem typed_execution (hd : Declared p d s) (pred : predict s.op s.id s.ty xs = some a) :
    ∃ r, V1.Automatic.ruleFor p d (impl s.op) = some r ∧ r.inputs = [s.ty] ∧
      r.outputs = [result s.op s.ty] ∧
      r.eval (xs.map Prod.snd) = ((erase a).branch, (erase a).outputs) ∧
      Typed (result s.op s.ty) (erase a).outputs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,sig⟩ := hd
  obtain ⟨r, used, shape⟩ := (Option.any_eq_true ..).mp sig
  obtain ⟨args, results⟩ := of_decide_eq_true shape
  obtain ⟨v, rfl, hv, rfl⟩ := predict_iff.mp pred
  rw [erase_effect]
  have typedArg : Typed [s.ty] [v] := .cons hv .nil
  obtain ⟨_, _, _, valid⟩ := r.valid _ (args.symm ▸ typedArg)
  have rel := (valid ⟨fun _ => none, 0⟩).2.2
  rw [sem_eq] at rel
  obtain ⟨b, ys⟩ := ((exact_result s.op v).iff _ _).mp rel
  exact ⟨r, used, args, results, Prod.ext b ys, typed s.op hv⟩


private theorem builder_eq (k : Op) (target : Int) : (impl k).build target = builder k := by
  cases k <;> rfl

private theorem empty_code {k : Op} {rs : List RefExpr} {c : Compiled}
    (h : builder k rs = some c) : c.code = [] := by
  match rs with
  | [r] => rw [built] at h; cases h; rfl
  | [] | _ :: _ :: _ => cases k <;> cases h

/-- Any execution of the actual builder under its ordinary setting is
stationary and produces the claimed outputs. Even the exit follows from
the empty code, without assuming that a trace has reached the boundary. -/
theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {u t : Registers}
    (ok : check rules p d ctx xs a) (chosen : p.implFor d ctx = some i)
    (lower : i.build T rs = some c) (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem u (xs.map Prod.snd))
    (run : RunIn mem (InRange u.pc c.size) steps u t) :
    steps = 0 ∧ t = u ∧ c.code = [] ∧
      c.Outcome (i.sem ⟨mem, limit⟩) mem u t steps (xs.map Prod.snd)
        (erase a).branch (erase a).outputs := by
  obtain ⟨_, s, hd, pred⟩ := checked.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  obtain ⟨v, rfl, _, rfl⟩ := predict_iff.mp pred
  rw [erase_effect]
  have empty := empty_code (builder_eq s.op T ▸ lower)
  have out (pc : Nat) : ¬ InRange u.pc c.size pc := by
    simp [InRange, Compiled.size, empty, codeSize_nil]
  obtain ⟨stopped, same⟩ := run.stop (out _)
  obtain ⟨b, ys, res⟩ := Impl.direct_sound (i := impl s.op) (by cases s.op <;> rfl)
    (by cases s.op <;> rfl) lower limit mem u t steps _ setting run (out _)
  have rel : ((impl s.op).sem ⟨mem, limit⟩).rel b [v] ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := res
    exact h
  obtain ⟨rfl, rfl⟩ := ((evaluator s.op v ⟨mem, limit⟩ 0).1.iff _ _).mp rel
  exact ⟨stopped, same, empty, res⟩

/-- Actual lowering at a fixed standalone frame. Both the memory and
references are specified for the input, including when it occupies zero cells. -/
def Realized (k : Op) (v : Sierra.Value) : Prop :=
  let u := start v.length
  let rs := [slots v.length]
  ∃ c, (impl k).build 1000 rs = some c ∧ c.code = [] ∧
    RunIn (image v) (InRange u.pc c.size) 0 u u ∧ ¬ InRange u.pc c.size u.pc ∧
    ∀ limit, c.Setting ((impl k).sem ⟨image v, limit⟩) rs (image v) u [v] ∧
      c.Outcome ((impl k).sem ⟨image v, limit⟩) (image v) u u 0 [v]
        (answer k v).branch (answer k v).outputs

theorem realized (hd : Declared p d s) {v : Sierra.Value} (hv : s.ty.Valid v) :
    Realized s.op v := by
  obtain ⟨_,_,_,_,_,_,width,_,_,_⟩ := hd
  obtain ⟨c, lower, code, run, exit, ready, res⟩ :=
    constructed s.op v (by rw [hv.good.length]; exact Nat.le_trans width (by decide))
  rw [← builder_eq s.op 1000] at lower
  refine ⟨c, lower, code, run, exit, fun limit => ?_⟩
  rw [sem_eq]
  exact ⟨ready, res⟩

/-- A checked claim determines all evaluator results and output domains
and has a concrete standalone execution of the selected implementation. -/
theorem check_sound (ok : check rules p d ctx xs a) :
    ∃ s v, Declared p d s ∧ p.implFor d ctx = some (impl s.op) ∧
      xs = [(s.id,v)] ∧ s.ty.Valid v ∧ a = effect s.op s.id v ∧ Realized s.op v ∧
      (∀ R fresh, Exact ((impl s.op).sem R) (xs.map Prod.snd) (erase a) ∧
        Executable.run R fresh (impl s.op) (xs.map Prod.snd) =
          some ((erase a).branch, (erase a).outputs)) ∧
      ∃ r, V1.Automatic.ruleFor p d (impl s.op) = some r ∧ r.inputs = [s.ty] ∧
        r.outputs = [result s.op s.ty] ∧
        r.eval (xs.map Prod.snd) = ((erase a).branch, (erase a).outputs) ∧
        Typed (result s.op s.ty) (erase a).outputs := by
  obtain ⟨_, s, hd, pred⟩ := checked.mp ok
  obtain ⟨v, rfl, hv, rfl⟩ := predict_iff.mp pred
  exact ⟨s,v,hd,selected ctx hd,rfl,hv,rfl,realized hd hv,
    by rw [erase_effect]; exact evaluator s.op v,
    typed_execution hd pred⟩

/-- No legal operand of the checked specialization is omitted. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d s) {v : Sierra.Value}
    (hv : s.ty.Valid v) :
    p.implFor d ctx = some (impl s.op) ∧
    check version p d ctx [(s.id,v)] (effect s.op s.id v) ∧ Realized s.op v :=
  ⟨selected ctx hd, checked.mpr ⟨rfl, s, hd, predict_iff.mpr ⟨v,rfl,hv,rfl⟩⟩, realized hd hv⟩

end HairyCairoChecker.Math.Structural
