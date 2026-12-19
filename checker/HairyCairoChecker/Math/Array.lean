import HairyCairoSpec.Refine.MathArray
import HairyCairoChecker.Math.Structural

/-! # Single-field allocation and append at a concrete declaration

No array is admitted as an ordinary automatic input. This family checks
the nominal field type and descriptor, the raw effect and the real builder.
Ownership additionally requires the earlier logical heap and reservations.
-/

namespace HairyCairoChecker.Math.Array

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Math.Array MathArray

/-- The only two supported operations. -/
def inventory : List Op := [.allocate,.append]

/-- Exact spelling of the specialization. -/
def name : Op → String
  | .allocate => "array_new"
  | .append => "array_append"

/-- Actual registry implementations. -/
def impl : Op → Impl
  | .allocate => .arrayNew
  | .append => .arrayAppend

/-- Both concrete ids are necessary, including the returned descriptor. -/
structure Signature where
  /-- Operation being specialized. -/
  op : Op
  /-- Unique felt252 declaration. -/
  field : Nat
  /-- Unique Array of that field. -/
  array : Nat
  deriving DecidableEq

/-- No generic or structural fallback. Require independently matching
permissions even when ordinary typing omits the array representation. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Prop :=
  d.generic = name k.op ∧ d.args.mapM Structural.reference = some [k.field] ∧
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧ (p.sizes.map Prod.fst).Nodup ∧
  V1.Automatic.uniqueType p "felt252" V1.typeArg [] = some k.field ∧
  V1.Automatic.uniqueType p "Array" V1.typeArg [k.field] 2 = some k.array ∧
  V1.Automatic.uniqueType p "Array" Structural.reference [k.field] 2 = some k.array ∧
  k.array < 2^64 ∧ k.field ≠ k.array ∧ V1.Automatic.domain p k.array = none ∧
  p.sizes.lookup k.field = some ⟨1,true⟩ ∧ p.sizes.lookup k.array = some ⟨2,true⟩ ∧
  p.declared.lookup k.field = some [true,true,true,false] ∧
  p.declared.lookup k.array = some [true,true,false,false]

instance (p : V1.Sierra) (d : V1.Decl) (k : Signature) : Decidable (Declared p d k) := by
  unfold Declared
  infer_instance

private def parse (d : V1.Decl) : Option Op :=
  if d.generic == "array_new" then some .allocate
  else if d.generic == "array_append" then some .append
  else none

/-- Resolve the exact declaration in the current program. -/
def resolve (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let op ← parse d
  let [field] ← d.args.mapM Structural.reference | none
  let id ← V1.Automatic.uniqueType p "Array" V1.typeArg [field] 2
  let k := Signature.mk op field id
  if Declared p d k then return k else none

variable {p : V1.Sierra} {d : V1.Decl} {k : Signature} {q : Case}

theorem resolve_iff : resolve p d = some k ↔ Declared p d k := by
  constructor
  · intro h
    simp only [resolve, Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    split at h <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    cases h
    assumption
  · intro hd
    have ⟨generic,ref,_,_,_,_,arr,_⟩ := hd
    have op : parse d = some k.op := by rw [parse,generic]; cases k.op <;> rfl
    simp [resolve,op,ref,arr,hd]

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d k) :
    p.implFor d ctx = some (impl k.op) := by
  cases d with
  | mk id args =>
    have eq : id = name k.op := hd.1
    subst id
    cases k.op <;> rfl

/-- A descriptor is storable and non-copyable. No ordinary copy, snapshot
or drop is obtained from this standalone operation proof. -/
theorem permissions (hd : Declared p d k) {a : Lean.Json} (ref : V1.typeArg a = some k.array) :
    p.declared.lookup k.array = some [true,true,false,false] ∧
    V1.Automatic.ruleFor p ⟨"dup",[a]⟩ .dup = none ∧
    V1.Automatic.ruleFor p ⟨"snapshot_take",[a]⟩ .dup = none ∧
    V1.Automatic.ruleFor p ⟨"drop",[a]⟩ .drop = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,outside,_,_,_,flags⟩ := hd
  have blocked (i : Impl) (next : TypedFlow.Ty → Option (TypedFlow.Rule i.sem)) :
      ((V1.typeArg a).bind fun n => (V1.Automatic.domain p n).bind next) = none := by
    simp [ref,outside]
  exact ⟨flags,blocked .dup _,blocked .dup _,blocked .drop _⟩

/-- Preserve the concrete type of every input before erasure. -/
def arguments (k : Signature) : Case → List (Nat × List Felt)
  | .allocate _ => []
  | .append a e x => [(k.array,[a,e]),(k.field,[x])]

/-- Binding of the one nondeterministic choice. Append ignores this parameter. -/
def Matches (fresh : Felt) : Case → Prop
  | .allocate a => fresh = a
  | .append .. => True

private def decode (k : Signature) (fresh : Felt) (args : List (Nat × List Felt)) : Option Case :=
  match k.op, args with
  | .allocate, [] => some (.allocate fresh)
  | .append, [(i,[a,e]),(j,[x])] =>
    if i = k.array ∧ j = k.field then some (.append a e x) else none
  | _, _ => none

private theorem decode_iff {fresh : Felt} {xs : List (Nat × List Felt)} :
    decode k fresh xs = some q ↔
      k.op = q.op ∧ Matches fresh q ∧ xs = arguments k q := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · next op => cases h; exact ⟨op,rfl,rfl⟩
    · next op =>
        split at h <;> try contradiction
        next ids =>
          cases h
          rw [ids.1,ids.2]
          exact ⟨op,trivial,rfl⟩
    · contradiction
  · rintro ⟨op,h,rfl⟩
    cases q with
    | allocate a => change fresh = a at h; simp [decode, op, Case.op, arguments, h]
    | append => simp [decode, op, Case.op, arguments]

private def embed (e : Effect Nat) : Effect Felt :=
  ⟨e.branch,e.outputs.map (·.map Felt.ofNat'),e.words,e.advance,e.steps⟩

private theorem recover (e : Effect Felt) : embed (erase e) = e := by
  have cell (x : Felt) : Felt.ofNat' x.val = x := by
    apply Fin.ext
    rw [Felt.val_ofNat',Nat.mod_eq_of_lt x.isLt]
  have one (v : List Felt) : (v.map Fin.val).map Felt.ofNat' = v := by
    induction v with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,cell,ih]
  have many (vs : List (List Felt)) :
      (vs.map (·.map Fin.val)).map (·.map Felt.ofNat') = vs := by
    induction vs with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,one,ih]
  simp only [embed,erase,many]

/-- Apply the independent natural-number model after checking all nominal tags. -/
def predict (p : V1.Sierra) (d : V1.Decl) (fresh : Felt)
    (xs : List (Nat × List Felt)) : Option (Nat × Effect Felt) := do
  let k ← resolve p d
  let q ← decode k fresh xs
  let e ← run q.choice.val q.op (q.args.map (·.map Fin.val))
  return (k.array,embed e)

/-- The result type id, every raw output word and the full control effect. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (fresh : Felt)
    (xs : List (Nat × List Felt)) (id : Nat) (out : Effect Felt) : Bool :=
  decide (rules = version ∧ predict p d fresh xs = some (id,out))

variable {rules : String} {fresh : Felt} {xs : List (Nat × List Felt)} {id : Nat} {out : Effect Felt}

theorem binding : check rules p d fresh xs id out ↔ rules = version ∧
    ∃ k q, Declared p d k ∧ k.op = q.op ∧ Matches fresh q ∧
      xs = arguments k q ∧ id = k.array ∧ out = q.answer := by
  unfold check
  rw [decide_eq_true_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    obtain ⟨k,selected,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [model,Option.bind_eq_bind,Option.bind_some,Option.pure_def,recover,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨op,choice,args⟩ := decode_iff.mp hq
    exact ⟨k,q,resolve_iff.mp selected,op,choice,args,h.1.symm,h.2.symm⟩
  · rintro ⟨k,q,hd,op,choice,rfl,rfl,rfl⟩
    have decoded : decode k fresh (arguments k q) = some q :=
      decode_iff.mpr ⟨op,choice,rfl⟩
    simp [predict,resolve_iff.mpr hd,decoded,model,recover]

private theorem values (k : Signature) (q : Case) :
    (arguments k q).map Prod.snd = q.args := by cases q <;> rfl

/-- Exact agreement for the interpreter with this hint parameter. The full
Sierra allocation relation still permits every possible parameter. -/
theorem evaluator (ctx : V1.ImplCtx) {i : Impl} (ok : check rules p d fresh xs id out)
    (chosen : p.implFor d ctx = some i) (R : RunContext) :
    let args := xs.map Prod.snd
    (i.sem R).pre args ∧ (i.sem R).rel out.branch args out.outputs ∧
      Executable.run R fresh i args = some (out.branch,out.outputs) := by
  obtain ⟨_,k,q,hd,op,choice,rfl,rfl,rfl⟩ := binding.mp ok
  have hit := selected ctx hd
  rw [op] at hit
  cases Option.some.inj (chosen.symm.trans hit)
  rw [values]
  cases q with
  | allocate a =>
    change fresh = a at choice
    subst fresh
    exact ⟨rfl,⟨rfl,rfl,a,rfl⟩,rfl⟩
  | append a e x => exact ⟨⟨a,e,[x],rfl⟩,⟨rfl,a,e,[x],rfl,rfl⟩,rfl⟩

/-- Every compatible exit of the selected registry builder obeys the exact
effect and the actual memory constraint. No additional hint is used by append. -/
theorem check_casm {ctx : V1.ImplCtx} {i : Impl} {target : Int} {rs : List RefExpr}
    {c : Compiled} {mem : Memory} {s t : Registers} {steps limit : Nat}
    (ok : check rules p d fresh xs id out) (chosen : p.implFor d ctx = some i)
    (hint : d.generic = "array_new" → mem s.ap = some fresh)
    (built : i.build target rs = some c)
    (setting : c.Setting (i.sem ⟨mem,limit⟩) rs mem s (xs.map Prod.snd))
    (trace : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ q : Case, xs.map Prod.snd = q.args ∧ out = q.answer ∧ Exact q rs c mem s t steps := by
  obtain ⟨_,k,q,hd,op,choice,rfl,rfl,rfl⟩ := binding.mp ok
  have hit := selected ctx hd
  rw [op] at hit
  cases Option.some.inj (chosen.symm.trans hit)
  rw [values] at setting
  refine ⟨q,values k q,rfl,all_exits ?_ ?_ ?_ trace exit⟩
  · cases q with
    | allocate a =>
      change fresh = a at choice
      subst fresh
      exact hint (hd.1.trans (congrArg name op))
    | append => trivial
  · cases q <;> exact built
  · cases q <;> exact setting

/-- All field values, all pointer choices and both concrete operations have
real machine witnesses. No assumption of ownership is used by this theorem. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d k) (op : k.op = q.op)
    (choice : Matches fresh q) :
    p.implFor d ctx = some (impl q.op) ∧
    check version p d fresh (arguments k q) k.array q.answer ∧ Realized q :=
  ⟨op ▸ selected ctx hd,binding.mpr ⟨rfl,k,q,hd,op,choice,rfl,rfl,rfl⟩,realized q⟩

/-- Non-vacuous declaration coverage for the raw operation only. The
stronger ownership result is deliberately separate from this evidence. -/
def Certified (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (k : Signature) : Prop :=
  Declared p d k ∧ (∃ q : Case, k.op = q.op ∧ Matches q.choice q) ∧
    ∀ (q : Case) fresh, k.op = q.op → Matches fresh q →
      p.implFor d ctx = some (impl q.op) ∧
      check version p d fresh (arguments k q) k.array q.answer ∧ Realized q

theorem certified (ctx : V1.ImplCtx) (hd : Declared p d k) : Certified p d ctx k := by
  refine ⟨hd,?_,fun _ _ => complete ctx hd⟩
  cases k.op with
  | allocate => exact ⟨.allocate 0,rfl,rfl⟩
  | append => exact ⟨.append 0 0 0,rfl,trivial⟩

end HairyCairoChecker.Math.Array
