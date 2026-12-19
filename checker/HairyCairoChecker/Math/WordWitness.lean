import HairyCairoSpec.Refine.MathWordWitness
import HairyCairoChecker.Math.ScalarConstant
import HairyCairoChecker.SierraCasm.Guarantees

/-! # Declaration-scoped word witness production

This row is for raw production. The executable Sierra evaluator chooses one
member of the family. Agreement of every permitted output with that choice
requires actual verification and is never inferred from the row.
-/

namespace HairyCairoChecker.Math.WordWitness

open HairyCairoSpec HairyCairoSpec.Math.WordWitness HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1 MathWordWitness MathUnsigned

/-- One generic ID with no generic arguments. -/
def name := "u128_to_u32_guarantees"

/-- Both nominal IDs, including the unique type of each of the four tokens. -/
structure Signature where
  /-- Plain u128. -/
  input : Nat
  /-- Linear BoundedIntGuarantee<0,4294967295>. -/
  token : Nat
  deriving DecidableEq, Repr

private def endpoints := fun xs : List Lean.Json => xs.mapM V1.valueArg == some [0,2^32 - 1]

private def single (a : Lean.Json) := a.getObj?.toOption.any fun obj => obj.size == 1

/-- Exact integer type, guarantee bounds, widths, declared permissions
and agreement with the automatic token lookup. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Prop :=
  d.generic = name ∧ d.args = [] ∧ (p.types.map Prod.fst).Nodup ∧
    (p.declared.map Prod.fst).Nodup ∧ s.input ≠ s.token ∧
    Automatic.uniqueType p "u128" V1.valueArg [] = some s.input ∧
    ScalarConstant.Scalar p s.input (.word false 128) ∧
    Automatic.wordToken p = some s.token ∧
    Bounded.ScalarAt p s.token "BoundedIntGuarantee" false endpoints ∧
    (p.types.lookup s.token).any (fun t => t.generic == "BoundedIntGuarantee" &&
      endpoints t.args && t.args.all single) = true

instance (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Decidable (Declared p d s) := by
  unfold Declared Bounded.ScalarAt
  infer_instance

variable {p : V1.Sierra} {d : V1.Decl} {sig : Signature} {ctx : ImplCtx}
  {rules : String} {xs : List Sierra.Value} {a : Answer} {x : Felt} {w : Words PRIME}

/-- Actual registry reduction in any context, also for compact products. -/
theorem selected (context : ImplCtx) (h : Declared p d sig) :
    p.implFor d context = some .wordWitness := by
  obtain ⟨id,args⟩ := d
  obtain ⟨rfl,rfl,_⟩ := h
  change some (if p.compactProducts && Impl.wordWitness == .verifyMul then
    Impl.compactMul else .wordWitness) = some .wordWitness
  cases p.compactProducts <;> rfl

/-- Resolve the precise declaration and its input and output type IDs. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (context : ImplCtx) : Option Signature := do
  guard (d.generic == name)
  let s := Signature.mk (← Automatic.uniqueType p "u128" V1.valueArg []) (← Automatic.wordToken p)
  if Declared p d s ∧ p.implFor d context = some .wordWitness then some s else none

theorem resolve_iff : resolve p d ctx = some sig ↔ Declared p d sig := by
  constructor
  · intro ok
    simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,ok⟩ := ok
    split at ok
    next legal => cases ok; exact legal.1
    next => contradiction
  · intro h
    have h' := h
    obtain ⟨g,_,_,_,_,u,_,t,_⟩ := h
    rcases sig with ⟨i,j⟩
    simp [resolve,g,u,t,h',selected ctx h',guard]

/-- Test the whole claimed raw answer, including branch and all groups. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (context : ImplCtx)
    (vals : List Sierra.Value) (out : Answer) : Bool :=
  rules == version && (resolve p d context).isSome && allows vals out

theorem check_iff (R : RunContext) : check rules p d ctx xs a ↔
    rules = version ∧ (∃ s, Declared p d s) ∧ p.implFor d ctx = some .wordWitness ∧
    (Impl.wordWitness.sem R).pre xs ∧ (Impl.wordWitness.sem R).rel a.branch xs a.outputs := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists,resolve_iff,
    MathWordWitness.raw_iff]
  constructor
  · rintro ⟨⟨rfl,⟨s,h⟩⟩,pre,rel⟩
    exact ⟨rfl,⟨s,h⟩,selected ctx h,pre,rel⟩
  · exact fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.2⟩

/-- The raw checker accepts precisely the realizable local machine outcomes. -/
theorem family (h : Declared p d sig) :
    check version p d ctx [[x]] (answer w) ↔ Realized x w := by
  rw [realized_iff]
  simp [check,resolve_iff.mpr h,allows,MathWordWitness.decode,answer]


/-- The implementation's bit-shift evaluator chooses the independent
division-based result. This fact alone does not constrain a prover's hints. -/
theorem evaluator (R : RunContext) (fresh : Felt) (hx : x.val < 2^128) :
    Executable.run R fresh .wordWitness [[x]] = some (0,(answer (canonical x)).outputs) := by
  let f := fun i : Nat => Felt.ofNat' ((x.val >>> i) % 2^32)
  let z : Words PRIME := ⟨f 0,f 32,f 64,f 96⟩
  let k := Felt.ofInt (2^32)
  have same : z = canonical x := by
    unfold z canonical HairyCairoSpec.Math.WordWitness.split
    congr 1 <;> apply Fin.ext
    all_goals
      dsimp only [f]
      rw [Felt.val_ofNat',Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2^32 < PRIME))]
      rfl
  have law : x = ((z.d * k + z.c) * k + z.b) * k + z.a :=
    packed_iff.mpr (show Raw x z by rw [same]; exact split_raw (by decide) hx)
  have code : Executable.step R fresh .wordWitness [[x]] =
      if h : x.val < 2^128 ∧ x = ((z.d * k + z.c) * k + z.b) * k + z.a then
        some ⟨0,(answer z).outputs,⟨x,rfl,h.1⟩,⟨rfl,x,z.a,z.b,z.c,z.d,rfl,rfl,h.2⟩⟩
      else none := rfl
  rw [Executable.run,code,dite_eq_left ⟨hx,law⟩,← same]
  rfl

/-- At an actual invocation, only a checked verifier chain licenses the
immediately strengthened relation. Exported words keep the raw relation. -/
theorem strict_site (md : Meta) {lf i : Nat} {args : List Nat} {bs : List SBranch}
    (hd : Declared p d sig) (statement : p.stmts[i]? = some (.invoke lf args bs))
    (decl : p.libfuncs.lookup lf = some d) :
    strictMeaning p md i = some (.invoke
      (fun _ => if pairedAt p md i then guaranteedWords else wordWitness) args (branchTargets i bs)) := by
  have actual : sourceAt p md i = some (.wordWitness,args,bs) := by
    simp [sourceAt,statement,decl,selected _ hd]
  cases h : pairedAt p md i
  · simp only [strictMeaning,exportsAt,actual,h,↓reduceIte,Bool.not_false]
    exact meaning_of_sourceAt actual
  · simp [strictMeaning,exportsAt,arithmeticMeaning,deferredAt,actual,h,wordDeferred]

/-- The paired typing rule computes the very same ordered cells, with the
same nominal token type in all four positions. -/
theorem paired (id : Nat) (hx : x.val < 2^128) :
    let rule := TypedFlow.produceWords id
    rule.eval [[x]] = (0,(answer (canonical x)).outputs) ∧
    rule.outputs = [List.replicate 4 (.mk (some id) [.word 32])] := by
  let rule := TypedFlow.produceWords id
  have typed : TypedFlow.Typed rule.inputs [[x]] := .cons (.cons hx .nil) .nil
  obtain ⟨_,_,_,legal⟩ := rule.valid _ typed
  obtain ⟨_,_,rel⟩ := legal ⟨fun _ => none,0⟩
  obtain ⟨br,ys⟩ := ((exact_split hx).iff _ _).mp rel
  exact ⟨Prod.ext br ys,rfl⟩

/-- All exiting raw production runs. No restriction is imposed on the
provider of the hint cells or on the physical input dereference. -/
theorem all_exits {target : Int} {rs : List RefExpr} {c : Compiled} {m : Memory}
    {s t : Registers} {n : Nat} (hd : Declared p d sig)
    (built : Impl.wordWitness.build target rs = some c)
    (setting : c.Setting wordWitness rs m s [[x]])
    (run : RunIn m (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ z, check version p d ctx [[x]] (answer z) ∧ Corresponds c m s t n x z := by
  obtain ⟨z,raw,actual⟩ := MathWordWitness.all_exits built setting run exit
  obtain ⟨_,same,hx⟩ := setting.typed
  cases same
  exact ⟨z,(family hd).mpr (constructed hx raw),actual⟩


/-- The proof carried by a coverage row. The execution claim is about the
producer only. A separate pair of implications records exactly what would
be needed to claim a checked integer decomposition. -/
structure Certified (p : V1.Sierra) (d : V1.Decl) (context : ImplCtx) : Prop where
  /-- Unique nominal specialization. -/
  declared : ∃ s, Declared p d s
  /-- Actual dispatch and implementation. -/
  dispatch : p.implFor d context = some .wordWitness ∧
    ∀ target, Impl.wordWitness.build target = wordWitnessImpl
  /-- One real input, with a noncanonical execution that cannot settle. -/
  deferred : ∃ z, Realized 0 z ∧ z ≠ canonical 0 ∧ ¬ Verified z.a
  /-- No unrecognized branch or output shape is admitted. -/
  exact : ∀ R xs a, check version p d context xs a ↔
    (Impl.wordWitness.sem R).pre xs ∧ (Impl.wordWitness.sem R).rel a.branch xs a.outputs
  /-- The independent modular equation is necessary and sufficient. -/
  raw : ∀ x w, check version p d context [[x]] (answer w) ↔ x.val < 2^128 ∧ Raw x w
  /-- Every solution of that equation actually exits, and only these solutions do. -/
  localRun : ∀ x w, check version p d context [[x]] (answer w) ↔ Realized x w
  /-- Every valid input admits the independent little-endian decomposition. -/
  canonicalRun : ∀ x : Felt, x.val < 2^128 → check version p d context [[x]] (answer (canonical x))
  /-- All other outcomes, including noncanonical ones, are covered. -/
  exits : ∀ target rs c m s t n x, Impl.wordWitness.build target rs = some c →
    c.Setting wordWitness rs m s [[x]] →
    RunIn m (InRange s.pc c.size) n s t → ¬ InRange s.pc c.size t.pc →
    ∃ z, check version p d context [[x]] (answer z) ∧ Corresponds c m s t n x z
  /-- Four actual consumer exits are possible exactly for the canonical split. -/
  settlement : ∀ x w, check version p d context [[x]] (answer w) →
    (Verified w.a ∧ Verified w.b ∧ Verified w.c ∧ Verified w.d ↔ w = canonical x)

/-- A resolved declaration discharges the entire raw family. -/
theorem complete (context : ImplCtx) (hd : Declared p d sig) : Certified p d context := by
  have localRun := fun x w => family (x := x) (w := w) (ctx := context) hd
  have raw := fun x w => (localRun x w).trans realized_iff
  refine ⟨⟨sig,hd⟩, ⟨selected context hd, fun _ => rfl⟩, not_unique, ?_, raw, localRun,
    fun _ hx => (raw _ _).mpr ⟨hx,split_raw (by decide) hx⟩,
    fun _ _ _ _ _ _ _ _ => all_exits hd, ?_⟩
  · intro R vals out
    rw [check_iff R]
    exact ⟨fun h => h.2.2.2, fun h => ⟨rfl,⟨sig,hd⟩,selected context hd,h⟩⟩
  · intro v z ok
    have legal := (raw v z).mp ok
    exact settlement legal.1 legal.2

end HairyCairoChecker.Math.WordWitness
