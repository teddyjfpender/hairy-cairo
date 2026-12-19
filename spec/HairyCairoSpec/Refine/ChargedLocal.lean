import HairyCairoSpec.Refine.ChargedCalls

/-! # Local variables with no observable initial contents

Sierra allocation permits every tuple of the requested size. Reserve a
tagged one-cell internal type for uninitialized storage. Its cell contains
the entire field. The observer ignores only such slots. No ordinary
instruction or call may see them, even if its input list is otherwise
well typed. -/

namespace HairyCairoSpec.Refine.Charged.Network

open Sierra TypedFlow

/-- The tag is the exact Uninitialized declaration. The width deliberately
contains all residues and cannot be produced by an ordinary integer type. -/
def slot (id : Nat) : Ty := .mk (some id) [.word 252]

/-- A readable argument cannot be an uninitialized slot. -/
def readable (t : Ty) : Bool := t.cells != [.word 252]

/-- Both executions may choose unrelated values at uninitialized slots. -/
def Agree (T : Env Ty) (V W : Env Value) : Prop :=
  ∀ {x t}, T.find? x = some t → readable t → V.find? x = W.find? x

variable {T : Env Ty} {V W : Env Value} {x id : Nat} {t : Ty} {v w : Value}
  {xs : List Nat} {ts : List Ty} {vs : List Value}

theorem Agree.refl : Agree T V V := fun _ _ => rfl

theorem Agree.drop (same : Agree T V W) (args : List Nat) :
    Agree (T.drop args) (V.drop args) (W.drop args) := by
  intro y u hy read
  rw [Env.find?_drop] at hy ⊢
  rw [Env.find?_drop]
  split
  · rfl
  · rename_i h
    simp only [h] at hy
    exact same hy read

theorem Agree.set (same : Agree T V W) (name : Nat) (ty : Ty) (value : Value) :
    Agree (T.set name ty) (V.set name value) (W.set name value) := by
  intro y u hy read
  simp only [Env.find?_set] at hy ⊢
  split
  · rfl
  · rename_i h
    simp only [h,ite_false] at hy
    exact same hy read

theorem Agree.alloc (same : Agree T V W) :
    Agree (T.set x (slot id)) (V.set x v) (W.set x w) := by
  intro y u hy read
  simp only [Env.find?_set] at hy ⊢
  split
  · rename_i h
    simp only [h,ite_true] at hy
    cases hy
    cases read
  · rename_i h
    simp only [h,ite_false] at hy
    exact same hy read

theorem Agree.setAll (same : Agree T V W) (len : vs.length = ts.length) :
    Agree (T.setAll xs ts) (V.setAll xs vs) (W.setAll xs vs) := by
  induction xs generalizing T V W ts vs with
  | nil => exact same
  | cons x xs ih =>
    cases ts <;> cases vs <;> simp at len
    · exact same
    · exact ih (same.set _ _ _) len

theorem Agree.get (same : Agree T V W) : ∀ {args : List Nat} {us : List Ty},
    T.get args = some us → us.all readable → V.get args = W.get args
  | [], _, _, _ => rfl
  | x::xs, _, ht, ok => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ht
    obtain ⟨t, ht, _, hts, rfl⟩ := ht
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have rest := Agree.get same (args := xs) hts ok.2
    simp only [Env.get] at rest
    simp only [Env.get,List.mapM_cons,same ht ok.1,rest]

/-- Every residue, including zero, is a permitted initial value. -/
theorem slot_any (a : Felt) : (slot id).Valid [a] :=
  .cons (Nat.lt_trans a.isLt (by decide : PRIME < 2^252)) .nil

/-- Inversion at the actual allocation. The continuation must be exact
for every possible choice of the uninitialized cell. -/
theorem allocation {P : Nat → Option PStmt} {i : Nat} {render : Felt → List Value}
    (hp : OutcomeSteps.Next P i (allocLocal 1) [] [x])
    (tail : ∀ a, Exact P (i+1) ((V.drop []).set x [a]) render) :
    Exact P i V render := by
  have inv : ∀ {b outs}, (allocLocal 1).rel b [] outs → ∃ a, b = 0 ∧ outs = [[a]] := by
    rintro _ _ ⟨rfl,_,v,rfl,hv⟩
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hv
    exact ⟨a,rfl,rfl⟩
  constructor
  · intro H bad
    cases bad with
    | here code got fail =>
      cases Option.some.inj (code.symm.trans hp)
      cases Option.some.inj got
      exact fail rfl
    | invoke code got _ other branch _ bad =>
      cases Option.some.inj (code.symm.trans hp)
      cases Option.some.inj got
      obtain ⟨a,rfl,rfl⟩ := inv other
      cases Option.some.inj branch
      exact (tail a).safe H bad
    | _ => simp [OutcomeSteps.Next] at hp; simp [hp] at *
  · intro H vs
    constructor
    · intro result
      cases result with
      | invoke code got _ other branch _ done =>
        cases Option.some.inj (code.symm.trans hp)
        cases Option.some.inj got
        obtain ⟨a,rfl,rfl⟩ := inv other
        cases Option.some.inj branch
        exact ((tail a).exact H _).mp done
      | _ => simp [OutcomeSteps.Next] at hp; simp [hp] at *
    · intro result
      exact .invoke (b := 0) (vals := []) (outs := [[0]]) hp rfl rfl
        ⟨rfl,rfl,[0],rfl,rfl⟩ rfl rfl (((tail 0).exact H _).mpr result)

end HairyCairoSpec.Refine.Charged.Network
