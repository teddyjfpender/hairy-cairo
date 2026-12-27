import HairyCairoSpec.Refine.MathNarrowing
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Sqrt

/-! # One-sided unsigned downcasts in the operand and join layouts

Both layouts have the exact ten words, jump displacement and references
of the checked artifacts. No value supplied by the less-than hint is trusted.
-/

namespace HairyCairoSpec.Refine.MathDowncast

open Casm Sierra MathUnsigned Math.Narrowing MathNarrowing
open LocalWitness (pointer checkedAt)

/-- The initial RC argument, or the RC argument materialized at a join. -/
inductive Layout where
  /-- RC at FP−4. -/
  | initial
  /-- RC at AP−3. -/
  | joined
  deriving Repr, DecidableEq

/-- Address of the pointer, before the two AP increments. -/
def Layout.rc : Layout → CellRef
  | .initial => ⟨.fp, -4⟩
  | .joined => ⟨.ap, -3⟩

/-- The source integer is the final scalar parameter. -/
def refs (l : Layout) : List RefExpr := [[.deref l.rc], [.deref ⟨.fp, -3⟩]]

private def choice (l : Layout) (dst : Nat) : Choice :=
  let v : CellRef := ⟨.fp, -3⟩
  { start := [], flag := tmp 0, inc := true
    ok := ⟨[plus (tmp 1) v (.imm (2^128 - (dst : Int))), atPtr (tmp 1) l.rc 0],
      [rcNext l.rc 0, [.deref v]]⟩
    fail := ⟨[diff (tmp 1) v (.imm dst), atPtr (tmp 1) l.rc 0], [rcNext l.rc 0]⟩ }

/-- The actual compiled fragment, including the relative failure target. -/
def compiled (l : Layout) (dst : Nat) : Compiled :=
  let a := choice l dst
  ⟨a.code 17, [a.success, a.failure 17], 1, some (l.rc, 0)⟩

theorem build (l : Layout) (dst : Nat) :
    downcastImpl dst 17 (refs l) = some (compiled l dst) := by cases l <;> rfl

/-- The precise bounded integer in the one consumed RC cell. -/
def columns (dst : Nat) : Columns := fun mem p x =>
  ∃ y, mem p.val = some y ∧ y.val = word dst x.val ∧ y.val < 2^128

variable {src dst : Nat} {x : Felt}

private theorem shift_val (legal : Legal src dst) :
    (Felt.ofInt (2^128 - (dst : Int))).val = 2^128 - dst := by
  have := two_pow_251_lt_PRIME
  unfold Legal at legal
  rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
  omega

private theorem limit_val (legal : Legal src dst) : (Felt.ofInt dst).val = dst := by
  have := two_pow_251_lt_PRIME
  unfold Legal at legal
  rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 4096 in
private theorem bridge (l : Layout) (dst : Nat) :
    (choice l dst).build 17 (some (l.rc, 0)) 1 = some (compiled l dst) := by
  unfold Choice.build
  have width : codeSize ((choice l dst).code 17) = 10 := rfl
  have valid : ((choice l dst).code 17).all Instr.valid = true := by
    change (downcastCode l.rc 0 ⟨.fp,-3⟩ dst 17).all Instr.valid = true
    cases l <;> rfl
  rw [width, valid, ite_eq_left (by decide)]
  rfl

set_option maxRecDepth 4096 in
private theorem observation (l : Layout) (legal : Legal src dst) :
    (compiled l dst).ImplementsH (observed (downcast src dst) dst 1 (columns dst)) (refs l) := by
  apply Choice.sound (bridge l dst)
  intro mem s vs e _ _ _
  obtain ⟨p, vs, hp, h, rfl⟩ := inputCell (c := l.rc) rfl e.inputs
  obtain ⟨x, ys, hx, tail, rfl⟩ := inputCell (c := ⟨.fp, -3⟩) rfl h
  cases tail
  obtain ⟨p0, x0, a, inside⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at a
  obtain ⟨hp0, hx0⟩ := a
  subst p0 x0
  have fit := legal.2.2
  have := two_pow_251_lt_PRIME
  have next : (rcNext l.rc 0).eval mem s = some [p+1] := by
    rw [rcNext_eval hp, show Felt.ofInt (0 : Nat) = 0 by rfl, Fin.add_zero]
  constructor
  · rintro _ ⟨add, check, _⟩
    have y := read_plus add hx rfl
    have range := check_bound e hp check y
    have eq : (x + Felt.ofInt (2^128 - (dst : Int))).val = x.val + (2^128 - dst) := by
      rw [Felt.val_add_of_lt (by rw [shift_val legal]; omega), shift_val legal]
    obtain ⟨arm, cell⟩ := forced (b := 0) legal inside range (.inl ⟨rfl, eq⟩)
    have cmp : x.val < dst := by unfold branch at arm; split at arm <;> omega
    refine ⟨[[p+1],[x]], ?_, p, x, rfl, ?_, _, read_atPtr check hp y, cell, range⟩
    · simp [choice, evalRefs, next]
      simp [RefExpr.eval, CellExpr.eval, hx]
    · rw [answer_eq, ← arm, ite_eq_left cmp]; rfl
  · rintro _ ⟨sub, check, _⟩
    have y := read_diff sub hx rfl
    have range := check_bound e hp check y
    have eq : x.val = (x - Felt.ofInt dst).val + dst := by
      have diffEq := exact_diff (x := x) (y := Felt.ofInt dst)
        (by rw [limit_val legal]; have := legal.2.1; omega) range
      rw [limit_val legal] at diffEq
      exact diffEq
    obtain ⟨arm, cell⟩ := forced (b := 1) legal inside range (.inr ⟨rfl, eq⟩)
    have cmp : ¬ x.val < dst := by unfold branch at arm; split at arm <;> omega
    refine ⟨[[p+1]], ?_, p, x, rfl, ?_, _, read_atPtr check hp y, cell, range⟩
    · simp [choice, evalRefs, next]
    · rw [answer_eq, ← arm, ite_eq_right cmp]; rfl

/-- Arbitrary untrusted flags and all terminating executions, including both joins. -/
theorem allExits (l : Layout) (legal : Legal src dst) (p : Felt) (hx : x.val < src) :
    AllExits (compiled l dst) (refs l) (downcast src dst) dst 1 (columns dst) p x :=
  all_of_observed (downcast_exact hx) (observation l legal)

/-- A zero witness at AP is possible precisely when the operand does
not fit. A nonzero witness need not be the literal one. -/
theorem flag (l : Layout) (legal : Legal src dst) {p : Felt} (hx : x.val < src)
    {mem : Memory} {s t : Registers} {n : Nat}
    (entry : (compiled l dst).Setting (downcast src dst) (refs l) mem s [[p],[x]])
    (run : RunIn mem (InRange s.pc (compiled l dst).size) n s t)
    (exit : ¬ InRange s.pc (compiled l dst).size t.pc) :
    ∃ f, mem s.ap = some f ∧ (f = 0 ↔ dst ≤ x.val) := by
  have actual := (allExits l legal p hx _ _ _ _ entry run exit).1
  rw [answer_eq] at actual
  obtain ⟨f, read, state⟩ := selector (bridge l dst) (by decide : 3 ≠ 4) entry run exit actual
  change CellRef.read mem s ⟨.ap,0⟩ = some f at read
  rw [read_ap _ _ _ (by omega)] at read
  exact ⟨f, by simpa using read, state⟩

/-- Every admitted integer has a concrete execution of this exact site,
including the failure path. Each CPU operand is read from one memory. -/
theorem realized (l : Layout) (legal : Legal src dst) (hx : x.val < src) :
    Realized (compiled l dst) (refs l) (downcast src dst) dst 1 (columns dst) x := by
  have prime := two_pow_251_lt_PRIME
  have upper := legal.2.2
  have inner := legal.2.1
  have exactSem := downcast_exact (n := dst) (p := pointer) hx
  have all := allExits l legal pointer hx
  have inputs : ∀ temps checks, evalRefs (frame (compiled l dst) x temps checks) start (refs l) =
      some [[pointer],[x]] := by intros; cases l <;> rfl
  have rc : ∀ temps checks, l.rc.read (frame (compiled l dst) x temps checks) start =
      some pointer := by intros; cases l <;> rfl
  have valid := Choice.valid_of_build (bridge l dst)
  by_cases success : x.val < dst
  · let k := Felt.ofInt (2^128 - (dst : Int))
    have fit : (x + k).val < 2^128 := by
      have hk : k.val = 2^128 - dst := shift_val legal
      rw [Felt.val_add_of_lt (by omega)]
      omega
    exact realize [1, x + k] [x + k] exactSem all (inputs _ _) ⟨l.rc, rfl, rc _ _⟩ (by simpa) valid <|
      Choice.canRun (a := choice l dst) (T := 17) rfl trivial
        (.inl ⟨1, rfl, by decide, ⟨_, rfl, rfl⟩, checkedAt (rc _ _) rfl rfl, trivial⟩)
  · let k := Felt.ofInt dst
    let y := Felt.ofNat' (x.val - dst)
    have actual : y.val = x.val - dst := Nat.mod_eq_of_lt (by omega)
    have fit : y.val < 2^128 := by omega
    have subtract : y + k = x := by
      have hk : k.val = dst := limit_val legal
      apply Fin.ext
      rw [Felt.val_add_of_lt (by omega)]
      omega
    exact realize [0,y] [y] exactSem all (inputs _ _) ⟨l.rc, rfl, rc _ _⟩ (by simpa) valid <|
      Choice.canRun (a := choice l dst) (T := 17) rfl trivial
        (.inr ⟨rfl, ⟨x, rfl, congrArg some subtract⟩, checkedAt (rc _ _) rfl rfl, trivial⟩)

end HairyCairoSpec.Refine.MathDowncast
