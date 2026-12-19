import HairyCairoSpec.Refine.MathNarrowing
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Sqrt

/-! # One-sided unsigned downcasts in the operand and join layouts

Both layouts have the exact ten words, jump displacement and references
of the checked artifacts. No value supplied by the less-than hint is trusted.
-/

namespace HairyCairoSpec.Refine.MathDowncast

open Casm Sierra MathUnsigned Math.Narrowing MathNarrowing
open LocalWitness (pointer)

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

private def header (l : Layout) (pc : Fin 10) : Felt :=
  Felt.ofInt ((wordsOf (compiled l 256).code)[pc.val]'pc.isLt)

private def instr (l : Layout) (i : Fin 6) : Instruction :=
  ((compiled l 256).code[i.val]'i.isLt).repr.1

private def cursor : Layout → Nat
  | .initial => 64
  | .joined => 68

private theorem outside (l : Layout) (n : Nat) :
    ∀ br ∈ (compiled l n).branches,
      ¬ InRange 0 (compiled l n).size (br.exit.pc 0 (compiled l n).size) := by
  intro br member
  change br ∈ [(choice l n).success, (choice l n).failure 17] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by decide : ¬ InRange 0 10 10)
  · exact (by decide : ¬ InRange 0 10 17)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Every admitted integer has a concrete execution of this exact site,
including the failure path. Each CPU operand is read from one memory. -/
theorem realized (l : Layout) (legal : Legal src dst) (hx : x.val < src) :
    Realized (compiled l dst) (refs l) (downcast src dst) dst 1 (columns dst) x := by
  have prime := two_pow_251_lt_PRIME
  have upper := legal.2.2
  have inner := legal.2.1
  have short : (wordsOf (compiled l dst).code).length ≤ 64 := (by decide : 10 ≤ 64)
  have exactSem := downcast_exact (n := dst) (p := pointer) hx
  have all := allExits l legal pointer hx
  have inputs : ∀ temps checks, evalRefs (frame (compiled l dst) x temps checks) start (refs l) =
      some [[pointer],[x]] := by intros; cases l <;> rfl
  have rc : ∀ temps checks, l.rc.read (frame (compiled l dst) x temps checks) start =
      some pointer := by intros; cases l <;> rfl
  by_cases success : x.val < dst
  · let k := Felt.ofInt (2^128 - (dst : Int))
    have fit : (x + k).val < 2^128 := by
      have hk : k.val = 2^128 - dst := shift_val legal
      rw [Felt.val_add_of_lt (by omega)]
      omega
    refine realize [1, x + k] [x + k] exactSem all short (outside l dst) (inputs _ _)
      ⟨l.rc, rfl, rc _ _⟩ (by simpa) ?_
    refine ⟨⟨10, 73, 68⟩, 3, ?_, (by decide : ¬ InRange 0 10 10)⟩
    change RunIn _ (InRange 0 10) _ _ _
    refine .step (t := ⟨7,72,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header .initial 0) (i := instr .initial 0)
        (o := ⟨1, 0, Felt.ofInt 7, none⟩) (dstA := 71) (op0A := 67) (op1A := 1)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨9,73,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header .initial 7) (i := instr .initial 4)
        (o := ⟨x + k, x, k, some (x + k)⟩) (dstA := 72) (op0A := 65) (op1A := 8)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨10,73,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header l 9) (i := instr l 5)
        (o := ⟨x + k, pointer, x + k, some (x + k)⟩) (dstA := 72) (op0A := cursor l) (op1A := 128)
        rfl ?_ ?_ ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
      all_goals cases l <;> first | rfl | trivial
    exact .done _
  · let k := Felt.ofInt dst
    let y := Felt.ofNat' (x.val - dst)
    have actual : y.val = x.val - dst := Nat.mod_eq_of_lt (by omega)
    have fit : y.val < 2^128 := by omega
    have subtract : y + k = x := by
      have hk : k.val = dst := limit_val legal
      apply Fin.ext
      rw [Felt.val_add_of_lt (by omega)]
      omega
    refine realize [0,y] [y] exactSem all short (outside l dst) (inputs _ _)
      ⟨l.rc, rfl, rc _ _⟩ (by simpa) ?_
    refine ⟨⟨17,73,68⟩, 4, ?_, (by decide : ¬ InRange 0 10 17)⟩
    change RunIn _ (InRange 0 10) _ _ _
    refine .step (t := ⟨2,72,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header .initial 0) (i := instr .initial 0)
        (o := ⟨0, 0, Felt.ofInt 7, none⟩) (dstA := 71) (op0A := 67) (op1A := 1)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨4,73,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header .initial 2) (i := instr .initial 1)
        (o := ⟨x, y, k, some (y + k)⟩) (dstA := 65) (op0A := 72) (op1A := 3)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some subtract) rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨5,73,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header l 4) (i := instr l 2)
        (o := ⟨y, pointer, y, some y⟩) (dstA := 72) (op0A := cursor l) (op1A := 128)
        rfl ?_ ?_ ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
      all_goals cases l <;> first | rfl | trivial
    refine .step (t := ⟨17,73,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header .initial 5) (i := instr .initial 3)
        (o := ⟨0, 0, Felt.ofInt 12, some (Felt.ofInt 12)⟩) (dstA := 67) (op0A := 67) (op1A := 6)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    exact .done _

end HairyCairoSpec.Refine.MathDowncast
