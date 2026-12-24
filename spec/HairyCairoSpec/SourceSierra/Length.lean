import HairyCairoSpec.SourceSierra.CutPoint

/-!
# The length of Sierra runs

`Refine.Returns` speaks about finished runs only, so a claim over it says nothing about a program
that never returns. `Runs` describes the beginning of any run, finished or not. A program that goes
on forever has a beginning of every length (`spin_long`), so a bound on the length excludes it.

`Paid` is a check on numbers for the statements: they fall at every step, and a call pays for the
callee and for what follows. `Runs.short` turns it into a bound for every beginning, in every
context and with every permitted libfunc result. A run can still stop early, at a statement whose
relation permits no result. The bound says nothing about that.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext)

/-- **The first `n` statements of a run** from statement `i`, callees included. -/
inductive Runs (P : Nat → Option PStmt) (H : RunContext) : Nat → Nat → Env Value → Prop where
  /-- Nothing has run yet. -/
  | start {i V} : Runs P H 0 i V
  /-- A libfunc, with any permitted result. -/
  | invoke {i V sem args brs b vals outs t xs n} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Runs P H n t ((V.drop args).setAll xs outs) → Runs P H (n+1) i V
  /-- Inside a callee. -/
  | inside {i V entry ps args xs vals n} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Runs P H n entry (Env.ofList ps vals) → Runs P H (n+1) i V
  /-- After a callee that returned. -/
  | past {i V entry ps args xs vals rets n k} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      ReturnsIn P H n entry (Env.ofList ps vals) rets → rets.length = xs.length →
      Runs P H k (i+1) ((V.drop args).setAll xs rets) → Runs P H (n+k+1) i V

variable {P : Nat → Option PStmt} {H : RunContext} {w : Nat → Nat}

/-! ## A bound from the code -/

/-- The number of the statement covers the statement and each way to go on. Zero means no bound. -/
def paidAt (w : Nat → Nat) (i : Nat) : Option PStmt → Bool
  | some (.invoke _ _ brs) => brs.all fun x => decide (w x.1 ≠ 0 ∧ w x.1 + 1 ≤ w i)
  | some (.call entry _ _ _) =>
    decide (w entry ≠ 0 ∧ w (i+1) ≠ 0 ∧ w entry + w (i+1) + 1 ≤ w i)
  | _ => true

/-- Every statement with a number is covered. -/
def Paid (P : Nat → Option PStmt) (w : Nat → Nat) : Prop := ∀ i, w i ≠ 0 → paidAt w i (P i) = true

theorem Paid.branch (h : Paid P w) {i sem args} {brs : List (Nat × List Nat)}
    {b t : Nat} {xs} (at_ : P i = some (.invoke sem args brs))
    (to : brs[b]? = some (t, xs)) (pos : w i ≠ 0) : w t ≠ 0 ∧ w t + 1 ≤ w i := by
  have ok := h i pos
  rw [at_] at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_of_getElem? to))

theorem Paid.call (h : Paid P w) {i entry ps args xs} (at_ : P i = some (.call entry ps args xs))
    (pos : w i ≠ 0) : w entry ≠ 0 ∧ w (i+1) ≠ 0 ∧ w entry + w (i+1) + 1 ≤ w i := by
  have ok := h i pos
  rw [at_] at ok
  exact of_decide_eq_true ok

/-- A finished run is no longer than the number. -/
theorem ReturnsIn.short (h : Paid P w) {n i V vs} (run : ReturnsIn P H n i V vs) (pos : w i ≠ 0) :
    n ≤ w i := by
  induction run with
  | ret => omega
  | invoke at_ _ _ _ to _ _ ih =>
    have p := h.branch at_ to pos
    have := ih p.1
    omega
  | call at_ _ _ _ _ ih ih' =>
    have p := h.call at_ pos
    have := ih p.1
    have := ih' p.2.1
    omega

/-- **Every beginning of a run is no longer than the number**, so every run stops. -/
theorem Runs.short (h : Paid P w) {n i V} (run : Runs P H n i V) (pos : w i ≠ 0) : n ≤ w i := by
  induction run with
  | start => omega
  | invoke at_ _ _ _ to _ _ ih =>
    have p := h.branch at_ to pos
    have := ih p.1
    omega
  | inside at_ _ _ ih =>
    have p := h.call at_ pos
    have := ih p.1
    omega
  | past at_ _ ret _ _ ih =>
    have p := h.call at_ pos
    have := ret.short h p.1
    have := ih p.2.1
    omega

/-- A finished run is also a beginning, so a bound speaks about finished runs too. -/
theorem ReturnsIn.runs {n i V vs} (run : ReturnsIn P H n i V vs) : ∃ k, n = k + 1 ∧ Runs P H k i V := by
  induction run with
  | ret => exact ⟨0, rfl, .start⟩
  | invoke a b c d e f _ ih =>
    obtain ⟨k, rfl, r⟩ := ih
    exact ⟨k + 1, rfl, .invoke a b c d e f r⟩
  | call a b r c _ _ ih =>
    obtain ⟨k, rfl, q⟩ := ih
    exact ⟨_, rfl, .past a b r c q⟩

/-! ## Controls -/

/-- A function that only calls itself. -/
private def spin : Nat → Option PStmt := fun _ => some (.call 0 [] [] [])

/-- **A run that never ends has a beginning of every length**, although it returns nothing. -/
theorem spin_long : (∀ n, Runs spin H n 0 []) ∧ ∀ vs, ¬ Returns spin H 0 [] vs := by
  refine ⟨fun n => ?_, fun vs run => ?_⟩
  · induction n with
    | zero => exact .start
    | succ n ih => exact .inside rfl rfl ih
  · obtain ⟨n, run⟩ := returnsIn_iff.mp run
    have never : ∀ n i V vs, ¬ ReturnsIn spin H n i V vs := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro i V vs run
        cases run with
        | ret at_ => cases at_
        | invoke at_ => cases at_
        | call _ _ inner => exact ih _ (by omega) _ _ _ inner
    exact never _ _ _ _ run

/-- No numbers fit it. -/
theorem spin_unpaid : ¬ ∃ w, Paid spin w ∧ w 0 ≠ 0 := by
  rintro ⟨w, paid, pos⟩
  have := (spin_long (H := ⟨fun _ => none, 0⟩)).1 (w 0 + 1) |>.short paid pos
  omega

end HairyCairoSpec.SourceSierra
