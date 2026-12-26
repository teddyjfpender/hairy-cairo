import HairyCairoSpec.Refine.Recorded

/-! # Programs whose invocations are those of a machine run

`Annot.soundSeen` gives an execution in which each invocation says where the machine run performs it. This
file carries that over to a stronger meaning of the program (`Strengthens.watched`), and to the program that
records what its appends stored. So a premise about the machine run alone can speak of every invocation of
the execution, also of one that breaks at an ill-typed operation.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The program in which each invocation is one of `visit`, on arguments of `arrives`. -/
def watched (arrives : Nat → List Value → Prop) (visit : Nat → Nat → List Value → List Value → Prop)
    (P : Nat → Option PStmt) (i : Nat) : Option PStmt :=
  (P i).map (PStmt.seen (arrives i) (visit i))

/-- The arguments of an invocation of `visit` are in `arrives`. -/
def Brought (arrives : Nat → List Value → Prop) (visit : Nat → Nat → List Value → List Value → Prop) : Prop :=
  ∀ i b vals outs, visit i b vals outs → arrives i vals

variable {arrives : Nat → List Value → Prop} {visit : Nat → Nat → List Value → List Value → Prop}
  {P Q : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}

theorem watched_invoke {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (h : watched arrives visit P i = some (.invoke sem args brs)) :
    ∃ sem', P i = some (.invoke sem' args brs) ∧ sem = seenSem (arrives i) (visit i) sem' := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  cases st <;> cases eq
  exact ⟨_, hs, rfl⟩

theorem watched_ret {args : List Nat} (h : watched arrives visit P i = some (.ret args)) : P i = some (.ret args) := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  cases st <;> cases eq
  exact hs

theorem watched_call {entry : Nat} {ps args xs : List Nat}
    (h : watched arrives visit P i = some (.call entry ps args xs)) : P i = some (.call entry ps args xs) := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  cases st <;> cases eq
  exact hs

/-- An invocation of the run satisfies the precondition itself. -/
theorem Brought.pre (brought : Brought arrives visit) {sem : ExecSem} {b : Nat} {vals outs : List Value}
    (pre : (seenSem (arrives i) (visit i) sem H).pre vals)
    (rel : (seenSem (arrives i) (visit i) sem H).rel b vals outs) : (sem H).pre vals :=
  Or.resolve_right pre fun no => no (brought _ _ _ _ rel.2)

theorem Returns.unwatched {vs : List Value} (brought : Brought arrives visit)
    (h : Returns (watched arrives visit P) H i V vs) : Returns P H i V vs := by
  induction h with
  | ret hp hv => exact .ret (watched_ret hp) hv
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨_, hs, rfl⟩ := watched_invoke hp
    exact .invoke hs hv (brought.pre pre rel) rel.1 hb len ih
  | call hp hv _ len _ l r => exact .call (watched_call hp) hv l len r

theorem IllTyped.unwatched (brought : Brought arrives visit) (h : IllTyped (watched arrives visit P) H i V) :
    IllTyped P H i V := by
  induction h with
  | here hp hv pre =>
    obtain ⟨_, hs, rfl⟩ := watched_invoke hp
    exact .here hs hv fun h => pre (.inl h)
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨_, hs, rfl⟩ := watched_invoke hp
    exact .invoke hs hv (brought.pre pre rel) rel.1 hb len ih
  | callIn hp hv _ ih => exact .callIn (watched_call hp) hv ih
  | callRet hp hv ret len _ ih => exact .callRet (watched_call hp) hv (ret.unwatched brought) len ih

/-- A stronger meaning of a program is one of its watched executions too. -/
theorem Strengthens.watched (brought : Brought arrives visit) (ok : Strengthens P Q) :
    Strengthens (watched arrives visit P) (watched arrives visit Q) := by
  intro i
  rcases ok i with same | ⟨weak, strong, args, brs, hw, hs, pre, proof⟩
  · exact .inl (by unfold Refine.watched; rw [same])
  · refine .inr ⟨_, _, args, brs, by unfold Refine.watched; rw [hw]; rfl, by unfold Refine.watched; rw [hs]; rfl,
      fun H => by simp only [seenSem, pre], fun H b vals outs t xs V typed rel target len tail => ?_⟩
    exact ⟨proof H b vals outs t xs V (brought.pre typed rel) rel.1 target len
      (tail.imp (fun ⟨vs, run⟩ => ⟨vs, run.unwatched brought⟩) (IllTyped.unwatched brought)), rel.2⟩

/-! ## The invocations of a machine run -/

section Machine

variable {A : Annot} {append : Nat → Bool} {R : Record} {mem : Memory} {enabled : Bool} {base : Nat} {s₀ : Registers}

theorem Annot.brought : Brought (fun i vals => ∃ m u, A.Arrives mem enabled base s₀ i m u vals)
    (A.Visit mem enabled base s₀) := by
  rintro i b vals outs ⟨m, u, -, -, -, -, -, -, -, -, -, arrives, -⟩
  exact ⟨m, u, arrives⟩

private theorem recorded_stmt {args : List Nat} {brs : List (Nat × List Nat)} :
    (∃ sem, (A.recorded append R).stmt i = some (.invoke sem args brs)) ↔ ∃ sem, A.stmt i = some (.invoke sem args brs) := by
  have st : (A.recorded append R).stmt i = (A.stmt i).map (PStmt.recorded (append i) R) := rfl
  rw [st]
  constructor
  · rintro ⟨sem, h⟩
    obtain ⟨s, hs, eq⟩ := Option.map_eq_some_iff.mp h
    cases s <;> cases eq
    exact ⟨_, hs⟩
  · rintro ⟨sem, h⟩
    exact ⟨_, by rw [h]; rfl⟩

/-- The recorded program is performed at the same places. -/
theorem Annot.recorded_arrives : (A.recorded append R).Arrives = A.Arrives := by
  funext mem enabled base s₀ i m u vals
  apply propext
  unfold Annot.Arrives
  rw [Annot.recorded_live]
  constructor
  · rintro ⟨run, lt, pc, E, sem, args, brs, ins, env, st, get, eval⟩
    obtain ⟨sem, st⟩ := recorded_stmt.mp ⟨sem, st⟩
    exact ⟨run, lt, pc, E, sem, args, brs, ins, env, st, get, eval⟩
  · rintro ⟨run, lt, pc, E, sem, args, brs, ins, env, st, get, eval⟩
    obtain ⟨sem, st⟩ := recorded_stmt.mpr ⟨sem, st⟩
    exact ⟨run, lt, pc, E, sem, args, brs, ins, env, st, get, eval⟩

theorem Annot.recorded_visit : (A.recorded append R).Visit = A.Visit := by
  funext mem enabled base s₀ i b vals outs
  apply propext
  unfold Annot.Visit
  rw [Annot.recorded_live, Annot.recorded_arrives]
  constructor
  · rintro ⟨m, u, k, w, c, br, sem, args, brs, t, xs, arr, run, comp, cbr, st, at_, pc, eval⟩
    obtain ⟨sem, st⟩ := recorded_stmt.mp ⟨sem, st⟩
    exact ⟨m, u, k, w, c, br, sem, args, brs, t, xs, arr, run, comp, cbr, st, at_, pc, eval⟩
  · rintro ⟨m, u, k, w, c, br, sem, args, brs, t, xs, arr, run, comp, cbr, st, at_, pc, eval⟩
    obtain ⟨sem, st⟩ := recorded_stmt.mpr ⟨sem, st⟩
    exact ⟨m, u, k, w, c, br, sem, args, brs, t, xs, arr, run, comp, cbr, st, at_, pc, eval⟩

/-- The program of a recorded annotation, seen from a run. -/
theorem Annot.recorded_seen : (A.recorded append R).seen mem enabled base s₀ =
    watched (fun i vals => ∃ m u, A.Arrives mem enabled base s₀ i m u vals) (A.Visit mem enabled base s₀)
      (recordedProgram append A.stmt R) := by
  funext i
  unfold Annot.seen watched
  rw [Annot.recorded_arrives, Annot.recorded_visit]
  rfl

end Machine

end HairyCairoSpec.Refine
