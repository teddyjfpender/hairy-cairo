import HairyCairoSpec.Refine.Libfuncs.Words
import HairyCairoSpec.Sierra.Libfuncs.Blake
import HairyCairoSpec.Sierra.Libfuncs.Locals

/-! # Transporting deferred word checks through a returned box

The producer checks a field equation. Its four raw cells must survive to
the indicated part of an ordered tuple, be stored at the returned address,
and be checked as part of the block input of a BLAKE instruction. The
transfer uses the actual continuation in both the caller and the callee.
A standalone invocation of the callee can only export a pending obligation.
-/

namespace HairyCairoSpec.Refine.Boxed

open HairyCairoSpec.Sierra

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat}
  {V : Env Value} {ret : List Value}

/-- What an external recipient of the one returned box must establish.
Every checked caller discharges this condition from the actual consumer. -/
def Checked (H : RunContext) (ret : List Value) : Prop :=
  ∀ p, ret = [[p]] → ∃ block, H.heap.read p 16 = some block ∧ ∀ w ∈ block, w.val < 2^32

/-- A single fallthrough invocation in the actual run. -/
private theorem next {sem : ExecSem} {args ys : List Nat}
    (run : Returns P H i V ret) (stmt : P i = some (.invoke sem args [(i+1, ys)])) :
    ∃ b vs ws, V.get args = some vs ∧ (sem H).rel b vs ws ∧
      Returns P H (i+1) ((V.drop args).setAll ys ws) ret := by
  cases run with
  | ret x _ | call x _ _ _ _ => rw [stmt] at x; cases x
  | @invoke _ _ _ _ _ b _ _ t xs _ x vals _ rel target _ rest =>
    rw [stmt] at x
    cases x
    cases b <;> simp at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨_, _, _, vals, rel, rest⟩

private theorem preserved {xs args ys : List Nat} {vs ws : List Value}
    (get : V.get xs = some vs)
    (fresh : ∀ x ∈ args ++ ys, x ∉ xs) :
    ((V.drop args).setAll ys ws).get xs = some vs := by
  have h : (V.drop args).get xs = some vs :=
    (Chain.getDropped fun x hx => fresh x (List.mem_append_left _ hx)).trans get
  suffices ∀ (ys : List Nat) (ws : List Value) (U : Env Value),
      (∀ x ∈ ys, x ∉ xs) → (U.setAll ys ws).get xs = U.get xs from
    (this ys ws _ fun x hx => fresh x (List.mem_append_right _ hx)).trans h
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro ys U ok
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [Env.setAll, ih _ _ (fun x hx => ok x (List.mem_cons_of_mem _ hx)),
        Chain.getAfter y (ok z (by simp))]

private theorem singleton {x : Nat} {v : Value} :
    (V.setAll [x] [v]).get [x] = some [v] := by
  simp [Env.get, Env.setAll, Env.find?_set]

/-- The unique tail of the packing function. The constructor fixes
the order of all sixteen cells. -/
structure Pack (P : Nat → Option PStmt) (i : Nat) (xs : List Nat) : Prop where
  /-- Tuple and address variables throughout the packing sequence. -/
  binds : ∃ u a b c d,
    P i = some (.invoke (fun _ => structConstruct) xs [(i+1, [a])]) ∧
    P (i+1) = some (.invoke (fun _ => storeLocal) [u, a] [(i+2, [b])]) ∧
    P (i+2) = some (.invoke (intoBox 16).atRun [b] [(i+3, [c])]) ∧
    P (i+3) = some (.invoke (fun _ => identity) [c] [(i+4, [d])]) ∧
    P (i+4) = some (.ret [d])

theorem Pack.output {xs : List Nat} (pack : Pack P i xs) (run : Returns P H i V ret) :
    ∃ p vs, V.get xs = some vs ∧ ret = [[p]] ∧ H.heap.read p 16 = some vs.flatten := by
  obtain ⟨u, a, b, c, d, build, store, box, save, done⟩ := pack.binds
  obtain ⟨_, vs, _, get, ⟨_, rfl⟩, rest⟩ := next run build
  obtain ⟨_, _, _, values, ⟨_, v, w, rfl, rfl⟩, rest⟩ := next rest store
  have eq : vs.flatten = w := by
    simp only [Env.get, Env.setAll, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at values
    obtain ⟨_, _, _, ⟨_, h, _, rfl, rfl⟩, eq⟩ := values
    cases eq
    exact Option.some.inj ((show _ = some vs.flatten from by rw [Env.find?_set, ite_eq_left rfl]).symm.trans h)
  subst w
  obtain ⟨_, _, _, values, ⟨_, x, p, rfl, rfl, read, _⟩, rest⟩ := next rest box
  cases Option.some.inj (singleton.symm.trans values)
  obtain ⟨_, _, _, values, ⟨_, x, rfl, rfl⟩, rest⟩ := next rest save
  cases Option.some.inj (singleton.symm.trans values)
  cases rest with
  | ret stmt values =>
    rw [done] at stmt
    cases stmt
    exact ⟨_, _, get, Option.some.inj (values.symm.trans singleton), read⟩
  | call stmt _ _ _ _ | invoke stmt _ _ _ _ _ _ => rw [done] at stmt; cases stmt

/-- A pending four-word group passes only invocations preserving every
token. It then appears at a fixed offset of the tuple. -/
inductive Transfer (P : Nat → Option PStmt) (xs : List Nat) : Nat → Prop
  /-- Place the four tokens at their position in the block. -/
  | pack {i : Nat} {before after : List Nat} :
      Pack P i (before ++ xs ++ after) → Transfer P xs i
  /-- Continue over an unrelated invocation. -/
  | step {i : Nat} {sem : ExecSem} {args ys : List Nat} :
      P i = some (.invoke sem args [(i+1, ys)]) →
      (∀ x ∈ args ++ ys, x ∉ xs) → Transfer P xs (i+1) → Transfer P xs i

/-- The output box contains these very cells in the original order.
No range bound is assumed or inferred yet. -/
theorem Transfer.output {xs : List Nat} {ws : List Value} (plan : Transfer P xs i)
    (get : V.get xs = some ws) (run : Returns P H i V ret) :
    ∃ p before after, ret = [[p]] ∧ H.heap.read p 16 = some (before ++ ws.flatten ++ after) := by
  induction plan generalizing V with
  | @pack i before after pack =>
    obtain ⟨p, vs, values, rfl, read⟩ := pack.output run
    simp only [Env.get] at get
    simp only [Env.get, List.mapM_append, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, get] at values
    obtain ⟨_, ⟨a, _, b, eq, rfl⟩, c, _, rfl⟩ := values
    cases eq
    simp only [List.flatten_append] at read
    exact ⟨p, _, _, rfl, read⟩
  | step stmt fresh _ ih =>
    obtain ⟨_, _, _, _, _, tail⟩ := next run stmt
    exact ih (preserved get fresh) tail

theorem Transfer.valid {xs : List Nat} {ws : List Value} (plan : Transfer P xs i)
    (get : V.get xs = some ws) (run : Returns P H i V ret) (verified : Checked H ret) :
    ∀ w ∈ ws.flatten, w.val < 2^32 := by
  obtain ⟨p, left, right, eq, read⟩ := plan.output get run
  obtain ⟨block, same, valid⟩ := verified p eq
  cases Option.some.inj (same.symm.trans read)
  exact fun w hw => valid w (List.mem_append_left _ (List.mem_append_right _ hw))

/-- A caller preserves the actual returned pointer until the block
operand of a compress or finalize instruction. -/
inductive Consumer (P : Nat → Option PStmt) (token : Nat) : Nat → Prop
  /-- The message operand is the token. -/
  | blake {i a b : Nat} {last : Bool} {ys : List Nat} :
      P i = some (.invoke (Blake2s.update last).atRun [a,b,token] [(i+1, ys)]) →
      Consumer P token i
  /-- Continue over an unrelated invocation. -/
  | step {i : Nat} {sem : ExecSem} {args ys : List Nat} :
      P i = some (.invoke sem args [(i+1, ys)]) →
      (∀ x ∈ args ++ ys, x ∉ [token]) → Consumer P token (i+1) → Consumer P token i

theorem Consumer.checked {token : Nat} {p : Felt} (plan : Consumer P token i)
    (get : V.get [token] = some [[p]]) (run : Returns P H i V ret) :
    Checked H [[p]] := by
  induction plan generalizing V with
  | blake stmt =>
    obtain ⟨_, _, _, values, ⟨_, _, _, m, _, _, block, _, rfl, _, _, _, read, _⟩, _⟩ :=
      next run stmt
    simp only [Env.get, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at values get
    obtain ⟨_, _, _, ⟨_, _, _, ⟨_, h, _, rfl, rfl⟩, rfl⟩, eq⟩ := values
    obtain ⟨_, hg, _, rfl, he⟩ := get
    cases eq
    cases he
    cases Option.some.inj (hg.symm.trans h)
    intro q eq
    cases eq
    exact ⟨_, read, Blake2s.bounded block⟩
  | step stmt fresh _ ih =>
    obtain ⟨_, _, _, _, _, tail⟩ := next run stmt
    exact ih (preserved get fresh) tail

/-- The field equation alone cannot certify an externally returned
token. The value zero admits an alternative decomposition with low word
2^32 and next coefficient -1 in the Cairo field. -/
theorem standalone_counterexample :
    ∃ ws, wordWitness.pre [[0]] ∧ wordWitness.rel 0 [[0]] ws ∧
      ¬ guaranteedWords.rel 0 [[0]] ws := by
  let a := Felt.ofInt (2^32)
  let b := (-1 : Felt)
  refine ⟨[[a],[b],[0],[0]], ⟨0, rfl, by decide⟩,
    ⟨rfl, 0, a, b, 0, 0, rfl, rfl, by dsimp [a, b]; grind⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, eq, ha, _⟩
  cases eq
  exact (show ¬ a.val < 2^32 from by unfold a; decide) ha

end HairyCairoSpec.Refine.Boxed
