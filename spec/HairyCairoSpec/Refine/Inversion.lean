import HairyCairoSpec.Refine.EnvReads
import HairyCairoSpec.Refine.Soundness

/-! # The first step of an execution

What `Returns` and `IllTyped` say once the current statement is known. Every proof that follows
an execution backwards starts with one of these.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Sierra

variable {P : Nat → Option PStmt} {H : RunContext} {i entry : Nat} {V : Env Value} {sem : ExecSem}
  {brs : List (Nat × List Nat)} {ps args xs : List Nat} {vals vs : List Value}

/-! ## Executions that return -/

/-- A return hands over exactly its arguments. -/
theorem returns_ret (hp : P i = some (.ret args)) : Returns P H i V vs ↔ V.get args = some vs := by
  refine ⟨fun done => ?_, .ret hp⟩
  cases done with
  | ret step get => cases hp.symm.trans step; exact get
  | invoke step | call step => cases hp.symm.trans step

/-- An invocation has inputs of the right type, and the execution goes on from a branch it takes. -/
theorem Returns.ofInvoke (hp : P i = some (.invoke sem args brs)) (done : Returns P H i V vs) :
    ∃ vals b outs t xs, V.get args = some vals ∧ (sem H).pre vals ∧ (sem H).rel b vals outs ∧
      brs[b]? = some (t, xs) ∧ outs.length = xs.length ∧ Returns P H t ((V.drop args).setAll xs outs) vs := by
  cases done with
  | invoke step get pre rel br len rest =>
    cases hp.symm.trans step
    exact ⟨_, _, _, _, _, get, pre, rel, br, len, rest⟩
  | ret step | call step => cases hp.symm.trans step

/-- The same, for known inputs. -/
theorem returns_invoke (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some vals) :
    Returns P H i V vs ↔ ∃ b outs t xs, (sem H).pre vals ∧ (sem H).rel b vals outs ∧ brs[b]? = some (t, xs) ∧
      outs.length = xs.length ∧ Returns P H t ((V.drop args).setAll xs outs) vs := by
  refine ⟨fun done => ?_, fun ⟨_, _, _, _, pre, rel, br, len, rest⟩ => .invoke hp hv pre rel br len rest⟩
  obtain ⟨_, _, _, _, _, get, step⟩ := done.ofInvoke hp
  cases hv.symm.trans get
  exact ⟨_, _, _, _, step⟩

/-- A step with one possible result changes nothing about the returns. -/
theorem returns_forced {b t : Nat} {outs : List Value} (hp : P i = some (.invoke sem args brs))
    (hv : V.get args = some vals) (pre : (sem H).pre vals) (det : (sem H).Deterministic)
    (rel : (sem H).rel b vals outs) (br : brs[b]? = some (t, xs)) (len : outs.length = xs.length) :
    Returns P H i V vs ↔ Returns P H t ((V.drop args).setAll xs outs) vs := by
  refine ⟨fun done => ?_, .invoke hp hv pre rel br len⟩
  obtain ⟨_, _, _, _, _, rel', br', _, rest⟩ := (returns_invoke hp hv).mp done
  obtain ⟨rfl, rfl⟩ := det _ _ _ _ _ pre rel rel'
  cases br.symm.trans br'
  exact rest

/-- A call has returned, and the caller goes on with what it returned. -/
theorem Returns.ofCall (hp : P i = some (.call entry ps args xs)) (done : Returns P H i V vs) :
    ∃ vals rets, V.get args = some vals ∧ Returns P H entry (Env.ofList ps vals) rets ∧
      rets.length = xs.length ∧ Returns P H (i + 1) ((V.drop args).setAll xs rets) vs := by
  cases done with
  | call step get callee len rest =>
    cases hp.symm.trans step
    exact ⟨_, _, get, callee, len, rest⟩
  | ret step | invoke step => cases hp.symm.trans step

/-- The same, for known arguments. -/
theorem returns_call (hp : P i = some (.call entry ps args xs)) (hv : V.get args = some vals) :
    Returns P H i V vs ↔ ∃ rets, Returns P H entry (Env.ofList ps vals) rets ∧ rets.length = xs.length ∧
      Returns P H (i + 1) ((V.drop args).setAll xs rets) vs := by
  refine ⟨fun done => ?_, fun ⟨_, callee, len, rest⟩ => .call hp hv callee len rest⟩
  obtain ⟨_, _, get, step⟩ := done.ofCall hp
  cases hv.symm.trans get
  exact ⟨_, step⟩

/-! ## Executions that become ill-typed -/

/-- Nothing goes wrong at a return. -/
theorem IllTyped.not_ret (hp : P i = some (.ret args)) : ¬ IllTyped P H i V := by
  intro bad
  cases bad with
  | here step | invoke step | callIn step | callRet step => cases hp.symm.trans step

/-- An invocation has inputs of the wrong type, or the execution goes wrong after it. -/
theorem IllTyped.ofInvoke (hp : P i = some (.invoke sem args brs)) (bad : IllTyped P H i V) :
    ∃ vals, V.get args = some vals ∧ (¬ (sem H).pre vals ∨ ∃ b outs t xs, (sem H).pre vals ∧
      (sem H).rel b vals outs ∧ brs[b]? = some (t, xs) ∧ outs.length = xs.length ∧
      IllTyped P H t ((V.drop args).setAll xs outs)) := by
  cases bad with
  | here step get no => cases hp.symm.trans step; exact ⟨_, get, .inl no⟩
  | invoke step get pre rel br len rest =>
    cases hp.symm.trans step
    exact ⟨_, get, .inr ⟨_, _, _, _, pre, rel, br, len, rest⟩⟩
  | callIn step | callRet step => cases hp.symm.trans step

/-- After known inputs of the right type, only the rest can go wrong. -/
theorem IllTyped.after (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some vals)
    (pre : (sem H).pre vals) (bad : IllTyped P H i V) : ∃ b outs t xs, (sem H).rel b vals outs ∧
      brs[b]? = some (t, xs) ∧ outs.length = xs.length ∧ IllTyped P H t ((V.drop args).setAll xs outs) := by
  obtain ⟨_, get, step⟩ := bad.ofInvoke hp
  cases hv.symm.trans get
  obtain no | ⟨_, _, _, _, _, rest⟩ := step
  · exact absurd pre no
  · exact ⟨_, _, _, _, rest⟩

/-- A call goes wrong inside the callee, or after its return. -/
theorem IllTyped.ofCall (hp : P i = some (.call entry ps args xs)) (bad : IllTyped P H i V) :
    ∃ vals, V.get args = some vals ∧ (IllTyped P H entry (Env.ofList ps vals) ∨
      ∃ rets, Returns P H entry (Env.ofList ps vals) rets ∧ rets.length = xs.length ∧
        IllTyped P H (i + 1) ((V.drop args).setAll xs rets)) := by
  cases bad with
  | callIn step get inside => cases hp.symm.trans step; exact ⟨_, get, .inl inside⟩
  | callRet step get callee len rest =>
    cases hp.symm.trans step
    exact ⟨_, get, .inr ⟨_, callee, len, rest⟩⟩
  | here step | invoke step => cases hp.symm.trans step

/-- After a callee that cannot go wrong, only the rest can. -/
theorem IllTyped.afterCall (hp : P i = some (.call entry ps args xs)) (hv : V.get args = some vals)
    (safe : ¬ IllTyped P H entry (Env.ofList ps vals)) (bad : IllTyped P H i V) :
    ∃ rets, Returns P H entry (Env.ofList ps vals) rets ∧ rets.length = xs.length ∧
      IllTyped P H (i + 1) ((V.drop args).setAll xs rets) := by
  obtain ⟨_, get, step⟩ := bad.ofCall hp
  cases hv.symm.trans get
  exact step.resolve_left safe

end HairyCairoSpec.Refine
