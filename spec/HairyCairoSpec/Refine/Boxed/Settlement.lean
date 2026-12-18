import HairyCairoSpec.Refine.Boxed

/-! # Discharging a deferred check on the other side of a call

Every function that can produce a boxed guarantee is tracked. A
successful call to such a function is followed by a checked consumer
of the returned pointer. Inside this caller the original arithmetic
statement is fully recovered. Only when the caller is external does a
consumer remain an obligation for the recipient of the returned box.
-/

namespace HairyCairoSpec.Refine.Boxed

open HairyCairoSpec.Sierra

/-- An invocation that needs the returned box is changed from the field
equation to a unique natural-number decomposition. The other statements
are unchanged. -/
def AtSite (P Q : Nat → Option PStmt) (track : Nat → Bool) (i : Nat) : Prop :=
  P i = Q i ∨ ∃ args xs, track i = true ∧ xs.Nodup ∧
    P i = some (.invoke (fun _ => wordWitness) args [(i+1, xs)]) ∧
    Q i = some (.invoke (fun _ => guaranteedWords) args [(i+1, xs)]) ∧
    Transfer P xs (i+1)

/-- The tag cannot appear midway through an untracked frame. A call
to a tracked frame consumes the single return at the checked operand. -/
structure Links (P Q : Nat → Option PStmt) (track : Nat → Bool) : Prop where
  /-- Only an exported token can require further verification. -/
  sites : ∀ i, AtSite P Q track i
  /-- Every branch respects the tag, including jumps and joins. -/
  branches : ∀ i sem args brs, P i = some (.invoke sem args brs) →
    ∀ (b t : Nat) (xs : List Nat), brs[b]? = some (t,xs) → track t = true → track i = true
  /-- The return edge preserves the caller's obligations. -/
  resume : ∀ i entry ps args xs, P i = some (.call entry ps args xs) →
    track (i+1) = true → track i = true
  /-- Every transfer to a tracked callee has an actual consumer. -/
  calls : ∀ i entry ps args xs, P i = some (.call entry ps args xs) →
    track entry = true → ∃ token, xs = [token] ∧ Consumer P token (i+1)

variable {P Q : Nat → Option PStmt} {H : RunContext} {i : Nat}
  {V : Env Value} {ret : List Value} {track : Nat → Bool}

private theorem complete {xs args : List Nat} {ws vs : List Value} {b : Nat}
    (plan : Transfer P xs i) (fresh : xs.Nodup) (len : ws.length = xs.length)
    (rel : wordWitness.rel b vs ws) (run : Returns P H i ((V.drop args).setAll xs ws) ret)
    (verified : Checked H ret) : guaranteedWords.rel b vs ws := by
  have get : ((V.drop args).setAll xs ws).get xs = some ws :=
    Chain.getWritten 0 len fresh
  have small := plan.valid get run verified
  obtain ⟨rfl, x, a, b, c, d, rfl, rfl, eq⟩ := rel
  have ha := small a (by simp)
  have hb := small b (by simp)
  have hc := small c (by simp)
  have hd := small d (by simp)
  exact ⟨rfl, x, a, b, c, d, rfl, rfl, ha, hb, hc, hd, word_equation ha hb hc hd eq⟩

/-- An unconditional arithmetic result for all successful callers. An
external recipient must check a returned box only when starting in a
tracked function. The result preserves the original return values and
the exact branch and argument choices. -/
theorem Links.settle (link : Links P Q track) (run : Returns P H i V ret)
    (checked : track i = true → Checked H ret) : Returns Q H i V ret := by
  induction run with
  | @ret i V args vs stmt values =>
    rcases link.sites i with same | ⟨_, _, _, _, bad, _⟩
    · exact .ret (same.symm.trans stmt) values
    · rw [stmt] at bad
      cases bad
  | @invoke i V sem args brs b vals outs t xs vs stmt get typed rel target len tail ih =>
    have rest := ih (fun tag => checked (link.branches _ _ _ _ stmt _ _ _ target tag))
    rcases link.sites i with same | ⟨_, _, here, fresh, weak, strong, plan⟩
    · exact .invoke (same.symm.trans stmt) get typed rel target len rest
    rw [stmt] at weak
    cases weak
    cases b <;> simp at target
    obtain ⟨rfl, rfl⟩ := target
    exact .invoke strong get typed (complete plan fresh len rel tail (checked here)) rfl len rest
  | @call i V entry ps args xs vals rets vs stmt get first len tail ihFirst ihTail =>
    have rest := ihTail (fun tag => checked (link.resume _ _ _ _ _ stmt tag))
    have callee : Returns Q H entry (Env.ofList ps vals) rets := by
      apply ihFirst
      intro tag
      obtain ⟨token, rfl, consumer⟩ := link.calls _ _ _ _ _ stmt tag
      intro p eq
      subst rets
      have got : ((V.drop args).setAll [token] [[p]]).get [token] = some [[p]] :=
        Chain.getWritten 0 len (by simp)
      exact consumer.checked got tail _ rfl
    rcases link.sites i with same | ⟨_, _, _, _, bad, _⟩
    · exact .call (same.symm.trans stmt) get callee len rest
    · rw [stmt] at bad
      cases bad

end HairyCairoSpec.Refine.Boxed
