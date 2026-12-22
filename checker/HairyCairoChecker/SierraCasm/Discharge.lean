import HairyCairoChecker.SierraCasm.Closed

/-! # Indexed obligations discharged inside the checked model

`r.uses` lists every proof scope at its originating statement. Some of these
scopes are already settled by the semantics the kernel theorem concludes
under (`check_sound : CheckSound`, stated over `strictMeaning`). A discharge
is a separate, additive record: the indexed obligations themselves are
never edited, so the backend receipt and its pins stay byte-identical.

Every discharge is computed by evaluating a Boolean predicate over the
accepted report. `discharges_sound` turns each evaluated row into the exact
Prop named by its identifier. No discharge depends on a trusted contract.

* `proved.deferred_paired`: a witness producer (`mulWitness`, `wordWitness`,
  `doubleDiv`, `quadDiv`, `inverse`) that does not export its words. The
  kernel proves `Strengthens (meaning p md) (strictMeaning p md)`
  (`kernelC_strengthens`), so every checked execution satisfies the strong
  arithmetic relation at that statement: `strictMeaning` there equals the
  verified relation `Deferred.strong`, or `guaranteedInverse`. An exported
  word group keeps its weak relation and is never discharged here.
* `proved.diagnostic`: a debug print or trace request. Its Sierra relation
  has a single branch, no outputs, and depends only on the inputs
  (`Diagnostic.meaning_det`). The CASM model gives hints no semantics: a
  run is over a fixed memory and `Casm.Step` has no hint argument, so the
  compiled body proved by `diagnosticImpl_sound` is exactly the VM step.
  Host output itself is outside the specification and is not claimed.
-/

namespace HairyCairoChecker.V1.Discharge

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoChecker.V1

/-- A discharge proved in the existing model. -/
inductive DischargeId where
  /-- A non-exported witness producer is settled by its checked consumer. -/
  | deferred_paired
  /-- A diagnostic request has no program-visible effect. -/
  | diagnostic
  deriving DecidableEq, Repr

/-- Public, namespaced spelling in the operation report. -/
def DischargeId.label : DischargeId → String
  | .deferred_paired => "proved.deferred_paired"
  | .diagnostic => "proved.diagnostic"

theorem DischargeId.label_injective {a b : DischargeId} (same : a.label = b.label) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [DischargeId.label] at same)

/-- The only obligation each identifier may discharge. -/
def DischargeId.scope : DischargeId → ProofScope
  | .deferred_paired => .deferred
  | .diagnostic => .external_debug

/-- The kernel-checked theorem cited in the report. -/
def DischargeId.theoremName : DischargeId → String
  | .deferred_paired => "HairyCairoChecker.V1.Discharge.deferred_discharged"
  | .diagnostic => "HairyCairoChecker.V1.Discharge.diagnostic_discharged"

/-- The checked semantics at `i` is the strong arithmetic relation. -/
def Settled (p : Sierra) (md : Meta) (i : Nat) : Prop :=
  (∃ d args brs, deferredAt p md i = some (d, args, brs) ∧
    strictMeaning p md i = some (.invoke (fun _ => d.strong) args (branchTargets i brs))) ∨
  (∃ args brs, sourceAt p md i = some (.inverse, args, brs) ∧
    strictMeaning p md i = some (.invoke (fun _ => guaranteedInverse) args (branchTargets i brs)))

/-- The checked semantics at `i` is a silent diagnostic request. -/
def Silent (p : Sierra) (md : Meta) (i : Nat) : Prop :=
  ∃ op args brs, sourceAt p md i = some (.diagnostic op, args, brs) ∧
    strictMeaning p md i = some (.invoke (fun _ => Diagnostic.meaning op) args (branchTargets i brs)) ∧
    (Diagnostic.meaning op).Deterministic ∧
    ∀ b vs ws, (Diagnostic.meaning op).rel b vs ws → b = 0 ∧ ws = []

/-- The Prop each identifier asserts at its statement. -/
def DischargeId.Holds : DischargeId → Sierra → Meta → Nat → Prop
  | .deferred_paired, p, md, i => Strengthens (meaning p md) (strictMeaning p md) ∧ Settled p md i
  | .diagnostic, p, md, i => Silent p md i

/-- Evaluated test: a witness producer whose words are not exported. -/
def settledB (p : Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.mulWitness, _, _) | some (.wordWitness, _, _) | some (.doubleDiv, _, _)
  | some (.quadDiv, _, _) | some (.inverse, _, _) => !exportsAt p md i
  | _ => false

/-- Evaluated test: a diagnostic request. -/
def diagnosticB (p : Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.diagnostic _, _, _) => true
  | _ => false

private theorem strict_of_not_exports {p : Sierra} {md : Meta} {i : Nat}
    (h : exportsAt p md i = false) : strictMeaning p md i = arithmeticMeaning p md i := by
  simp [strictMeaning, h]

theorem settledB_sound {p : Sierra} {md : Meta} {i : Nat} (h : settledB p md i = true) :
    Settled p md i := by
  unfold settledB at h
  split at h
  · rename_i args brs src
    have strict := strict_of_not_exports (by simpa using h)
    exact Or.inl ⟨productDeferred, args, brs, by simp [deferredAt, src],
      by rw [strict]; simp [arithmeticMeaning, deferredAt, src]⟩
  · rename_i args brs src
    have strict := strict_of_not_exports (by simpa using h)
    exact Or.inl ⟨wordDeferred, args, brs, by simp [deferredAt, src],
      by rw [strict]; simp [arithmeticMeaning, deferredAt, src]⟩
  · rename_i args brs src
    have strict := strict_of_not_exports (by simpa using h)
    exact Or.inl ⟨doubleDivDeferred, args, brs, by simp [deferredAt, src],
      by rw [strict]; simp [arithmeticMeaning, deferredAt, src]⟩
  · rename_i args brs src
    have strict := strict_of_not_exports (by simpa using h)
    exact Or.inl ⟨quadDivDeferred, args, brs, by simp [deferredAt, src],
      by rw [strict]; simp [arithmeticMeaning, deferredAt, src]⟩
  · rename_i args brs src
    have strict := strict_of_not_exports (by simpa using h)
    exact Or.inr ⟨args, brs, src,
      by rw [strict]; simp [arithmeticMeaning, deferredAt, withInversion, src]⟩
  · cases h

/-- **`proved.deferred_paired`.** On complete acceptance, a non-exported
witness producer has the strong arithmetic relation in the semantics of
`check_sound`, justified by the consumer the kernel checked. -/
theorem deferred_discharged {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report} {i : Nat}
    (accepted : checkComplete p c cert md = .ok r) (settled : settledB p md i = true) :
    Strengthens (meaning p md) (strictMeaning p md) ∧ Settled p md i := by
  obtain ⟨ok, full⟩ := checkComplete_ok accepted
  exact ⟨kernelC_strengthens (check_kernelC ok full).1, settledB_sound settled⟩

/-- **`proved.diagnostic`.** A diagnostic statement means a single
silent branch in the semantics of `check_sound`. -/
theorem diagnostic_discharged {p : Sierra} {md : Meta} {i : Nat}
    (diag : diagnosticB p md i = true) : Silent p md i := by
  unfold diagnosticB at diag
  split at diag
  · rename_i op args brs src
    have notExported : exportsAt p md i = false := by simp [exportsAt, src]
    refine ⟨op, args, brs, src, ?_, Diagnostic.meaning_det op, ?_⟩
    · rw [strict_of_not_exports notExported]
      simp only [arithmeticMeaning, deferredAt, withInversion, src]
      exact meaning_of_sourceAt src
    · rintro b vs ws ⟨rfl, rfl, -⟩
      exact ⟨rfl, rfl⟩
  · cases diag

/-- Select the discharge for one indexed obligation, if any. -/
def dischargeAt (p : Sierra) (md : Meta) : Nat × ProofScope → Option DischargeId
  | (i, .deferred) => if settledB p md i then some .deferred_paired else none
  | (i, .external_debug) => if diagnosticB p md i then some .diagnostic else none
  | _ => none

/-- Every discharged obligation, in the order of `r.uses`. -/
def discharges (p : Sierra) (md : Meta) (r : Report) : List (Nat × ProofScope × DischargeId) :=
  r.uses.filterMap fun u => (dischargeAt p md u).map fun d => (u.1, u.2, d)

theorem dischargeAt_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {i : Nat} {s : ProofScope} {d : DischargeId}
    (accepted : checkComplete p c cert md = .ok r) (h : dischargeAt p md (i, s) = some d) :
    s = d.scope ∧ d.Holds p md i := by
  cases s with
  | deferred =>
    simp only [dischargeAt] at h
    split at h
    · rename_i settled
      cases h
      exact ⟨rfl, deferred_discharged accepted settled⟩
    · cases h
  | external_debug =>
    simp only [dischargeAt] at h
    split at h
    · rename_i diag
      cases h
      exact ⟨rfl, diagnostic_discharged diag⟩
    · cases h
  | _ => simp [dischargeAt] at h

/-- **Soundness of the report key.** Each row names an obligation the
kernel actually reported, the scope its identifier covers, and a proved
Prop at that statement. -/
theorem discharges_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {i : Nat} {s : ProofScope} {d : DischargeId}
    (accepted : checkComplete p c cert md = .ok r) (mem : (i, s, d) ∈ discharges p md r) :
    (i, s) ∈ r.uses ∧ s = d.scope ∧ d.Holds p md i := by
  obtain ⟨⟨j, t⟩, used, h⟩ := List.mem_filterMap.mp mem
  obtain ⟨e, sel, same⟩ := Option.map_eq_some_iff.mp h
  cases same
  exact ⟨used, dischargeAt_sound accepted sel⟩

end HairyCairoChecker.V1.Discharge
