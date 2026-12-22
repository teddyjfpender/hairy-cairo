import HairyCairoSpec.Casm.Step

/-! # The VM is deterministic

Memory is fixed for a whole run, so the instruction, the operand addresses, the operand values,
the result and therefore the next registers are all functions of the current registers.
`Step.det` states this; `Run.det` and `Run.prefix` lift it to runs. Two runs from the same state
agree on every common prefix, so every state a run of length `m` reaches lies on any longer run
from the same start. The range-check invariant (`Refine/RcSegment.lean`) uses this to place
every reachable state on the path to the terminal run the AIR proves.
-/

namespace HairyCairoSpec.Casm

/-- One VM step has at most one successor. -/
theorem Step.det {mem : Memory} {s t t' : Registers} (h : Step mem s t) (h' : Step mem s t') :
    t = t' := by
  cases h with
  | @mk _ _ o _ _ _ fetch dec _ dA oA dV oV pA pV rD _ hpc hap hfp =>
  cases h' with
  | @mk _ _ o' _ _ _ fetch' dec' _ dA' oA' dV' oV' pA' pV' rD' _ hpc' hap' hfp' =>
  rw [fetch] at fetch'
  cases fetch'
  rw [dec] at dec'
  cases dec'
  rw [dA] at dA'
  cases dA'
  rw [oA] at oA'
  cases oA'
  have hdst : o.dst = o'.dst := Option.some.inj (dV.symm.trans dV')
  have hop0 : o.op0 = o'.op0 := Option.some.inj (oV.symm.trans oV')
  rw [hop0] at pA
  rw [pA] at pA'
  cases pA'
  have hop1 : o.op1 = o'.op1 := Option.some.inj (pV.symm.trans pV')
  have ho : o = o' := by
    rcases o with ⟨d, a, b, r⟩
    rcases o' with ⟨d', a', b', r'⟩
    simp only at hdst hop0 hop1 rD rD'
    subst hdst hop0 hop1
    rw [rD, rD']
    rfl
  subst ho
  rcases t with ⟨pc, ap, fp⟩
  rcases t' with ⟨pc', ap', fp'⟩
  simp only at hpc hap hfp hpc' hap' hfp'
  rw [hpc] at hpc'
  rw [hap] at hap'
  cases hpc'
  cases hap'
  rw [← hfp, ← hfp']

/-- Two runs of the same length from the same state end in the same state. -/
theorem Run.det {mem : Memory} {n : Nat} {s t t' : Registers} (h : Run mem n s t)
    (h' : Run mem n s t') : t = t' := by
  induction h generalizing t' with
  | refl => cases h'; rfl
  | step hs _ ih =>
    cases h' with
    | step hs' hr' =>
      have := Step.det hs hs'
      subst this
      exact ih hr'

/-- Runs compose. -/
theorem Run.trans {mem : Memory} {m n : Nat} {s t u : Registers} (h : Run mem m s t)
    (h' : Run mem n t u) : Run mem (m + n) s u := by
  induction h with
  | refl => simpa using h'
  | step hs _ ih =>
    rw [Nat.add_right_comm]
    exact .step hs (ih h')

/-- **Prefix.** Of two runs from the same state, the shorter one is a prefix of the longer:
the longer run continues from where the shorter one stopped. -/
theorem Run.prefix {mem : Memory} {m n : Nat} {s t u : Registers} (h : Run mem m s t)
    (h' : Run mem n s u) (hle : m ≤ n) : Run mem (n - m) t u := by
  induction h generalizing n u with
  | refl => simpa using h'
  | @step k _ _ _ hs _ ih =>
    cases h' with
    | refl => omega
    | @step n' _ _ _ hs' hr' =>
      have := Step.det hs hs'
      subst this
      have := ih hr' (by omega)
      rwa [show n' + 1 - (k + 1) = n' - k by omega]

end HairyCairoSpec.Casm
