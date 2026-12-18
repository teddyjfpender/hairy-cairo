import HairyCairoSpec.Refine.Libfuncs.ConstantDiv

/-! # Cost and agreement of two checked singleton-division implementations

The comparison is between the reference seven-assertion algorithm and the
biased six-assertion algorithm, each taking three range checks. Both costs
are read from the actual emitted fragments. Counts describe executed local
instructions before any scheduling or caller alignment, not gas prices.
-/

namespace HairyCairoSpec.Opt.DivisionCost

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Refine

/-- One fallthrough branch, exact step and AP counts, and static code size. -/
def cost (c : Compiled) (steps ap words : Nat) : Prop :=
  c.branches.map (fun b => (b.exit, b.steps, b.apChange)) =
      [(.fallthrough, .fixed steps, ap)] ∧
    c.rcUses = 3 ∧ c.code.length = steps ∧ c.size = words

/-- Read the reference costs directly from the checked implementation. -/
theorem reference {args : List RefExpr} {old : Compiled}
    (h : uintSafeDivmodImpl args = some old) : cost old 7 5 8 := by
  unfold uintSafeDivmodImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, _, _, _, _, _, h⟩ := h
  split at h
  case isFalse => cases h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Read the alternative costs directly from the checked implementation. -/
theorem biased {args : List RefExpr} {new : Compiled} {d : Nat}
    (h : constantDivImpl d args = some new) : cost new 6 4 7 := by
  unfold constantDivImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, _, _, _, _, _, h⟩ := h
  simp only [linear] at h
  split at h
  case isFalse => cases h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An actual successful exit. Each fragment may use its own memory and
registers. No relation between the two DivMod hint outputs is assumed. -/
def Exited (c : Compiled) (sem : LibfuncSem) (args : List RefExpr)
    (inputs : List HairyCairoSpec.Sierra.Value) (mem : Memory) (s t : Registers) (n : Nat) : Prop :=
  c.Setting sem args mem s inputs ∧
    RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc

private theorem exactTime {c : Compiled} {sem : LibfuncSem}
    {steps ap words n b : Nat} {mem : Memory} {s t : Registers} {vs ws : List HairyCairoSpec.Sierra.Value}
    (hc : cost c steps ap words) (h : c.Outcome sem mem s t n vs b ws) :
    n = steps ∧ t.ap = s.ap + ap := by
  obtain ⟨br, lookup, _, hap, _, time, _⟩ := h
  have eq := congrArg (fun xs => xs[b]?) hc.1
  simp only [List.getElem?_map, lookup, Option.map_some] at eq
  cases b with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at eq
    exact ⟨by rw [time, eq.2.1]; rfl, by rw [hap, eq.2.2]⟩
  | succ b => simp at eq

/-- Both successful runs on the same input values produce the same
outputs. They execute exactly seven and six steps respectively. Input
references need not match, since an earlier rewrite can move the stack. -/
theorem agree {N d : Nat} (small : d < factorLimit)
    {xs ys : List RefExpr} {old new : Compiled}
    (a : uintSafeDivmodImpl xs = some old) (b : constantDivImpl d ys = some new)
    {inputs : List HairyCairoSpec.Sierra.Value} {m₁ m₂ : Memory} {s₁ t₁ s₂ t₂ : Registers} {i j : Nat}
    (e : Exited old (rangedDivmod N (d+1)) xs inputs m₁ s₁ t₁ i)
    (f : Exited new (constantDivmod N d) ys inputs m₂ s₂ t₂ j) :
    i = 7 ∧ j = 6 ∧ t₁.ap = s₁.ap + 5 ∧ t₂.ap = s₂.ap + 4 ∧
    ∃ k outputs, old.Outcome (rangedDivmod N (d+1)) m₁ s₁ t₁ i inputs k outputs ∧
                 new.Outcome (constantDivmod N d) m₂ s₂ t₂ j inputs k outputs := by
  obtain ⟨u, out, ho⟩ := rangedDivmodImpl_sound (N := N) (L := d+1) small a
    m₁ s₁ t₁ i inputs e.1 e.2.1 e.2.2
  obtain ⟨v, out', hn⟩ := constantDivImpl_sound (N := N) small b
    m₂ s₂ t₂ j inputs f.1 f.2.1 f.2.2
  obtain ⟨hi, hao⟩ := exactTime (reference a) ho
  obtain ⟨hj, han⟩ := exactTime (biased b) hn
  refine ⟨hi, hj, hao, han, u, out, ho, ?_⟩
  have hn' := hn
  obtain ⟨_, _, _, _, _, _, _, ro⟩ := ho
  obtain ⟨_, _, _, _, _, _, _, rn⟩ := hn
  obtain ⟨rfl, rfl⟩ := rangedDivmod_det N (d+1) inputs u v out out' e.1.typed ro rn
  exact hn'

/-- Among any mixture of the two measured implementations, six steps
per eligible dynamic invocation is a lower bound. Equality holds exactly
when no executed invocation used the reference alternative. -/
theorem optimal (oldCalls newCalls : Nat) :
    6 * (oldCalls + newCalls) ≤ 7 * oldCalls + 6 * newCalls ∧
    (6 * (oldCalls + newCalls) = 7 * oldCalls + 6 * newCalls ↔ oldCalls = 0) := by
  omega

end HairyCairoSpec.Opt.DivisionCost
