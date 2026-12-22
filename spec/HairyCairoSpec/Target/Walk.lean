import HairyCairoSpec.Target.Prover
import HairyCairoSpec.Target.Steps
import HairyCairoSpec.Refine.Libfuncs.Mem

/-! # Running a fragment from the values in its cells

`Walk` turns the code of a libfunc into the list of facts that its cells must satisfy for the VM
to run through it. It is defined by recursion on the instructions, so `simp` computes it. The
theorem `Walk.climb` gives the run. Thus a progress proof for a libfunc is only arithmetic about
the values that the prover writes.

The walk goes forward only, and a jump goes past instructions of the fragment or leaves it. Backward jumps inside a fragment, calls and computed jumps are
outside.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- A run in which the program counter rises, except perhaps in the last step. Every state but the
last has it in `[lo, hi)`, and `ap` stays below that of the last state. -/
inductive Climb (m : Memory) (hi : Nat) : Nat → Nat → Registers → Registers → Prop where
  /-- Stop. -/
  | done {lo : Nat} (x : Registers) : Climb m hi lo 0 x x
  /-- One step, then a run at higher addresses. -/
  | step {lo n : Nat} {x y t : Registers} : lo ≤ x.pc → x.pc < hi → x.ap ≤ t.ap → Step m x y →
      Climb m hi (x.pc + 1) n y t → Climb m hi lo (n + 1) x t

variable {m : Memory} {hi lo n : Nat} {x t : Registers}

theorem Climb.lower (h : Climb m hi lo n x t) {lo' : Nat} (le : lo' ≤ lo) : Climb m hi lo' n x t := by
  cases h with
  | done => exact .done _
  | step a b c d e => exact .step (Nat.le_trans le a) b c d e

theorem Climb.rises (h : Climb m hi lo n x t) : x.ap ≤ t.ap := by
  cases h with
  | done => exact Nat.le_refl _
  | step _ _ c => exact c

theorem Climb.mono {m' : Memory} (le : m.Le m') (h : Climb m hi lo n x t) : Climb m' hi lo n x t := by
  induction h with
  | done => exact .done _
  | step a b c d _ ih => exact .step a b c (d.mono le) ih

/-- The run as a run in the sense of the refinement theorems. -/
theorem Climb.runS (h : Climb m hi lo n x t) :
    RunS m (fun y => (lo ≤ y.pc ∧ y.pc < hi) ∧ y.ap ≤ t.ap) n x t := by
  induction h with
  | done => exact .done _
  | step a b c d _ ih =>
    exact .step ⟨⟨a, b⟩, c⟩ d (ih.mono fun y h => ⟨⟨by omega, h.1.2⟩, h.2⟩)

/-- **What the cells must hold for the code to run from entry registers `s`.** `code` starts `o`
words after the entry, control is `w` words further, and `ap` has grown by `d`. `K` receives the
program counter and the growth of `ap` where control leaves. -/
def Walk (m : Memory) (s : Registers) (K : Nat → Nat → Prop) : List Instr → Nat → Nat → Nat → Prop
  | [], w, o, d => K (s.pc + o + w) d
  | i :: is, w, o, d =>
    if w ≠ 0 then i.size ≤ w ∧ Walk m s K is (w - i.size) (o + i.size) d
    else
      let at_ : Registers := ⟨s.pc + o, s.ap + d, s.fp⟩
      match i.body with
      | .assertEq a r => (∃ x, a.read m at_ = some x ∧ r.eval m at_ = some x) ∧
          Walk m s K is 0 (o + i.size) (d + incApBy i.incAp)
      | .addAp (.imm k) => (0 ≤ k ∧ (d : Int) + k < 2 ^ 32) ∧ Walk m s K is 0 (o + 2) (d + k.toNat)
      | .jump (.imm k) true => K ((s.pc + o + (Felt.ofInt k).val) % PRIME) (d + incApBy i.incAp) ∨
          (2 ≤ k ∧ k < 2 ^ 32) ∧ Walk m s K is (k.toNat - 2) (o + 2) (d + incApBy i.incAp)
      | .jnz (.imm k) c => ∃ x, c.read m at_ = some x ∧
          (x = 0 → Walk m s K is 0 (o + 2) (d + incApBy i.incAp)) ∧
          (x ≠ 0 → K ((s.pc + o + (Felt.ofInt k).val) % PRIME) (d + incApBy i.incAp) ∨
            (2 ≤ k ∧ k < 2 ^ 32) ∧ Walk m s K is (k.toNat - 2) (o + 2) (d + incApBy i.incAp))
      | _ => False

/-- Jumped-over code. -/
theorem Walk.skip {s : Registers} {K : Nat → Nat → Prop} {rest : List Instr} :
    ∀ {xs : List Instr} {w o d : Nat}, codeSize xs ≤ w → Walk m s K rest (w - codeSize xs) (o + codeSize xs) d →
      Walk m s K (xs ++ rest) w o d
  | [], w, o, d, _, h => by simpa [codeSize] using h
  | i :: is, w, o, d, le, h => by
    have := i.size_pos
    rw [codeSize_cons] at le h
    rw [List.cons_append, Walk, ite_eq_left (by omega)]
    exact ⟨by omega, Walk.skip (by omega) (by rwa [Nat.sub_sub, Nat.add_assoc])⟩

/-- **The run exists.** `[fp - 1]` must be set, because most instructions read it as an unused
operand. In a function it is the saved return address. -/
theorem Walk.climb {s : Registers} {K : Nat → Nat → Prop} (small : s.ap < 2 ^ 64)
    (link : 1 ≤ s.fp ∧ (m (s.fp - 1)).isSome) :
    ∀ {code : List Instr} {w o d : Nat}, Walk m s K code w o d → code.all Instr.valid = true →
      Loaded m (s.pc + o) (wordsOf code) → s.pc + o + codeSize code < 2 ^ 64 →
      ∃ n t, n ≤ code.length ∧ K t.pc (t.ap - s.ap) ∧ s.ap + d ≤ t.ap ∧ t.fp = s.fp ∧
        Climb m (s.pc + o + codeSize code) (s.pc + o + w) n ⟨s.pc + o + w, s.ap + d, s.fp⟩ t := by
  have hP := PRIME_eq
  intro code
  induction code with
  | nil =>
    intro w o d h _ _ _
    exact ⟨0, ⟨s.pc + o + w, s.ap + d, s.fp⟩, Nat.le_refl _, by simpa [Walk] using h, Nat.le_refl _,
      rfl, .done _⟩
  | cons i is ih =>
    intro w o d h hv hl hb
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨l₁, l₂⟩ := loaded_cons.mp hl
    rw [codeSize_cons] at hb ⊢
    have pos := i.size_pos
    simp only [Walk] at h
    split at h
    · obtain ⟨le, h⟩ := h
      obtain ⟨n, t, len, k, ap, fp, run⟩ := ih h hv.2 (by rw [← Nat.add_assoc]; exact l₂) (by omega)
      rw [show s.pc + (o + i.size) + (w - i.size) = s.pc + o + w by omega,
        show s.pc + (o + i.size) + codeSize is = s.pc + o + (i.size + codeSize is) by omega] at run
      exact ⟨n, t, by simp; omega, k, ap, fp, run⟩
    · rename_i w0
      obtain rfl : w = 0 := Classical.not_not.mp w0
      -- One step into the rest of the code.
      have onward : ∀ {w' o' d' : Nat}, o < o' + w' → d ≤ d' → o' = o + i.size →
          Step m ⟨s.pc + o, s.ap + d, s.fp⟩ ⟨s.pc + o' + w', s.ap + d', s.fp⟩ →
          Walk m s K is w' o' d' →
          ∃ n t, n ≤ (i :: is).length ∧ K t.pc (t.ap - s.ap) ∧ s.ap + d ≤ t.ap ∧ t.fp = s.fp ∧
            Climb m (s.pc + o + (i.size + codeSize is)) (s.pc + o) n ⟨s.pc + o, s.ap + d, s.fp⟩ t := by
        intro w' o' d' hw hd ho step h
        subst ho
        obtain ⟨n, t, len, k, ap, fp, run⟩ := ih h hv.2 (by rw [← Nat.add_assoc]; exact l₂) (by omega)
        rw [show s.pc + (o + i.size) + codeSize is = s.pc + o + (i.size + codeSize is) by omega] at run
        exact ⟨n + 1, t, by simp; omega, k, by omega, fp,
          .step (Nat.le_refl _) (by simp; omega) (by simp; omega) step (run.lower (by simp; omega))⟩
      -- One step out of the code.
      have out : ∀ {pc d' : Nat}, d ≤ d' →
          Step m ⟨s.pc + o, s.ap + d, s.fp⟩ ⟨pc, s.ap + d', s.fp⟩ → K pc d' →
          ∃ n t, n ≤ (i :: is).length ∧ K t.pc (t.ap - s.ap) ∧ s.ap + d ≤ t.ap ∧ t.fp = s.fp ∧
            Climb m (s.pc + o + (i.size + codeSize is)) (s.pc + o) n ⟨s.pc + o, s.ap + d, s.fp⟩ t := by
        intro pc d' hd step k
        exact ⟨1, ⟨pc, s.ap + d', s.fp⟩, by simp, by simpa using k, by simp; omega, rfl,
          .step (Nat.le_refl _) (by simp; omega) (by simp; omega) step (.done _)⟩
      have size2 : i.size = 2 → o + 2 = o + i.size := fun h => by rw [h]
      rcases i with ⟨b, inc⟩
      rw [Nat.add_zero]
      cases b with
      | assertEq a r =>
        obtain ⟨⟨x, ha, hr⟩, h⟩ := h
        exact onward (w' := 0) (by omega) (Nat.le_add_right _ _) rfl
          (by simpa [Nat.add_assoc] using step_assert hv.1 l₁ ha hr link) h
      | addAp r =>
        cases r with
        | imm k =>
          obtain ⟨⟨k0, k1⟩, h⟩ := h
          have e : (s.ap + d + (Felt.ofInt k).val) % PRIME = s.ap + (d + k.toNat) := by
            rw [Felt.val_ofInt_of_nonneg k0 (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hinc : inc = false := by
            have := hv.1; simp only [Instr.valid, Bool.and_eq_true] at this; simpa using this.2
          subst hinc
          have st := step_addAp (s := ⟨s.pc + o, s.ap + d, s.fp⟩) l₁ link
          simp only [e] at st
          exact onward (w' := 0) (by omega) (Nat.le_add_right _ _) (size2 rfl)
            (by simpa [Nat.add_assoc] using st) h
        | _ => exact h.elim
      | jump tg rel =>
        cases tg with
        | deref => cases rel <;> exact h.elim
        | imm k =>
          cases rel with
          | false => exact h.elim
          | true =>
            have st := step_jump (s := ⟨s.pc + o, s.ap + d, s.fp⟩) l₁ link
            rcases h with h | ⟨⟨k0, k1⟩, h⟩
            · exact out (Nat.le_add_right _ _) (by simpa [Nat.add_assoc] using st) h
            · have e : (s.pc + o + (Felt.ofInt k).val) % PRIME = s.pc + (o + 2) + (k.toNat - 2) := by
                rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              simp only [e] at st
              exact onward (by omega) (Nat.le_add_right _ _) (size2 rfl) (by simpa [Nat.add_assoc] using st) h
      | jnz tg c =>
        cases tg with
        | deref => exact h.elim
        | imm k =>
          obtain ⟨x, hx, z, nz⟩ := h
          have st := step_jnz hv.1 l₁ hx link
          by_cases x0 : x = 0
          · simp only [x0, ite_true] at st
            exact onward (w' := 0) (by omega) (Nat.le_add_right _ _) (size2 rfl)
              (by simpa [Nat.add_assoc] using st) (z x0)
          · simp only [x0, ite_false] at st
            rcases nz x0 with k' | ⟨⟨k0, k1⟩, h⟩
            · exact out (Nat.le_add_right _ _) (by simpa [Nat.add_assoc] using st) k'
            · have e : (s.pc + o + (Felt.ofInt k).val) % PRIME = s.pc + (o + 2) + (k.toNat - 2) := by
                rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              rw [e] at st
              exact onward (by omega) (Nat.le_add_right _ _) (size2 rfl) (by simpa [Nat.add_assoc] using st) h
      | _ => exact h.elim

end HairyCairoSpec.Target
