import HairyCairoSpec.Refine.Implements

/-! # Proof tools for libfunc bodies

Small lemmas the per-libfunc proofs share: taking the first step of a run at a known
instruction, stopping at an exit, and moving reference values between states that agree on
`ap` and `fp`.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The first step of a run that starts inside and ends outside, at a loaded instruction. -/
theorem _root_.HairyCairoSpec.Casm.RunIn.stepAt {mem : Memory} {inside : Nat → Prop} {n : Nat} {s u : Registers}
    {ins : Instr} (h : RunIn mem inside n s u) (hin : inside s.pc) (hout : ¬ inside u.pc)
    (hv : ins.valid = true) (hl : Loaded mem s.pc ins.words) :
    ∃ t m, n = m + 1 ∧ ins.Sem mem s t ∧ RunIn mem inside m t u := by
  have hne : u.pc ≠ s.pc := fun he => hout (he ▸ hin)
  obtain ⟨t, m, rfl, _, hs, hr⟩ := h.first hne
  exact ⟨t, m, rfl, Instr.sem_of_step hv hl hs, hr⟩

theorem CellRef.read_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (c : CellRef) : c.read mem t = c.read mem s := by
  simp [CellRef.read, CellRef.addr, Registers.base]
  cases c.register <;> simp [hap, hfp]

theorem DerefOrImm.eval_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (b : DerefOrImm) : b.eval mem t = b.eval mem s := by
  cases b <;> simp [DerefOrImm.eval, CellRef.read_congr hap hfp]

theorem CellExpr.eval_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (e : CellExpr) : e.eval mem t = e.eval mem s := by
  cases e with
  | deref c => simp [CellExpr.eval, CellRef.read_congr hap hfp]
  | doubleDeref c k => simp [CellExpr.eval, CellRef.read_congr hap hfp]
  | imm v => rfl
  | binOp op a b =>
    cases op <;> simp [CellExpr.eval, CellRef.read_congr hap hfp, DerefOrImm.eval_congr hap hfp]

theorem evalRefs_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (rs : List RefExpr) : evalRefs mem t rs = evalRefs mem s rs := by
  unfold evalRefs RefExpr.eval
  congr 1; funext r; congr 1; funext e; exact CellExpr.eval_congr hap hfp e

/-- A relative jump by a small non-negative immediate from a real address lands where expected. -/
theorem relJump_small {pc : Nat} {k : Int} (hpc : pc < 2 ^ 65) (h0 : 0 ≤ k) (h1 : k < 2 ^ 32) :
    (pc + (Felt.ofInt k).val) % PRIME = pc + k.toNat := by
  rw [Felt.val_ofInt_of_nonneg h0 (by rw [PRIME_eq]; omega), PRIME_eq]
  omega

/-- `ap += k` for a small `k` from a real address. -/
theorem apAdd_small {ap : Nat} {k : Int} (hap : ap < 2 ^ 65) (h0 : 0 ≤ k) (h1 : k < 2 ^ 32) :
    (ap + (Felt.ofInt k).val) % PRIME = ap + k.toNat := relJump_small hap h0 h1

/-- Reading the value of a one-cell deref reference. -/
theorem evalRefs_single_deref {mem : Memory} {s : Registers} {c : CellRef} {vs : List Value} :
    evalRefs mem s [[.deref c]] = some vs ↔ ∃ x, c.read mem s = some x ∧ vs = [[x]] := by
  simp only [evalRefs, RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨x, hx, _, rfl, rfl⟩, _, rfl, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨[x], ⟨x, hx, [], rfl, rfl⟩, [], rfl, rfl⟩

theorem evalRefs_nil (mem : Memory) (s : Registers) : evalRefs mem s [] = some [] := rfl

theorem evalRefs_cons {mem : Memory} {s : Registers} {r : RefExpr} {rs : List RefExpr}
    {vs : List Value} :
    evalRefs mem s (r :: rs) = some vs ↔
      ∃ v vs', r.eval mem s = some v ∧ evalRefs mem s rs = some vs' ∧ vs = v :: vs' := by
  simp only [evalRefs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨v, hv, vs', hvs, rfl⟩; exact ⟨v, vs', hv, hvs, rfl⟩
  · rintro ⟨v, vs', hv, hvs, rfl⟩; exact ⟨v, hv, vs', hvs, rfl⟩

end HairyCairoSpec.Refine

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- Reading a buffer reference `[c] + k`: the pointer value plus `k`. -/
theorem RefExpr.eval_asBuffer {mem : Memory} {s : Registers} {r : RefExpr} {c : CellRef} {k : Nat}
    {v : Value} (h : r.asBuffer = some (c, k)) (hv : r.eval mem s = some v) :
    ∃ p, c.read mem s = some p ∧ v = [p + Felt.ofInt k] := by
  unfold RefExpr.asBuffer at h
  split at h
  · cases h
    simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨p, hp, _, rfl, rfl⟩ := hv
    refine ⟨p, hp, ?_⟩
    have : Felt.ofInt ((0 : Nat) : Int) = 0 := by decide
    rw [this]; simp
  · rename_i c' k'
    split at h
    · rename_i hk
      cases h
      simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval, DerefOrImm.eval,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Option.map_some] at hv
      obtain ⟨_, ⟨p, hp, rfl⟩, _, rfl, rfl⟩ := hv
      refine ⟨p, hp, ?_⟩
      rw [Int.toNat_of_nonneg hk]
    · cases h
  · cases h

theorem CellRef.read_ap0 (mem : Memory) (s : Registers) :
    CellRef.read mem s ⟨.ap, 0⟩ = mem s.ap := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]
  simp

theorem read_ap (mem : Memory) (s : Registers) (o : Int) (h : 0 ≤ (s.ap : Int) + o) :
    CellRef.read mem s ⟨.ap, o⟩ = mem ((s.ap : Int) + o).toNat := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq h]; rfl

/-- The value of the output buffer `[c] + (k + j)`. -/
theorem evalRefs_buffer {mem : Memory} {s : Registers} {c : CellRef} {p : Felt} {k : Int}
    (hp : c.read mem s = some p) :
    (RefExpr.eval mem s [.binOp .add c (.imm k)]) = some [p + Felt.ofInt k] := by
  simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hp]

end HairyCairoSpec.Refine
