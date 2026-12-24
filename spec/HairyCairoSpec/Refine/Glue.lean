import HairyCairoSpec.Refine.Exec

/-! # `function_call` and `return`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/function_call.rs` and
`compiler.rs` (`return`). `function_call<f>` is `call rel k` with the arguments already on the
stack at `[ap - n] .. [ap - 1]`; `return` is `ret` with the results at `[ap - m] .. [ap - 1]`.

These are not single-statement refinements (the callee runs in between), so they are stated as
frame lemmas: `call` saves the caller's `fp` and return address and opens a frame in which the
caller's `[ap + o]` is the callee's `[fp + (o - 2)]`; a `ret` from a callee that kept its `fp`
resumes the caller right after the `call`, with the caller's `fp` and the callee's final `ap`.
Composing these with a whole-function proof is the open whole-program theorem (see
`docs/spec/05-lean-spec.md`).
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- `call rel k`. -/
def callInstr (k : Int) : Instr := ⟨.call (.imm k) true, false⟩

/-- `ret`. -/
def retInstr : Instr := ⟨.ret, false⟩

theorem callInstr_size (k : Int) : (callInstr k).size = 2 := rfl

/-- What one `call rel k` step does. -/
theorem call_step {mem : Memory} {s t : Registers} {k : Int} (hv : (callInstr k).valid = true)
    (hl : Loaded mem s.pc (callInstr k).words) (h : Step mem s t) :
    mem s.ap = some (Felt.ofNat' s.fp) ∧ mem (s.ap + 1) = some (Felt.ofNat' (s.pc + 2)) ∧
      t.pc = (s.pc + (Felt.ofInt k).val) % PRIME ∧ t.ap = s.ap + 2 ∧ t.fp = s.ap + 2 := by
  obtain ⟨v, hv', h0, h1, hpc, hap, hfp⟩ := Instr.sem_of_step hv hl h
  simp only [DerefOrImm.eval, Option.some.injEq] at hv'
  subst hv'
  exact ⟨h0, h1, hpc, hap, hfp⟩

/-- The caller's `[ap + o]` is the callee's `[fp + (o - 2)]`. -/
theorem read_callee {mem : Memory} {s t : Registers} (hfp : t.fp = s.ap + 2) (o : Int) :
    CellRef.read mem s ⟨.ap, o⟩ = CellRef.read mem t ⟨.fp, o - 2⟩ := by
  simp only [CellRef.read, CellRef.addr, Registers.base, hfp]
  have : addr (s.ap + 2) (o - 2) = addr s.ap o := by
    unfold addr
    have : ((s.ap + 2 : Nat) : Int) + (o - 2) = (s.ap : Int) + o := by omega
    simp only [this]
  rw [this]

/-- What one `ret` step does when the frame holds a real return address and `fp`. -/
theorem ret_step {mem : Memory} {u v : Registers} {pc₀ fp₀ : Nat} (hl : Loaded mem u.pc retInstr.words)
    (h : Step mem u v) (h2 : 2 ≤ u.fp)
    (hfp : mem (u.fp - 2) = some (Felt.ofNat' fp₀)) (hpc : mem (u.fp - 1) = some (Felt.ofNat' pc₀))
    (hfp₀ : fp₀ < PRIME) (hpc₀ : pc₀ < PRIME) :
    v.pc = pc₀ ∧ v.fp = fp₀ ∧ v.ap = u.ap := by
  obtain ⟨r, f, hr, hf, hvpc, hvap, hvfp⟩ := Instr.sem_of_step (ins := retInstr) rfl hl h
  have e1 : CellRef.read mem u ⟨.fp, -1⟩ = mem (u.fp - 1) := by
    simp only [CellRef.read, CellRef.addr, Registers.base]
    rw [addr_eq (by omega)]; simp only [Option.bind_some]; congr 1; omega
  have e2 : CellRef.read mem u ⟨.fp, -2⟩ = mem (u.fp - 2) := by
    simp only [CellRef.read, CellRef.addr, Registers.base]
    rw [addr_eq (by omega)]; simp only [Option.bind_some]; congr 1; omega
  rw [e1, hpc] at hr
  rw [e2, hfp] at hf
  cases hr; cases hf
  refine ⟨?_, ?_, hvap⟩
  · rw [hvpc, Felt.val_ofNat']; exact Nat.mod_eq_of_lt hpc₀
  · rw [hvfp, Felt.val_ofNat']; exact Nat.mod_eq_of_lt hfp₀

/-- Call/return round trip: a callee that returns with the frame `call` opened (and the two
saved cells untouched, which write-once memory guarantees) resumes the caller after the
`call`, with the caller's `fp`. -/
theorem call_ret {mem : Memory} {s t u v : Registers} {k : Int}
    (hv : (callInstr k).valid = true) (hl : Loaded mem s.pc (callInstr k).words)
    (hcall : Step mem s t) (hpc : s.pc < 2 ^ 64) (hfp : s.fp < 2 ^ 64)
    (hkeep : u.fp = t.fp) (hlr : Loaded mem u.pc retInstr.words) (hret : Step mem u v) :
    v.pc = s.pc + 2 ∧ v.fp = s.fp ∧ v.ap = u.ap := by
  obtain ⟨h0, h1, -, -, htfp⟩ := call_step hv hl hcall
  have hlt : ∀ n, n < 2 ^ 64 + 2 → n < PRIME := by intro n hn; rw [PRIME_eq]; omega
  exact ret_step hlr hret (by omega) (by rw [hkeep, htfp]; simpa using h0)
    (by rw [hkeep, htfp]; simpa using h1) (hlt _ (by omega)) (hlt _ (by omega))

/-- Return values at `[ap - m + i]` read the same before and after `ret`. -/
theorem read_after_ret {mem : Memory} {u v : Registers} (hap : v.ap = u.ap) (o : Int) :
    CellRef.read mem v ⟨.ap, o⟩ = CellRef.read mem u ⟨.ap, o⟩ := by
  simp [CellRef.read, CellRef.addr, Registers.base, hap]

end HairyCairoSpec.Refine
