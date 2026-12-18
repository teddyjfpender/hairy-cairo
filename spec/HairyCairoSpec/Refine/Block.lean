import HairyCairoSpec.Refine.Exec

/-! # Blocks of assertions

Most libfunc bodies are runs of `assert` instructions (`a = r`, optionally `ap++`) between the
few control-flow instructions. For such a block the registers after each instruction are known
in advance (`pc` moves by the instruction's size, `ap` by its `ap++`, `fp` stays), so a run through
the block is described by one fact per instruction, read at explicit registers:
`AssertsHold mem code s`. `RunIn.asserts` takes a run through a whole block in one step; the
libfunc proofs then only do the arithmetic. Nothing here is trusted: it is derived from
`RunIn.stepAt`, i.e. from the bit-level VM step.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- An instruction that only asserts: `a = r` with or without `ap++`. -/
def _root_.HairyCairoSpec.Casm.Instr.isAssert (i : Instr) : Bool :=
  match i.body with
  | .assertEq _ _ => true
  | _ => false

/-- The registers after one assertion. -/
def _root_.HairyCairoSpec.Casm.Registers.afterAssert (s : Registers) (i : Instr) : Registers :=
  ⟨s.pc + i.size, s.ap + incApBy i.incAp, s.fp⟩

/-- The registers after a block of assertions. -/
def _root_.HairyCairoSpec.Casm.Registers.afterAsserts (s : Registers) : List Instr → Registers
  | [] => s
  | i :: is => (s.afterAssert i).afterAsserts is

/-- What one assertion establishes at registers `s`. -/
def AssertHolds (mem : Memory) (i : Instr) (s : Registers) : Prop :=
  match i.body with
  | .assertEq a r => ∃ x, a.read mem s = some x ∧ r.eval mem s = some x
  | _ => False

/-- What a block of assertions establishes, instruction by instruction. -/
def AssertsHold (mem : Memory) : List Instr → Registers → Prop
  | [], _ => True
  | i :: is, s => AssertHolds mem i s ∧ AssertsHold mem is (s.afterAssert i)

theorem _root_.HairyCairoSpec.Casm.Registers.afterAsserts_pc (s : Registers) (code : List Instr) :
    (s.afterAsserts code).pc = s.pc + codeSize code := by
  induction code generalizing s with
  | nil => simp [Registers.afterAsserts, codeSize_nil]
  | cons i is ih =>
    simp only [Registers.afterAsserts, ih, Registers.afterAssert, codeSize_cons]; omega

theorem _root_.HairyCairoSpec.Casm.Registers.afterAsserts_fp (s : Registers) (code : List Instr) :
    (s.afterAsserts code).fp = s.fp := by
  induction code generalizing s with
  | nil => rfl
  | cons i is ih => simp only [Registers.afterAsserts, ih, Registers.afterAssert]

/-- The `ap` increase of a block. -/
def apIncs (code : List Instr) : Nat := (code.map fun i => incApBy i.incAp).sum

theorem _root_.HairyCairoSpec.Casm.Registers.afterAsserts_ap (s : Registers) (code : List Instr) :
    (s.afterAsserts code).ap = s.ap + apIncs code := by
  induction code generalizing s with
  | nil => simp [Registers.afterAsserts, apIncs]
  | cons i is ih =>
    simp only [Registers.afterAsserts, ih, Registers.afterAssert, apIncs, List.map_cons,
      List.sum_cons]
    omega

/-- **A run through a block of assertions.** If every word of the block is inside the region and
the run ends outside it, the run executes the whole block, establishing `AssertsHold`, and goes on
from the registers after it. -/
theorem _root_.HairyCairoSpec.Casm.RunIn.asserts {mem : Memory} {inside : Nat → Prop} :
    ∀ {code : List Instr} {n : Nat} {s u : Registers},
    code.all Instr.isAssert = true → code.all Instr.valid = true →
    Loaded mem s.pc (wordsOf code) → (∀ j, j < codeSize code → inside (s.pc + j)) →
    RunIn mem inside n s u → ¬ inside u.pc →
    AssertsHold mem code s ∧ ∃ m, n = code.length + m ∧ RunIn mem inside m (s.afterAsserts code) u
  | [], n, s, u, _, _, _, _, hrun, _ => ⟨trivial, n, by simp, hrun⟩
  | i :: is, n, s, u, hA, hv, hl, hin, hrun, hout => by
    simp only [List.all_cons, Bool.and_eq_true] at hA hv
    obtain ⟨hA₀, hA⟩ := hA
    obtain ⟨l₀, l₁⟩ := loaded_cons.mp hl
    have h0 : inside s.pc := by
      have := hin 0 (by rw [codeSize_cons]; have := i.size_pos; omega); simpa using this
    obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt h0 hout hv.1 l₀
    unfold Instr.isAssert at hA₀
    rcases i with ⟨b, inc⟩
    cases b <;> simp at hA₀
    rename_i a r
    obtain ⟨hx, hpc, hap, hfp⟩ := hsem
    have ht : t = s.afterAssert ⟨.assertEq a r, inc⟩ := by
      rcases t with ⟨tp, ta, tf⟩
      simp only [Registers.afterAssert] at hpc hap hfp ⊢
      rw [hpc, hap, hfp]
    subst ht
    have hin' : ∀ j, j < codeSize is →
        inside ((s.afterAssert ⟨.assertEq a r, inc⟩).pc + j) := by
      intro j hj
      have := hin (Instr.size ⟨.assertEq a r, inc⟩ + j) (by rw [codeSize_cons]; omega)
      simpa [Registers.afterAssert, Nat.add_assoc] using this
    obtain ⟨hh, m', rfl, hr⟩ := HairyCairoSpec.Casm.RunIn.asserts (code := is) hA hv.2 l₁ hin' hrest hout
    exact ⟨⟨hx, hh⟩, m', by simp [Nat.add_assoc, Nat.add_comm], hr⟩

/-! ## Reading cells at explicit registers -/

theorem rdAp (mem : Memory) (pc a f : Nat) (o : Int) (n : Nat) (h : (a : Int) + o = n) :
    CellRef.read mem ⟨pc, a, f⟩ ⟨.ap, o⟩ = mem n := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]; congr 1; simp only [Option.bind_some]; congr 1; omega

theorem rdShift {mem : Memory} {s : Registers} (pc : Nat) (d : Nat) (c : CellRef) :
    (c.shift d).read mem ⟨pc, s.ap + d, s.fp⟩ = c.read mem s :=
  CellRef.read_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl c

theorem rdSame {mem : Memory} {s : Registers} (pc : Nat) (c : CellRef) :
    c.read mem ⟨pc, s.ap, s.fp⟩ = c.read mem s :=
  CellRef.read_congr (s := s) (t := ⟨pc, s.ap, s.fp⟩) rfl rfl c

end HairyCairoSpec.Refine

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

theorem apIncs_eq_zero {code : List Instr} (h : ∀ i ∈ code, i.incAp = false) : apIncs code = 0 := by
  induction code with
  | nil => rfl
  | cons i is ih =>
    simp only [apIncs, List.map_cons, List.sum_cons] at ih ⊢
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]; rfl

end HairyCairoSpec.Refine
