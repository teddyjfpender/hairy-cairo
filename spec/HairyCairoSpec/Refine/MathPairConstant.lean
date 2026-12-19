import HairyCairoSpec.Math.PairConstant
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoSpec.Refine.Libfuncs.Felt252
import HairyCairoSpec.Refine.LocalWitness

/-! # Exact paired constants and their complete zero-step VM witnesses -/

namespace HairyCairoSpec.Refine.MathPairConstant

open Math.PairConstant MathUnsigned Sierra Casm LocalWitness

/-- A single result variable containing the two limbs in mathematical order. -/
def answer (lo hi : Int) : Answer :=
  ⟨0, [(Math.PairConstant.split (value lo hi)).map Felt.ofNat']⟩

variable {lo hi : Int} {wrapped : Bool}

theorem limb_value {n : Int} (h : Limb n) : ((Felt.ofInt n).val : Int) = n := by
  rw [Felt.val_ofInt_of_nonneg h.1 (by have := h.2; have := PRIME_eq; omega),
    Int.toNat_of_nonneg h.1]

theorem limbs_nonzero (h : Admits true lo hi) :
    Felt.ofInt lo ≠ 0 ∨ Felt.ofInt hi ≠ 0 := by
  have left := limb_value h.1
  have right := limb_value h.2.1
  rcases h.2.2 rfl with low | high
  · exact .inl fun eq => low (by rw [eq] at left; exact left.symm)
  · exact .inr fun eq => high (by rw [eq] at right; exact right.symm)

theorem exact_cells (h : Admits wrapped lo hi) : (answer lo hi).outputs = [[Felt.ofInt lo, Felt.ofInt hi]] := by
  simp only [answer, decode_encode h, List.map_cons, List.map_nil, ← Felt.ofInt_natCast,
    Int.toNat_of_nonneg h.1.1, Int.toNat_of_nonneg h.2.1.1]

theorem exact_result (h : Admits wrapped lo hi) :
    Exact (constCells [lo, hi]) [] (answer lo hi) :=
  ⟨rfl, Nat.zero_lt_one, ⟨rfl, rfl, exact_cells h⟩, constCells_det _⟩

/-- Cell order, both original limb values, and the complete mathematical
number are fixed. A nonzero wrapper implies a positive number. -/
def Encoded (wrapped : Bool) (lo hi : Int) (a : Answer) : Prop :=
  a.branch = 0 ∧ ∃ x y : Felt, a.outputs = [[x, y]] ∧ (x.val : Int) = lo ∧ (y.val : Int) = hi ∧
    x.val + 2^128 * y.val = value lo hi ∧ value lo hi < 2^256 ∧
    (wrapped = true → 0 < value lo hi)

theorem encoded (h : Admits wrapped lo hi) : Encoded wrapped lo hi (answer lo hi) := by
  refine ⟨rfl, _, _, exact_cells h, limb_value h.1, limb_value h.2.1, ?_, bounded h, ?_⟩
  · unfold value
    have low := limb_value h.1
    have high := limb_value h.2.1
    omega
  · rintro rfl
    exact nonzero h

theorem conditional (h : Admits wrapped lo hi) {c : Compiled} {mem : Memory}
    {s t : Registers} {steps : Nat} {rs : List RefExpr} (built : constCellsImpl [lo, hi] rs = some c)
    (setting : c.Setting (constCells [lo, hi]) rs mem s [])
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome (constCells [lo, hi]) mem s t steps [] (answer lo hi).branch (answer lo hi).outputs := by
  obtain ⟨b, ys, out⟩ := constCellsImpl_sound built mem s t steps [] setting run exit
  have rel : (constCells [lo, hi]).rel b [] ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := out
    exact h
  obtain ⟨rfl, rfl⟩ := ((exact_result h).iff _ _).mp rel
  exact out

/-- The implementation needs no input references or memory reads. -/
def Realized (lo hi : Int) : Prop :=
  ∃ c mem, constCellsImpl [lo, hi] [] = some c ∧ c.size = 0 ∧
    c.Setting (constCells [lo, hi]) [] mem plain [] ∧
    RunIn mem (InRange 0 c.size) 0 plain plain ∧ ¬ InRange 0 c.size plain.pc ∧
    c.Outcome (constCells [lo, hi]) mem plain plain 0 [] (answer lo hi).branch (answer lo hi).outputs

theorem realized (h : Admits wrapped lo hi) : Realized lo hi := by
  let c : Compiled := ⟨[], [⟨.fallthrough, 0, 0, [[.imm lo, .imm hi]]⟩], 0, none⟩
  let mem : Memory := fun _ => some 0
  have setting : c.Setting (constCells [lo, hi]) [] mem plain [] := by
    refine ⟨?_, by decide, by decide, ?_, rfl, rfl, ?_, fun _ => rfl⟩
    · intro i pos; cases pos
    · intro br hit
      simp [c] at hit
      subst br
      change ¬ InRange 0 0 0
      decide
    · simp [RcHyp, c]
  have exit : ¬ InRange 0 c.size plain.pc := by change ¬ InRange 0 0 0; decide
  exact ⟨c, mem, rfl, rfl, setting, .done _, exit, conditional h rfl setting (.done _) exit⟩

end HairyCairoSpec.Refine.MathPairConstant
