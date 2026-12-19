/-! # Relative unconditional jumps

An offset counts words from the first word of the jump, including for
backward edges. The immediate is data. A jump consumes one instruction,
preserves both stack pointers and has no data result. -/

namespace HairyCairoSpec.Math.Jump

/-- Independent rule for a relative jump. -/
def version := "hc-math/jump/v1"

/-- Add the canonical residue of the relative offset, reducing the sum again. -/
def destination (p base : Nat) (offset : Int) :=
  (base + (offset % (p : Int)).toNat) % p

/-- Both directions, including a negative offset, reach the designated address. -/
theorem lands {p start target : Nat} (hs : start < p) (ht : target < p) :
    destination p start ((target : Int) - start) = target := by
  unfold destination
  by_cases forward : start ≤ target
  · rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [← Int.add_mul_emod_self_right ((target : Int) - start) 1 p, Int.one_mul,
      Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- Final PC, AP, FP and exact instruction count. -/
def transfer (p pc ap fp : Nat) (offset : Int) : Nat × Nat × Nat × Nat :=
  (destination p pc offset, ap, fp, 1)

theorem jump {p pc target : Nat} (hs : pc < p) (ht : target < p) (ap fp : Nat) :
    transfer p pc ap fp ((target : Int) - pc) = (target, ap, fp, 1) := by
  simp only [transfer, lands hs ht]

end HairyCairoSpec.Math.Jump
