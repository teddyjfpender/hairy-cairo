import HairyCairoSpec.Math.GasRead

/-! # The exact source program reading both gas balances

The input is the counter available to main after the runner has prepaid
the entry wallet. The two source reads have no side effects. The cost
profile prices each materialized cell independently of compiler output.
-/

namespace HairyCairoSpec.Source.GasBalance

open HairyCairoSpec.Math.GasRead

/-- Exact bytes shared by both target releases. -/
def text : ByteArray := r#"use core::testing::{get_available_gas, get_unspent_gas};

fn main() -> (u128, u128) {
    (get_available_gas(), get_unspent_gas())
}
"#.toUTF8

/-- Every implicit gas input accepted by the gas-token ABI. -/
abbrev Input := Fin (2^64)

/-- A cell materialized on the stack costs one regular step. -/
def store (width : Nat) := width * 100

/-- Both reads precede the one-cell gas return and the two-cell tuple.
Reading the token and assembling the tuple itself are free. -/
def reserve := store 1 + store 2

/-- Each source call threads the token to the next call. -/
def Reads (g token a u : Nat) : Prop :=
  ∃ after, Law .available g after a ∧ Law (.unspent reserve) after token u

/-- The original counter and the two successive ordinary observations. -/
def result (g : Input) : Nat × Nat × Nat :=
  (g.val,observe .available g.val,observe (.unspent reserve) g.val)

theorem read_iff (g : Input) (token a u : Nat) :
    Reads g.val token a u ↔ token = g.val ∧ a = g.val ∧ u = g.val + reserve := by
  have av : Fits .available := by decide
  have un : Fits (.unspent reserve) := by decide
  constructor
  · rintro ⟨after,ha,hu⟩
    obtain ⟨_,rfl,rfl⟩ := (exact_read av).mp ha
    obtain ⟨_,rfl,rfl⟩ := (exact_read un).mp hu
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨g.val,(exact_read av).mpr ⟨g.isLt,rfl,rfl⟩,(exact_read un).mpr ⟨g.isLt,rfl,rfl⟩⟩

theorem evaluates (g : Input) :
    Reads g.val (result g).1 (result g).2.1 (result g).2.2 :=
  (read_iff g ..).mpr ⟨rfl,rfl,rfl⟩

theorem bounded (g : Input) :
    (result g).1 < 2^64 ∧ (result g).2.1 < 2^128 ∧ (result g).2.2 < 2^128 := by
  obtain ⟨_,a,u⟩ := evaluates g
  exact ⟨g.isLt,a.2.2.1,u.2.2.1⟩

/-- If the initial budget funded this entry, the second read recovers
the original budget. This statement also covers zero available gas. -/
theorem prepaid (budget : Nat) (paid : reserve ≤ budget) (legal : budget-reserve < 2^64) :
    result ⟨budget-reserve,legal⟩ = (budget-reserve,budget-reserve,budget) := by
  simp [result,observe,Op.extra,Nat.sub_add_cancel paid]

end HairyCairoSpec.Source.GasBalance
