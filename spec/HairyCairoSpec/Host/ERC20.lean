import HairyCairoSpec.Host.Cells

/-! # The storage footprint of a token

The storage footprint of the OpenZeppelin 4.0.1 test at two distinct
addresses. The runner independently derives the bases from storage paths.
Separation is proved here by integer arithmetic on this footprint only.
-/

namespace HairyCairoSpec.Host.Token.ERC20
open Cells

/-- Two holder slots and one delegated spending slot per instance. -/
def layout : Layout where
  listed t k := (t == 12345 || t == 12346) &&
    decide (k = .balance 11 ∨ k = .balance 22 ∨ k = .allowance 11 33)
  base _ k :=
    if k = .balance 11 then
      2765693523817833939885886381012366703403886748683045523386205555847884664408
    else if k = .balance 22 then
      1732814661870420717486541230940812730321001126940705334396528975586524122057
    else
      1551600545697079489585103262588492346140045398488422141700586040634195677135

theorem separate : layout.Separate := by
  intro t a b ha hb ne
  simp only [layout, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  rcases ha.2 with rfl | rfl | rfl <;> rcases hb.2 with rfl | rfl | rfl <;>
    first | contradiction | (simp only [layout]; decide)

/-- Both allowance and balances start at zero before issuance. -/
def empty : State := ⟨fun _ _ => 0, []⟩

/-- Initial token cells, excluding the constructor event prefix. -/
def issued (n : Amount) : State :=
  write layout empty 12345 (.balance 11) n.val

theorem issuance (n : Amount) : view layout (issued n) = funded 12345 11 n := by
  have h : layout.listed 12345 (.balance 11) := by decide
  simp only [view, issued, funded, Ledger.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · funext t a
    rw [read_write separate empty _ _ h]
    simp [Cells.read, empty]
  · funext t a b
    rw [read_write separate empty _ _ h]
    simp [Cells.read, empty]

/-- Arbitrary initial u256 issuance, action sequences and reservation budgets.
The premise restricts which storage paths can be accessed. -/
theorem preserve (n : Amount) (p : List (Nat × Action)) (g : Nat)
    (covered : Covers layout p) :
    let s := issued n
    let r := observe layout (execute layout s (compile p) s g)
    r = batch step (funded 12345 11 n) p (funded 12345 11 n) g ∧
    Supply r.world 12345 n.val := by
  have v : (view layout (issued n)).Valid := by rw [issuance]; exact funded_valid ..
  constructor
  · rw [execute_correct separate _ _ _ _ v covered, issuance]
  · apply Cells.supply separate _ _ _ _ _ v covered
    rw [issuance]
    exact funded_supply ..

end HairyCairoSpec.Host.Token.ERC20
