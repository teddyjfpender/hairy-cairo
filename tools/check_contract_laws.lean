import HairyCairoSpec.Host.Contract
import HairyCairoSpec.Host.Issuance
import HairyCairoSpec.Host.CallABI

/-! Negative controls use the same specification and a different implementation.
A compiler could faithfully preserve the behaviour of either program. -/

open HairyCairoSpec.Host HairyCairoSpec.Host.Contract HairyCairoSpec.Host.Token
open HairyCairoSpec.Host.Token.Issuance
namespace Controls

private def policy : Policy := ⟨10,11⟩
private def start : Book := ⟨funded 10 11 25,25⟩
private def steal : Op := .use (.delegated 10 33 11 22 1)

-- A faulty lowering that simply ignores the spender on the delegated path.
private def broken (p : Policy) (s : Book) : Op → Reply
  | .use (.delegated t _ a b n) => dispatch p s (.use (.transfer t a b n))
  | a => dispatch p s a

example : (dispatch policy start steal).fault = some .denied := by decide
example : (broken policy start steal).book.accounts.balance 10 22 = 1 := by decide

-- A valid supply-preserving move alone cannot satisfy the independent law.
example : ¬ Verified (law policy) (executable broken) policy := by
  intro h
  have inv : Valid policy start :=
    ⟨funded_valid .., by change 25 < 2^256; decide, funded_supply 10 11 25⟩
  have bad := (h.step start steal (broken policy start steal) inv rfl).2 trivial
  have impossible : 1 ≤ 0 := (bad.2 rfl).2
  exact (by decide : ¬ 1 ≤ 0) impossible

-- Typed payload controls include aliasing, unassigned cells and empty spans.
private def words : CallABI.View := fun i => if i = 7 then some 13 else none
example : CallABI.decode words 1 0 (2,7) (2,8) = some ⟨false,[13]⟩ := by decide
example : CallABI.decode words 1 1 (2,7) (2,8) = some ⟨true,[13]⟩ := by decide
example : CallABI.decode words 1 2 (2,7) (2,8) = none := by decide
example : CallABI.decode words 1 0 (2,7) (3,8) = none := by decide
example : CallABI.decode words 1 0 (2,8) (2,7) = none := by decide
example : CallABI.decode words 1 0 (2,8) (2,9) = none := by decide
example : CallABI.decode words 0 0 (2,7) (2,8) = none := by decide
example : CallABI.decode words 0 0 (2,8) (2,8) = some ⟨false,[]⟩ := by decide

#print axioms Verified.compile
#print axioms Verified.history
#print axioms Verified.exists_history
#print axioms atomic
#print axioms verified
#print axioms CallABI.decode_iff
#print axioms CallABI.relocate
end Controls
