import HairyCairoChecker.SourceSierra.Fees.Public
import HairyCairoChecker.SourceSierra.Transfer.Code

/-!
# The unmetered payment entries emitted by Cairo 2.22.0

Retain the declaration position of every operation alongside its meaning.
A call checks the helper entry and its typed declaration. The split and
surcharge entries differ in their operands, arithmetic and error branches.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open CairoFee128 (Policy)
open HairyCairoSpec
open Transfer (Line debit credit)

private abbrev Site := Option Nat × Line

private def atNext (decl : Nat) (op : Impl) (args : List Nat) (next : Nat) (xs : List Nat) : Site :=
  (some decl, .invoke op args [(next,xs)])

private def align (next : Nat) : Site := atNext 2 (.branchAlign 0) [] next []
private def drop (x next : Nat) : Site := atNext 9 .drop [x] next []
private def store (x next out : Nat) : Site := atNext 7 .storeTemp [x] next [out]
private def jump (dest : Nat) : Site := atNext 10 .jump [] dest []

private def start : Policy → List Site
  | .split => [
    atNext 0 .dup [4] 1 [4,6],
    (some 1,.invoke (.sub (2^128)) [0,1,6] [(2,[7,8]),(41,[9,10])]),
    align 3, atNext 0 .dup [5] 4 [5,11],
    (some 1,.invoke (.sub (2^128)) [7,4,11] [(5,[12,13]),(33,[14,15])])]
  | .surcharge => [
    atNext 0 .dup [4] 1 [4,6], atNext 0 .dup [5] 2 [5,7],
    (some 1,.invoke .u128Add [0,6,7] [(3,[8,9]),(40,[10,11])]),
    align 4, (some 3,.invoke (.sub (2^128)) [8,1,9] [(5,[12,13]),(29,[14,15])])]

-- Statements 5–27. The last two credits use the same failure code.
private def credits (add payer net full : Nat) : List Site := [
  align 6, (some add,.invoke .u128Add [12,2,net] [(7,[16,17]),(22,[18,19])]),
  align 8, (some add,.invoke .u128Add [16,3,5] [(9,[20,21]),(16,[22,23])]),
  align 10, atNext 4 .structConstruct [payer,17,21] 11 [24],
  atNext 5 .structConstruct [24] 12 [25], atNext 6 (.enumInit 0 0) [25] 13 [26],
  store 20 14 20, atNext 8 .storeTemp [26] 15 [26], (none,.ret [20,26]),
  align 17, drop 23 18, drop payer 19, drop 17 20, store 22 21 27, jump full,
  align 23, drop 19 24, drop payer 25, drop 3 26, drop 5 27, store 18 28 27]

private def finish (decl entry out tag rc i : Nat) : List Site := [
  (some decl,.call entry [] [] [out]), atNext 12 (.enumInit 1 1) [out] (i+2) [tag],
  store rc (i+3) rc, atNext 8 .storeTemp [tag] (i+4) [tag], (none,.ret [rc,tag])]

-- Statements 28–52. The order of the shared panic helpers changes with the policy.
private def fail : Policy → List Site
  | .split => finish 11 53 28 29 27 28 ++ [
    align 34, drop 15 35, drop 8 36, drop 3 37, drop 5 38, drop 2 39, store 14 40 30, jump 48,
    align 42, drop 10 43, drop 4 44, drop 3 45, drop 5 46, drop 2 47, store 9 48 30] ++
    finish 13 57 31 32 30 48
  | .surcharge => [jump 48,
    align 30, drop 15 31, drop 2 32, drop 3 33, drop 5 34, drop 4 35] ++
    finish 11 53 28 29 14 35 ++ [
    align 41, drop 11 42, drop 2 43, drop 3 44, drop 5 45, drop 4 46, drop 1 47, store 10 48 27] ++
    finish 13 57 30 31 27 48

private def handlers (first second : Felt) : List Site := [
  atNext 14 (.const first.val) [] 54 [0], atNext 15 .storeTemp [0] 55 [0],
  (some 16,.call 61 [0] [0] [1]), (none,.ret [1]),
  atNext 17 (.const second.val) [] 58 [0], atNext 15 .storeTemp [0] 59 [0],
  (some 16,.call 61 [0] [0] [1]), (none,.ret [1]),
  atNext 18 .arrayNew [] 62 [1], atNext 19 .arrayAppend [1,0] 63 [2],
  atNext 20 .structConstruct [] 64 [3], atNext 21 .structConstruct [3,2] 65 [4],
  atNext 22 .storeTemp [4] 66 [4], (none,.ret [4])]

private def body (k : Policy) : List Site :=
  start k ++ (match k with
    | .split => credits 3 8 13 28 ++ fail k ++ handlers credit debit
    | .surcharge => credits 1 13 4 48 ++ fail k ++ handlers debit credit)

/-- Each typed operation's position, or no operation for a return. -/
def sites (k : Policy) : List (Option Nat) := (body k).map Prod.fst

/-- The checked statement sequence including branch targets and operands. -/
def recognizes (k : Policy) (p : V1.Sierra) : Bool := Transfer.matchesLines p {} ((body k).map Prod.snd)

/-- Use the explicit listing at covered statements, leaving any other address to the caller. -/
def code (k : Policy) (P : Nat → Option Refine.PStmt) (i : Nat) : Option Refine.PStmt :=
  match ((body k).map Prod.snd)[i]? with
  | some l => some l.meaning
  | none => P i

/-- The listing equals the original program on the nose, including every
branch of any returning run. -/
theorem code_eq {k : Policy} {p : V1.Sierra} (ok : recognizes k p = true) :
    code k (recorded True p {}) = recorded True p {} := by
  funext i
  unfold code
  split
  · next h => exact (Transfer.recorded_line ok h).symm
  · rfl

end HairyCairoChecker.V1.SourceSierra.Fees
