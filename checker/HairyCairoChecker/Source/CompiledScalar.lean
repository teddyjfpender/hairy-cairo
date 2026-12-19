import HairyCairoChecker.Source.Leaf
import HairyCairoSpec.Source.PlainField
import HairyCairoSpec.Refine.MathField

/-! # Open symbolic traces for field preservation and integer constants

The independent source evaluator uses natural representatives. A single
symbolic trace covers the full input space of each open entry. Each closed
entry will use the same checked machine with a concrete frame.
-/

namespace HairyCairoChecker.Source.CompiledScalar

set_option maxRecDepth 1536

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Source Math.Field PlainField

/-- Residue target for the source entry whose AP tracking is explicitly revoked. -/
def retained (x y : Felt) := x * y + x

theorem preserve_eq (x y : Felt) : preserve x.val y.val = some (retained x y).val := by
  have legal : x.val < modulus ∧ y.val < modulus := ⟨x.isLt,y.isLt⟩
  rw [preserve, ite_eq_left legal]
  rfl

private def fifth := Felt.ofNat' ((4 * PRIME + 1) / 5)

private theorem times_five (x : Felt) : (x * fifth) * 5 = x := by
  rw [Fin.mul_assoc, show fifth * 5 = 1 by decide, Fin.mul_one]

/-- All additions, including the last addition of zero, in declaration order. -/
def values (x : Felt) : List Felt :=
  let a := x + 7
  let b := a - Felt.ofInt (-3)
  let c := b * 1000003
  let q := c * fifth
  let e := q - 0
  let z := e * Felt.ofInt (-1)
  [a,b,c,q,e,z,z + 0]

/-- A single field element, the seventh emitted temporary. -/
def expression (x : Felt) := (values x)[6]'(show 6 < 7 by decide)

private theorem minus (x y : Felt) : residue .sub x.val y.val = (x-y).val := by
  change (x.val + PRIME - y.val) % PRIME = _
  rw [Felt.val_sub, Nat.add_sub_assoc (Nat.le_of_lt y.isLt), Nat.add_comm]

theorem numerator_eq (x : Felt) :
    numerator x.val = ((x+7-Felt.ofInt (-3))*1000003).val := by
  let a := x + 7
  let b := a - Felt.ofInt (-3)
  let c := b * 1000003
  have a' : residue .add x.val (literal 7) = a.val := rfl
  have b' : residue .sub a.val (literal (-3)) = b.val := by
    rw [show literal (-3) = (Felt.ofInt (-3)).val from (Felt.val_ofInt _).symm]
    exact minus a _
  have c' : residue .mul b.val (literal 1000003) = c.val := rfl
  dsimp only [numerator]
  rw [a',b',c']

theorem expression_eq (x : Felt) : withConstants x.val = some (expression x).val := by
  let a := x + 7
  let b := a - Felt.ofInt (-3)
  let c := b * 1000003
  let q := c * fifth
  have unique : divide c.val 5 = some q.val :=
    (MathField.divide_iff _ _ _).mpr ⟨⟨c.isLt,by decide,by decide⟩,q.isLt,
      congrArg Fin.val (times_five c)⟩
  have h : x.val < modulus := x.isLt
  have e' : residue .sub q.val (literal 0) = (q - 0).val := by
    rw [show literal 0 = (0 : Felt).val by decide]
    exact minus q 0
  rw [withConstants, ite_eq_left h]
  have source : numerator x.val = c.val := numerator_eq x
  simp only [source, show literal 5 = 5 by decide, unique, Option.map_some, e']
  rw [show literal (-1) = (Felt.ofInt (-1)).val from (Felt.val_ofInt _).symm, show literal 0 = 0 by decide]
  rfl

/-- Partial sums as signed arithmetic, in the order of the two source functions. -/
def partials (xs : List Int) : List Felt :=
  (xs.scanl (·+·) 0).tail.map Felt.ofInt

/-- Immediate operands of the first machine function. They are checked
independently of the interpreter's width-indexed literals. -/
def posWords : List Int :=
  [255,65535,4000000000,18000000000000000000,340282366920938463463374607431768211455]
/-- Signed operands of the second machine function, before felt conversion. -/
def negWords : List Int :=
  [-128,32767,-2147483648,-5,-170141183460469231731687303715884105728]

/-- Match every width and operand in order, even when sums would coincide. -/
theorem literal_order :
    unsigned = [8,16,32,64,128].zip posWords ∧ signed = [8,16,32,64,128].zip negWords := by
  decide +kernel

/-- Complete field sums with a checked literal for each declared width. -/
def unsignedSum : Felt := (partials posWords)[4]'(by decide)
/-- Sum of the five signed source values. -/
def signedSum : Felt := (partials negWords)[4]'(by decide)

theorem unsigned_eq : total false unsigned = some unsignedSum.val := by decide +kernel
theorem signed_eq : total true signed = some signedSum.val := by decide +kernel

theorem preserve_main : preserveMain = some (retained 14 6).val := by decide +kernel

theorem constants_main :
    constantsMain = some [unsignedSum.val,signedSum.val,(expression 12345).val] := by
  rw [constantsMain, unsigned_eq, signed_eq, show argument = (12345 : Felt).val by decide, expression_eq]
  rfl

private def dst : CellRef := ⟨.ap,0⟩
private def prior : CellRef := ⟨.ap,-1⟩
private def push (v : Int) : Instr := ⟨.assertEq dst (.imm v),true⟩
private def add (v : Int) : Instr := ⟨.assertEq dst (.binOp .add prior (.imm v)),true⟩
private def mul (v : Int) : Instr := ⟨.assertEq dst (.binOp .mul prior (.imm v)),true⟩
private def sub (v : Int) : Instr := ⟨.assertEq prior (.binOp .add dst (.imm v)),true⟩
private def copyCell (i : Int) : Instr := ⟨.assertEq dst (.deref ⟨.ap,i⟩),true⟩

private def keepCode : List Instr :=
  [⟨.assertEq dst (.binOp .mul ⟨.fp,-4⟩ (.deref ⟨.fp,-3⟩)),true⟩,
   ⟨.assertEq dst (.binOp .add prior (.deref ⟨.fp,-4⟩)),true⟩,
   retInstr, push 14, push 6, callInstr (-7), retInstr]

private def sumCode : List Int → List Instr
  | [] => []
  | n :: ns => push n :: ns.map add ++ [retInstr]

private def constCode : List Instr :=
  sumCode posWords ++ sumCode negWords ++
  [⟨.assertEq dst (.binOp .add ⟨.fp,-3⟩ (.imm 7)),true⟩,sub (-3),mul 1000003,
   ⟨.assertEq prior (.binOp .mul dst (.imm 5)),true⟩,sub 0,mul (-1),add 0,retInstr,
   callInstr (-37), callInstr (-28), push 12345, callInstr (-21),
   copyCell (-18),copyCell (-12),copyCell (-3),retInstr]

/-- The complete layouts include the closed callers. -/
def keep : Leaf.Body := ⟨wordsOf keepCode,0,3⟩
/-- The open one-argument entry follows the two constant sums. -/
def constants : Leaf.Body := ⟨wordsOf constCode,22,37⟩

/-- The two images have no hints and no range pointers. -/
def preserveStack (x y : Felt) : List Felt := [x,y,17,17,x*y,retained x y]
/-- Parameter, saved links and the seven expression temporaries. -/
def constStack (x : Felt) : List Felt := [x,60,60] ++ values x

private def k (i : Fin 7) := keepCode[i.val]'i.isLt
private def c (i : Fin 28) := constCode[i.val]'i.isLt

local macro "scalarStep " ins:term " at " dst:term ", " op0:term ", " op1:term
    " with " values:term " proving " assertion:term : term =>
  `(Step.mk (w := Felt.ofInt (encode (Instr.repr $ins).1)) (i := (Instr.repr $ins).1)
      (o := $values) (dstA := $dst) (op0A := $op0) (op1A := $op1)
      rfl rfl trivial (by rfl) (by rfl) rfl rfl (by rfl) rfl rfl $assertion (by first | rfl | decide) rfl rfl)

private theorem one {m : Memory} {pc : Nat} (ok : m pc = some (Felt.ofInt 2345108766317314046)) :
    Loaded m pc retInstr.words := by
  intro i hi
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  exact ok

/-- The retained product remains intact across the revocation. -/
theorem preserve_trace (x y : Felt) :
    Leaf.Trace keep [[x],[y]] [[retained x y]] (preserveStack x y) 2 ⟨3,17,15⟩ := by
  refine ⟨?_,⟨rfl,rfl,by decide⟩,rfl,rfl,one rfl,rfl,rfl,?_⟩
  · refine .step (t := ⟨2,16,15⟩) (by change 1 ≤ 1 ∧ 1 < 3 ∧ 15 ≤ 17; decide) ?_ ?_
    · exact scalarStep k 0 at 15,11,12 with ⟨x*y,x,y,some (x*y)⟩ proving rfl
    refine .step (by unfold Leaf.Body.live; decide) ?_ (.done _)
    exact scalarStep k 1 at 16,15,11 with ⟨retained x y,x*y,x,some (x*y+x)⟩ proving rfl
  · exact scalarStep k 2 at 13,14,14 with ⟨17,17,17,some 17⟩ proving trivial

/-- The reverse addition and multiplication constraints are satisfied
for every input, including the input whose numerator is zero. -/
theorem constants_trace (x : Felt) :
    Leaf.Trace constants [[x]] [[expression x]] (constStack x) 7 ⟨37,60,53⟩ := by
  let a := x + 7
  let b := a - Felt.ofInt (-3)
  let z := b * 1000003
  let q := z * fifth
  let e := q - 0
  let u := e * Felt.ofInt (-1)
  refine ⟨?_,⟨rfl,rfl,by decide⟩,rfl,rfl,one rfl,rfl,rfl,?_⟩
  · refine .step (t := ⟨25,54,53⟩) (by change 23 ≤ 23 ∧ 23 < 37 ∧ 53 ≤ 60; decide) ?_ ?_
    · exact scalarStep c 12 at 53,50,24 with ⟨a,x,7,some a⟩ proving rfl
    refine .step (t := ⟨27,55,53⟩) (by unfold Leaf.Body.live; decide) ?_ ?_
    · exact scalarStep c 13 at 53,54,26 with ⟨a,b,Felt.ofInt (-3),some (b+Felt.ofInt (-3))⟩
        proving (congrArg some (CairoPrime.sub_add a (Felt.ofInt (-3))))
    refine .step (t := ⟨29,56,53⟩) (by unfold Leaf.Body.live; decide) ?_ ?_
    · exact scalarStep c 14 at 55,54,28 with ⟨z,b,1000003,some z⟩ proving rfl
    refine .step (t := ⟨31,57,53⟩) (by unfold Leaf.Body.live; decide) ?_ ?_
    · exact scalarStep c 15 at 55,56,30 with ⟨z,q,5,some (q*5)⟩
        proving (congrArg some (times_five z))
    refine .step (t := ⟨33,58,53⟩) (by unfold Leaf.Body.live; decide) ?_ ?_
    · exact scalarStep c 16 at 56,57,32 with ⟨q,e,0,some (e+0)⟩
        proving (congrArg some (CairoPrime.sub_add q 0))
    refine .step (t := ⟨35,59,53⟩) (by unfold Leaf.Body.live; decide) ?_ ?_
    · exact scalarStep c 17 at 58,57,34 with ⟨u,e,Felt.ofInt (-1),some u⟩ proving rfl
    refine .step (by unfold Leaf.Body.live; decide) ?_ (.done _)
    exact scalarStep c 18 at 59,58,36 with ⟨u+0,u,0,some (u+0)⟩ proving rfl
  · exact scalarStep c 19 at 51,52,52 with ⟨60,60,60,some 60⟩ proving trivial

end HairyCairoChecker.Source.CompiledScalar
