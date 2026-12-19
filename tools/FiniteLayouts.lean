import FiniteTranslation
import Lean

/-! # Artifact expectations for boolean_ops and bounded_nonzero

Construct the VM images by following the machine arithmetic and copying
frame slots. No memory cell is filled from the expected source result.
-/

namespace FiniteTranslation

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1 ProgramProof

private def boolId := [813480306,3301943960,3129481326,2959812592,2420049613,1538456759,1268401617,52989273]

private def booleanAbi (p : V1.Sierra) (f g : SFunc) : Bool := Id.run do
  let [a, b] := f.params.map Prod.snd | return false
  let [triple] := f.rets | return false
  let [pair] := g.rets | return false
  let some [u, v] := fields p a "Enum" boolId | return false
  let some [x, y, z] := fields p triple "Struct" tupleId | return false
  return a == b && u == v && fields p u "Struct" tupleId == some [] && g.params.isEmpty &&
    x == y && y == z && V1.plainType p x "felt252" &&
    fields p pair "Struct" tupleId == some [triple, triple] &&
    [u, a, x, triple, pair].mapM p.typeSize == some [0, 1, 1, 3, 6]

private def boundedAbi (p : V1.Sierra) (f g : SFunc) : Bool := Id.run do
  let [a] := f.params.map Prod.snd | return false
  let [r] := f.rets | return false
  let some d := p.types.lookup a | return false
  return d.generic == "BoundedInt" && d.args.mapM V1.valueArg == some [1, 42] &&
    g.params.isEmpty && g.rets == [r] && V1.plainType p r "felt252" &&
    [a, r].mapM p.typeSize == some [1, 1]

private def ap (k : Int) : CellRef := ⟨.ap, k⟩
private def emit (v : ResOperand) : Instr := ⟨.assertEq (ap 0) v, true⟩
private def copyCell (n : Int) := emit (.deref (ap n))

private def booleanCode : List Instr :=
  let x : CellRef := ⟨.fp, -4⟩
  let y : CellRef := ⟨.fp, -3⟩
  [emit (.binOp .add x (.deref y)), emit (.binOp .mul x (.deref y)),
   ⟨.assertEq x (.binOp .add (ap 0) (.deref y)), true⟩, emit (.binOp .mul x (.deref y)),
   ⟨.assertEq (ap (-4)) (.binOp .add (ap 0) (.deref (ap (-3)))), true⟩,
   emit (.binOp .mul (ap (-3)) (.deref (ap (-3)))), retInstr,
   emit (.imm 0), emit (.imm 1), callInstr (-11), copyCell (-9), copyCell (-10), callInstr (-15)] ++
   List.replicate 3 (copyCell (-13)) ++ List.replicate 3 (copyCell (-6)) ++ [retInstr]

private def body (a b : Felt) : List Felt :=
  [a + b, a * b, a - b, a * b, (a + b) - a * b, (a - b) * (a - b)]

private def booleanFrame : Option (Bool × Bool) → List Felt
  | some (a, b) =>
    let x := Felt.ofNat' a.toNat
    let y := Felt.ofNat' b.toNat
    [x, y, 35, 35] ++ body x y
  | none =>
    let first := body 0 1
    let second := body 1 1
    [53, 53, 0, 1, 27, 14] ++ first ++ [1, 1, 27, 18] ++ second ++ first.drop 3 ++ second.drop 3

/-- Four distinct operand pairs and the nested caller with two internal returns. -/
def boolean : Template (Bool × Bool) where
  source _ := FiniteSource.boolean
  abi := booleanAbi
  callerStatement := 13
  callerPc := 7
  code := booleanCode
  steps i := if i.isSome then 6 else 26
  frame := booleanFrame

/-- Every positive bounded argument and the closed caller. The two profiles
differ only in the source attribute required for the external declaration. -/
def bounded : Template (Fin 42) where
  source v := FiniteSource.bounded (v == .cairo222)
  abi := boundedAbi
  callerStatement := 5
  callerPc := 2
  code := [emit (.deref ⟨.fp, -3⟩), retInstr, emit (.imm 17), callInstr (-4), retInstr]
  steps i := if i.isSome then 1 else 4
  frame
    | some i =>
      let x := Felt.ofNat' (i.val + 1)
      [x, 12, 12, x]
    | none => [14, 14, 17, 10, 7, 17]

-- Audit the actual instantiations, including their source and witness builders.
run_cmd do
  for decl in [``FiniteSource.table, ``FiniteSource.interval, ``FiniteSource.Spec.complete,
      ``boolean, ``bounded, ``Layout.entry, ``FiniteTranslation.bind, ``bindNative, ``Bound.distinct,
      ``Evidence.sierra, ``Evidence.lowered, ``Evidence.preserves, ``paired] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

end FiniteTranslation
