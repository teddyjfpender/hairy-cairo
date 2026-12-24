import VMAgreement.RowCases

/-!
# The premises of `packed_committed` and `blake_committed` can hold

Tables of the committed shape: one component for addresses, and one for small and one for large values.
Their rows are listed cells. The examples are a packed multiplication and both Blake2s instructions.

Every multiplicity is 0 or 1. It says which rows are in use and does not balance the lookups of a trace.
-/

namespace VMAgreement.Rows.Cases

open HairyCairoSpec
open CairoVM.Refinement.Air
open CairoVM.Refinement.Air.ValueTable (Paired Entry bigBase)

private instance : Fact Stwo.P.Prime := ⟨m31_prime⟩

/-- Neighbouring nine-bit chunks are a row of the range table. -/
theorem paired (v n : Nat) : Paired (n := n) fun i => (chunk v i : K) := by
  intro j
  have lt (i : Nat) : chunk v i < 512 := Nat.and_lt_two_pow (n := 9) _ (by decide)
  have hi := lt (2 * j.val)
  have lo := lt (2 * j.val + 1)
  refine ⟨⟨512 * chunk v (2 * j.val) + chunk v (2 * j.val + 1), by omega⟩, ?_, ?_⟩ <;>
    refine congrArg (Nat.cast (R := K)) ?_ <;> simp only <;> omega

/-- The row for address `a` holds the listed value there, if `use` accepts that value. -/
def entry (cs : Cells) (use : Nat → Bool) (n a : Nat) : Entry n :=
  let v := (look cs a).filter use
  ⟨if v.isSome then 1 else 0, fun i => chunk (v.getD 0) i⟩

/-- A small value has eight chunks. -/
def fits (v : Nat) : Bool := decide (v < 2 ^ 72)

/-- Committed tables with the listed cells, for addresses from 1 to 511. The value of address `a` is in row
`a` of the component for its size. -/
def commit (cs : Cells) : ResolvedReads.Tables where
  addressShape := ⟨5, by decide, by decide⟩
  valueLayout := ⟨⟨9, by decide, by decide⟩, [⟨9, by decide, by decide⟩], by decide, by decide⟩
  addresses :=
    { id := fun c r =>
        let a := r.val + 1 + c.val * 32
        ((if (look cs a).all fits then a else bigBase + a : Nat) : K)
      multiplicity := fun c r => if (look cs (r.val + 1 + c.val * 32)).isSome then 1 else 0 }
  values := ⟨fun r => entry cs fits 8 r.val, fun s => entry cs (fun v => !fits v) 28 s.index⟩
  ranges := ⟨fun _ => paired _ 4, fun _ => paired _ 14⟩

/-- The registers of the examples are narrow. -/
theorem narrow_start : (lift Felt.toFelt252 ⟨1, 200, 20⟩).Narrow := by
  rw [lift_eq lifts_signed (by decide) (by decide) (by decide)]
  decide +kernel

/-! ## A packed multiplication

`[ap] = [fp + 106] * [pc + 1]`, with `ap++`. No coordinate is zero, and both reductions are needed: that of
the coordinates modulo `2^31 - 1`, and that of the product of the second halves. -/

/-- Four coordinates in one number. -/
def quad (a b c d : Nat) : Nat := a + b * 2^36 + c * 2^72 + d * 2^108

/-- The first factor. -/
def left : Nat := quad 2147483646 2 3 5
/-- The second factor, an immediate. -/
def right : Nat := quad 7 11 13 2147483646
/-- The product. -/
def prod : Nat := quad 2147483644 171 2147483602 95

/-- The instruction. -/
def mulWord : Nat := 32768 + 32874 * 2^16 + 32769 * 2^32 + 6 * 2^48 + 289 * 2^54 + 3 * 2^63

/-- The instruction, its immediate, the first factor and the claimed product. -/
def mulCells (z : Nat) : Cells := [(1, mulWord), (2, right), (126, left), (200, z)]

/-- The columns for one operand: its identifier, sixteen chunks, and the two inverses that show that no
coordinate is the modulus. -/
def packedRead (a v : Nat) (inverses : List Nat) : List Nat :=
  (bigBase + a) :: (List.range 16).map (chunk v) ++ inverses

/-- The raw columns, for a claimed product and its inverses. -/
def mulCols (z : Nat) (inverses : List Nat) : Array Nat :=
  ([1, 1, 200, 20, 32768, 32874, 32769, 0, 1, 1, 0, 0, 1, 200, 20, 1] ++ packedRead 200 z inverses ++
    packedRead 126 left [818155154, 145812170] ++ packedRead 2 right [960879833, 198659725]).toArray

/-- The decoding of the instruction. -/
def mulFind (pc : K) : Option VerifyInstruction.Row :=
  if pc = 1 then some ⟨1, ⟨32768, 32874, 32769, 48, 289, 3⟩, 0, 64, 2, 26, 16, 1, 0, 4, 1⟩ else none

set_option maxRecDepth 100000 in
open QM31OpcodeExecution in
theorem mul_row : check (mulCols prod [1379671169, 349358164]) (commit (mulCells prod)).opcode mulFind
    ⟨1, 200, 20⟩ ⟨3, 201, 20⟩ = true := by
  decide +kernel

/-- **The premise of `packed_committed` can hold**, for a multiplication with narrow registers. So
`Step.wide` does not apply. -/
theorem mul_step : Air.Step (commit (mulCells prod)).memory (lift Felt.toFelt252 ⟨1, 200, 20⟩)
      (lift Felt.toFelt252 ⟨3, 201, 20⟩) ∧ (lift Felt.toFelt252 ⟨1, 200, 20⟩).Narrow :=
  ⟨packed_committed _ mul_row, narrow_start⟩

/-- 172 instead of 171 in one coordinate of the product. -/
def wrong : Nat := prod + 2^36
/-- Its columns. -/
def wrongCols : Array Nat := mulCols wrong [383404905, 349358164]

set_option maxRecDepth 100000 in
open QM31OpcodeExecution in
/-- The equation of the product is checked. The wrong product, in the columns and in memory, is refused, and
the same columns pass every other constraint and every lookup. -/
theorem wrong_product : check wrongCols (commit (mulCells wrong)).opcode mulFind
      ⟨1, 200, 20⟩ ⟨3, 201, 20⟩ = false ∧
    ((opcode (ActiveOpcode.columns wrongCols)).constraints.filter (· != 0)).length = 1 ∧
    (opcode (ActiveOpcode.columns wrongCols)).lookups.all
      (lookup (commit (mulCells wrong)).opcode mulFind) = true := by
  decide +kernel

/-! ## Blake2s -/

open CairoVM.Refinement.Air.BlakeOpcodeExecution

set_option maxRecDepth 100000 in
/-- **The premises of `blake_committed` can hold together**, for an ordinary block. -/
theorem block_committed : Air.Step (commit blockCells).memory (lift Felt.toFelt252 ⟨1, 200, 20⟩)
      (lift Felt.toFelt252 ⟨2, 201, 20⟩) ∧ (lift Felt.toFelt252 ⟨1, 200, 20⟩).Narrow :=
  ⟨blake_committed (commit blockCells) (cols := blockCols) (seq := 7) (w := wit false) (by decide +kernel)
    (rounds_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), narrow_start⟩

set_option maxRecDepth 100000 in
/-- The same for the final block. -/
theorem final_committed : Air.Step (commit finalCells).memory (lift Felt.toFelt252 ⟨1, 200, 20⟩)
      (lift Felt.toFelt252 ⟨2, 201, 20⟩) ∧ (lift Felt.toFelt252 ⟨1, 200, 20⟩).Narrow :=
  ⟨blake_committed (commit finalCells) (cols := finalCols) (seq := 7) (w := wit true) (by decide +kernel)
    (rounds_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), narrow_start⟩

end VMAgreement.Rows.Cases
