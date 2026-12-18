import HairyCairoSpec.Casm.Reciprocal
import HairyCairoSpec.Sierra.Libfunc

/-! # M31 and QM31 in Sierra

The same packed assertion handles a base-field or extension-field
operation. Only the input domain differs. A quotient has the direct
arithmetic meaning using the inverse of a nonzero denominator.
-/

namespace HairyCairoSpec.Sierra.Qm

open HairyCairoSpec.Casm.Packed

/-- The value of one coefficient in a Sierra cell. -/
def cell (a : M) := Felt.ofNat' a.val

/-- Ordered list of the four parts. -/
def parts (a : Q) : List Value :=
  [[cell a.x.a], [cell a.x.b], [cell a.y.a], [cell a.y.b]]

/-- The four-coefficient packing operation. -/
def pack : LibfuncSem where
  branches := 1
  pre ins := ∃ a, ins = parts a
  rel b ins outs := b = 0 ∧ ∃ a, ins = parts a ∧ outs = [[a.pack]]

/-- A successful unpacking returns the actual reduced coefficients. -/
def unpack : LibfuncSem where
  branches := 1
  pre ins := ∃ p, ∃ a : Q, ins = [[p], [a.pack]]
  rel b ins outs := b = 0 ∧ ∃ p, ∃ a : Q, ins = [[p], [a.pack]] ∧
    outs = [p + Felt.ofNat' 5] :: parts a

/-- Arithmetic operators available in both fields. -/
inductive Op where
  /-- Sum. -/
  | add
  /-- Difference. -/
  | sub
  /-- Product. -/
  | mul
  /-- Quotient by a nonzero element. -/
  | div
  deriving DecidableEq, Repr

/-- The unique value specified by an arithmetic invocation. -/
def Op.value (op : Op) (a b : Q) : Q :=
  match op with
  | .add => a.add b
  | .sub => a.sub b
  | .mul => a.mul b
  | .div => a.mul b.inv

/-- M31 consists of the elements with three zero upper coordinates. -/
def Domain (scalar : Bool) (x : Q) := scalar = true → ∃ a, x = base a

/-- Both fields share the opcode, with the tighter input type on M31. -/
def binary (scalar : Bool) (op : Op) : LibfuncSem where
  branches := 1
  pre ins := ∃ a b : Q, ins = [[a.pack], [b.pack]] ∧ Domain scalar a ∧ Domain scalar b ∧
    (op = .div → b ≠ base 0)
  rel br ins outs := br = 0 ∧ ∃ a b : Q, ins = [[a.pack], [b.pack]] ∧
    outs = [[(op.value a b).pack]] ∧ Domain scalar (op.value a b)

end HairyCairoSpec.Sierra.Qm
