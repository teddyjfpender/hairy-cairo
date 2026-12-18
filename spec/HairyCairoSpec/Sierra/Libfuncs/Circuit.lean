import HairyCairoSpec.Sierra.CircuitLayout
import HairyCairoSpec.Sierra.Libfuncs.Limbs

/-! # Circuit inputs, descriptors and outputs

The values buffer and the serialized gate descriptor are separate objects.
All cell indices and widths are computed from the type graph. The heap is
the same write-once memory used by the VM run.
-/

namespace HairyCairoSpec.Sierra.Circuit

/-- A contiguous record addressed using a legal nonnegative offset.
Retaining the original base avoids assuming that pointer addition
in the field agrees with addition in natural address space. -/
def Region (H : Heap) (ptr : Felt) (xs : Value) : Prop :=
  ∃ (base : Felt) (k : Nat), k + xs.length ≤ 2^15 ∧ ptr = base + Felt.ofInt k ∧
    H.Cells (base.val + k) xs

/-- Moduli zero and one are refused. -/
def modulus : LibfuncSem where
  branches := 2
  pre vs := ∃ v : Value, vs = [v] ∧ v.length = 4
  rel b vs ws := ∃ v : Value, vs = [v] ∧ v.length = 4 ∧
    ((b = 0 ∧ 1 < word v ∧ ws = [v]) ∨ (b = 1 ∧ word v ≤ 1 ∧ ws = []))

/-- Reserve the buffer on the RangeCheck96 segment. The first four
cells represent one, before the raw inputs. -/
def init (l : Layout) : LibfuncSem where
  branches := 1
  pre vs := ∃ p, vs = [[p]]
  rel b vs ws := b = 0 ∧ ∃ p, vs = [[p]] ∧
    ws = [[p + Felt.ofNat' l.cells], [p + Felt.ofNat' 4, p + Felt.ofNat' l.inputEnd]]

/-- Add exactly four cells. The accumulator becomes data if and only
if the next address coincides with the declared end. -/
def input : HeapSem := fun H =>
  { branches := 2
    pre := fun vs => ∃ (p limit : Felt) (xs : Value), vs = [[p,limit],xs] ∧ xs.length = 4
    rel := fun b vs ws => ∃ (p limit : Felt) (xs : Value), vs = [[p,limit],xs] ∧
      xs.length = 4 ∧ Region H p xs ∧
      ((b = 0 ∧ p + Felt.ofNat' 4 = limit ∧ ws = [[limit]]) ∨
       (b = 1 ∧ p + Felt.ofNat' 4 ≠ limit ∧ ws = [[p + Felt.ofNat' 4,limit]])) }

/-- Derive both descriptor pointers and both counts from the start of
a sequence of three-word gate records. -/
def Layout.header (l : Layout) (p : Felt) : Value :=
  [p, Felt.ofNat' l.adds.length, p + Felt.ofNat' (3*l.adds.length), Felt.ofNat' l.muls.length]

/-- The descriptor has to point to these actual words in loaded memory. -/
def descriptor (l : Layout) : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => vs = []
    rel := fun b vs ws => b = 0 ∧ vs = [] ∧ ∃ p, ws = [l.header p] ∧
      H.Cells p.val (l.words.map Felt.ofInt) }

/-- Retrieve the four selected cells. The returned comparison token
uses those exact cells and the modulus from the circuit outputs. -/
def output (offset : Nat) : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ (p : Felt) (m : Value), vs = [p :: m] ∧ m.length = 4
    rel := fun b vs ws => b = 0 ∧ ∃ (p : Felt) (m xs : Value), vs = [p :: m] ∧
      m.length = 4 ∧ xs.length = 4 ∧ ws = [xs, xs ++ m] ∧
      H.Cells (p + Felt.ofNat' offset).val xs }

/-- A v2 comparison of the returned token establishes a canonical
residue, provided the values and modulus have well-formed limbs. -/
theorem output_strict {H : Heap} {offset : Nat} {p r : Felt} {m xs token : Value}
    (result : (output offset H).rel 0 [p :: m] [xs,token])
    (checked : Strict H r 4 token) (contract : Contract96 H r)
    (hx : Small xs) (hm : Small m) : word xs < word m := by
  obtain ⟨-, q, m', ys, eq, len, n, he, -⟩ := result
  simp only [List.cons.injEq, and_true] at eq he
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨rfl, rfl⟩ := he
  exact checked.lt contract n len hx hm

end HairyCairoSpec.Sierra.Circuit
