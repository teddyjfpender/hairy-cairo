import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Affine coordinates and the EC accumulator

A finite point satisfies the pinned curve equation. The accumulator
keeps its initial point in a two-cell box and carries that pointer through
each update. The VM uses the secant formula only for distinct abscissae.
-/

namespace HairyCairoSpec.Sierra.Curve

/-- EcPointType.BETA in cairo-lang-sierra 2.19.6. -/
def beta : Int :=
  3141592653589793238462643383279502884197169399375105820974944592307816406665

/-- The polynomial evaluated by all point constructors. -/
def rhs (x : Felt) : Felt := x*x*x + (x + Felt.ofInt beta)

/-- Finite affine point. The zero sentinel is excluded by the curve equation. -/
def On (x y : Felt) : Prop := y*y = rhs x

/-- The canonical ordinate is the smaller of the two field roots. -/
def Canonical (x y : Felt) : Prop := On x y ∧ y.val < (PRIME + 1) / 2

/-- A point constructor checks both coordinates and preserves their encoding. -/
def tryNew : LibfuncSem where
  branches := 2
  pre vs := ∃ x y, vs = [[x], [y]]
  rel br vs ws := ∃ x y, vs = [[x], [y]] ∧
    ((br = 0 ∧ ws = [[x, y]] ∧ On x y) ∨ (br = 1 ∧ ws = [] ∧ ¬On x y))

theorem tryNew_det : tryNew.Deterministic := by
  rintro vs b b' ws ws' - ⟨x, y, rfl, h⟩ ⟨x', y', he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases h with ⟨rfl, rfl, ok⟩ | ⟨rfl, rfl, fail⟩ <;>
    rcases h' with ⟨rfl, rfl, ok'⟩ | ⟨rfl, rfl, fail'⟩
  · exact ⟨rfl, rfl⟩
  · exact False.elim (fail' ok)
  · exact False.elim (fail ok')
  · exact ⟨rfl, rfl⟩

/-- Failure excludes every ordinate. Only success consumes the range-check cells. -/
def fromX : LibfuncSem where
  branches := 2
  pre vs := ∃ p x, vs = [[p], [x]]
  rel br vs ws := ∃ p x, vs = [[p], [x]] ∧
    ((br = 0 ∧ ∃ y, ws = [[p + Felt.ofNat' 3], [x, y]] ∧ Canonical x y) ∨
     (br = 1 ∧ ws = [[p]] ∧ ¬∃ y, On x y))

/-- The initialized state contains the actual point stored in the box.
Its distribution, allocation freshness and progress are external. -/
def init : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => vs = []
    rel := fun br vs ws => br = 0 ∧ vs = [] ∧
      ∃ x y p : Felt, ws = [[x, y, p]] ∧ On x y ∧ H.Cells p.val [x, y] }

/-- Intersection with a secant and reflection in the x-axis. Undefined
for a vertical line or doubling, as in the VM implementation. -/
def secant (x y u v : Felt) : Option (Felt × Felt) := do
  let m ← Felt.div? (y-v) (x-u)
  let a := m*m - (x+u)
  return (a, m*(x-a)-y)

/-- Add the supplied point to the accumulator, retaining its offset pointer. -/
def add : LibfuncSem where
  branches := 1
  pre vs := ∃ u v p x y, vs = [[u,v,p], [x,y]] ∧ On u v ∧ On x y
  rel br vs ws := br = 0 ∧ ∃ u v p x y a b, vs = [[u,v,p], [x,y]] ∧
    ws = [[a,b,p]] ∧ x ≠ u ∧ secant x y u v = some (a,b) ∧ On a b

/-- Recover the final point by subtracting the two coordinates in the
offset box. A successful execution at equal x requires both points equal. -/
def finalize : HeapSem := fun H =>
  { branches := 2
    pre := fun vs => ∃ x y p u v : Felt, vs = [[x,y,p]] ∧ On x y ∧
      H.Cells p.val [u,v] ∧ On u v
    rel := fun br vs ws => ∃ x y p u v : Felt, vs = [[x,y,p]] ∧ H.Cells p.val [u,v] ∧
      ((br = 0 ∧ ∃ a b, ws = [[a,b]] ∧ x ≠ u ∧ secant x y u (0-v) = some (a,b) ∧ On a b) ∨
       (br = 1 ∧ ws = [] ∧ x = u ∧ y = v)) }

/-- The builtin receives accumulator coordinates, point coordinates and
scalar in that order. Its two output lanes replace the accumulator. -/
def addMul : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ r u v p k x y, vs = [[r], [u,v,p], [k], [x,y]]
    rel := fun br vs ws => br = 0 ∧ ∃ r u v p k x y a b,
      vs = [[r], [u,v,p], [k], [x,y]] ∧ ws = [[r + Felt.ofNat' 7], [a,b,p]] ∧
      Builtin.ecOp.Record H r [u,v,x,y,k] [a,b] }

/-- The mathematical operation in the EC-op builtin is an explicit
external contract at this pointer, just like the hash builtins. -/
theorem addMul_result {H : Heap} {r u v p k x y : Felt} {f : Value → Value}
    {br : Nat} {ws : List Value} (contract : Builtin.ecOp.Contract H r f)
    (h : (addMul H).rel br [[r], [u,v,p], [k], [x,y]] ws) :
    br = 0 ∧ ws = [[r + Felt.ofNat' 7], f [u,v,x,y,k] ++ [p]] := by
  obtain ⟨rfl, _, _, _, _, _, _, _, a, b, he, rfl, record⟩ := h
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := he
  rw [← contract _ _ record]
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra.Curve
