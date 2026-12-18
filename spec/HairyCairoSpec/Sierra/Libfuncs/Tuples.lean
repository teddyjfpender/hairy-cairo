import HairyCairoSpec.Sierra.Libfunc

/-! # Tuple operations on boxed structures and array snapshots -/

namespace HairyCairoSpec.Sierra

/-- Offsets of the fields of a structure, allowing zero-sized fields. -/
def fieldPointers (p : Felt) : List Nat → List Value
  | [] => []
  | n :: ns => [p] :: fieldPointers (p + Felt.ofNat' n) ns

/-- A box of a structure yields the addresses of its fields. -/
def boxedStruct (sizes : List Nat) : LibfuncSem where
  branches := 1
  pre vs := ∃ p, vs = [[p]]
  rel br vs ws := br = 0 ∧ ∃ p, vs = [[p]] ∧ ws = fieldPointers p sizes

/-- A snapshot is a half-open interval of addresses. The tuple to pop
occupies n cells. The success branch shortens the snapshot by exactly n
and returns the address of the tuple. -/
def multiPop (back : Bool) (n : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ p a b, vs = [[p], [a, b]] ∧ a.val ≤ b.val ∧ b.val < 2 ^ 64
  rel br vs ws := ∃ p a b, vs = [[p], [a, b]] ∧
    ((br = 0 ∧ a.val + n ≤ b.val ∧
      ws = if back then [[p + 1], [a, b - Felt.ofInt n], [b - Felt.ofInt n]]
        else [[p + 1], [a + Felt.ofInt n, b], [a]]) ∨
     (br = 1 ∧ b.val < a.val + n ∧ ws = [[p + 1], [a, b]]))

theorem multiPop_det (back : Bool) (n : Nat) : (multiPop back n).Deterministic := by
  rintro vs i j ws ws' - ⟨p, x, y, rfl, h⟩ ⟨p', x', y', he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, ⟨rfl, rfl⟩⟩ := he
  rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases h' with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

end HairyCairoSpec.Sierra
