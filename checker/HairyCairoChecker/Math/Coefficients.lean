import HairyCairoChecker.Math.HeapRelation

/-! # Packing and unpacking a QM31 element

`qm31_pack` maps four reduced M31 coefficients to one cell with radix `2^36`
and `qm31_unpack` returns the coefficients of a packed cell after five range
checks. `digits_pack` proves that the digits invert packing, so the outcome of
unpacking is unique (`unpack_unique`). Reduced operands are domain conditions.
-/

namespace HairyCairoChecker.Math.Coefficients

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

open HairyCairoSpec.Casm.Packed

/-- Rules version. -/
def version := "hc-math/qm31-coefficients/v1"

/-- The two representation changes. -/
inductive Shape where
  /-- Four reduced coefficients to one cell. -/
  | pack
  /-- One cell to its four reduced coefficients. -/
  | unpack
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .pack => ["qm31_pack"]
  | .unpack => ["qm31_unpack"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .pack => .qmPack
  | .unpack => .qmUnpack

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .pack => Qm.pack
  | .unpack => Qm.unpack

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .qmPack => some .pack
  | .qmUnpack => some .unpack
  | _ => none

/-- The four base-`2^36` digits of a packed cell, when they are reduced. -/
def digits (n : Nat) : Option Q :=
  if h : n % 2 ^ 36 < modulus ∧ n / 2 ^ 36 % 2 ^ 36 < modulus ∧ n / 2 ^ 72 % 2 ^ 36 < modulus ∧
      n / 2 ^ 108 < modulus then
    some ⟨⟨⟨_, h.1⟩, ⟨_, h.2.1⟩⟩, ⟨⟨_, h.2.2.1⟩, ⟨_, h.2.2.2⟩⟩⟩
  else none

theorem pack_val (a : Q) : a.pack.val =
    a.x.a.val + a.x.b.val * 2 ^ 36 + a.y.a.val * 2 ^ 72 + a.y.b.val * 2 ^ 108 := by
  have h₁ := a.x.a.isLt; have h₂ := a.x.b.isLt; have h₃ := a.y.a.isLt; have h₄ := a.y.b.isLt
  unfold modulus at h₁ h₂ h₃ h₄
  unfold Q.pack
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]

/-- Unpacking inverts packing. -/
theorem digits_pack (a : Q) : digits a.pack.val = some a := by
  rw [pack_val]
  obtain ⟨⟨⟨a, h₁⟩, ⟨b, h₂⟩⟩, ⟨⟨c, h₃⟩, ⟨d, h₄⟩⟩⟩ := a
  have m : modulus = 2147483647 := rfl
  dsimp only
  have e₁ : (a + b * 2 ^ 36 + c * 2 ^ 72 + d * 2 ^ 108) % 2 ^ 36 = a := by omega
  have e₂ : (a + b * 2 ^ 36 + c * 2 ^ 72 + d * 2 ^ 108) / 2 ^ 36 % 2 ^ 36 = b := by omega
  have e₃ : (a + b * 2 ^ 36 + c * 2 ^ 72 + d * 2 ^ 108) / 2 ^ 72 % 2 ^ 36 = c := by omega
  have e₄ : (a + b * 2 ^ 36 + c * 2 ^ 72 + d * 2 ^ 108) / 2 ^ 108 = d := by omega
  unfold digits
  simp only [e₁, e₂, e₃, e₄]
  exact dite_eq_left_of_eq_true (eq_true ⟨h₁, h₂, h₃, h₄⟩)

private def join (a b c d : Felt) : Option (Executable.Witness Qm.pack [[a], [b], [c], [d]]) :=
  if h : a.val < modulus ∧ b.val < modulus ∧ c.val < modulus ∧ d.val < modulus then
    have same (x : Felt) (lt : x.val < modulus) : x = Qm.cell ⟨x.val, lt⟩ :=
      Fin.ext (by unfold Qm.cell; rw [Felt.val_ofNat', Nat.mod_eq_of_lt x.isLt])
    have shape : [[a], [b], [c], [d]] =
        Qm.parts ⟨⟨⟨_, h.1⟩, ⟨_, h.2.1⟩⟩, ⟨⟨_, h.2.2.1⟩, ⟨_, h.2.2.2⟩⟩⟩ := by
      unfold Qm.parts
      dsimp only
      rw [← same a, ← same b, ← same c, ← same d]
    some ⟨0, _, ⟨_, shape⟩, ⟨rfl, _, shape, rfl⟩⟩
  else none

private def separate (p x : Felt) : Option (Executable.Witness Qm.unpack [[p], [x]]) :=
  (digits x.val).bind fun a =>
    if h : x = a.pack then
      some ⟨0, [p + Felt.ofNat' 5] :: Qm.parts a, ⟨p, a, by rw [h]⟩, ⟨rfl, p, a, by rw [h], rfl⟩⟩
    else none

/-- Convert between the two representations. -/
def answer : (l : Shape) → (H : Heap) → Felt → (xs : List Value) →
    Option (Executable.Witness (sem l) xs)
  | .pack, _, _, [[a], [b], [c], [d]] => join a b c d
  | .unpack, _, _, [[p], [x]] => separate p x
  | _, _, _, _ => none

private theorem total (l : Shape) (H : Heap) (vs : List Value) (b : Nat) (ws : List Value)
    (rel : (sem l).rel b vs ws) : (answer l H 0 vs).isSome := by
  cases l with
  | pack =>
    obtain ⟨_, a, rfl, _⟩ := rel
    have low (x : M) : (Qm.cell x).val < modulus := by
      have lt := x.isLt
      have m : modulus = 2147483647 := rfl
      unfold Qm.cell
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]
      exact lt
    change (join _ _ _ _).isSome
    unfold join
    rw [dite_eq_left_of_eq_true (eq_true ⟨low _, low _, low _, low _⟩)]
    rfl
  | unpack =>
    obtain ⟨_, p, a, rfl, _⟩ := rel
    change (separate p a.pack).isSome
    unfold separate
    rw [digits_pack, Option.bind_some, dite_eq_left_of_eq_true (eq_true rfl)]
    rfl

/-- The family record. -/
def relation : HeapRelation where
  key := "coefficients"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["qm31_pack", "qm31_unpack"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := fun l _ => sem l
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  sample := fun l _ => by
    cases l with
    | pack => exact ⟨fun _ => none, _, 0, _, ⟨base 0, rfl⟩, rfl, base 0, rfl, rfl⟩
    | unpack => exact ⟨fun _ => none, _, 0, _, ⟨0, base 0, rfl⟩, rfl, 0, base 0, rfl, rfl⟩
  answer := answer
  total := fun l _ H xs b ys _ rel => ⟨0, total l H xs b ys rel⟩
  Law := fun l _ xs b ys => (sem l).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- Unpacking has one outcome: the coefficients are determined by the cell. -/
theorem unpack_unique {H : Heap} {p : Felt} {a : Q} {b : Nat} {ws : List Value}
    (law : relation.Law Shape.unpack H [[p], [a.pack]] b ws) :
    b = 0 ∧ ws = [p + Felt.ofNat' 5] :: Qm.parts a := by
  obtain ⟨rfl, q, c, e, rfl⟩ := law
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, same⟩ := e
  have eq := digits_pack a
  rw [same, digits_pack] at eq
  cases eq
  exact ⟨rfl, rfl⟩

open Direct (slot)

/-- The element 1 + 2i + (3 + 4i)u, packed. -/
theorem witness_pack : HeapRelation.Realized relation Shape.pack [[1], [2], [3], [4]] := by
  derive_heap_frame .qmPack on [slot 0, slot 1, slot 2, slot 3]
    cells [(50, 1), (51, 2), (52, 3), (53, 4), (60, 274877906944), (61, 274877906947),
      (62, 18889465931684739284992), (63, 18889465931684739284994),
      (64, 1298074214647874006581370456899584), (65, 1298074214647874006581370456899585)]
    to ⟨10, 66, 50⟩ steps 6 typed ⟨⟨⟨1, 2⟩, ⟨3, 4⟩⟩, rfl⟩

/-- The same element unpacked with five range checks. -/
theorem witness_unpack :
    HeapRelation.Realized relation Shape.unpack [[200], [1298074214647874006581370456899585]] := by
  derive_heap_frame .qmUnpack on [slot 0, slot 1]
    cells [(50, 200), (51, 1298074214647874006581370456899585), (60, 1), (62, 2), (64, 3), (65, 4),
      (66, 274877906944), (63, 274877906947), (67, 18889465931684739284992),
      (61, 18889465931684739284994), (68, 1298074214647874006581370456899584), (200, 1), (201, 2),
      (202, 3), (203, 4), (69, 3), (70, 7), (71, 10),
      (72, 340282366920938463463374607363048734730), (204, 340282366920938463463374607363048734730)]
    to ⟨20, 73, 50⟩ steps 15 typed ⟨200, ⟨⟨1, 2⟩, ⟨3, 4⟩⟩, rfl⟩

end HairyCairoChecker.Math.Coefficients
