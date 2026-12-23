import HairyCairoChecker.Math.HeapRelation

/-! # Withdrawal at prices read from memory

`withdraw_gas_all` charges a constant and the token counts of the metadata at
the prices in the table operand. The first branch is taken exactly when the
counter covers that price. The constant and the counts come from the declared
metadata, which the checker reports as `gas_metadata` at the same statement.
Counter and price below `2^128` are domain conditions.
-/

namespace HairyCairoChecker.Math.PricedGas

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/priced-withdraw/v1"

/-- The constant charge and the seven token counts. -/
structure Shape where
  /-- Constant part from the metadata. -/
  constant : Nat
  /-- Uses of each priced token. -/
  counts : List Nat
  deriving DecidableEq, Repr

/-- Price of one withdrawal in a memory. -/
def price (l : Shape) (H : Heap) (table : Felt) : Nat :=
  Price.total H table l.constant (Price.terms l.counts)

private def withdraw (l : Shape) (H : Heap) (rc g table : Felt) :
    Option (Executable.Witness (withdrawGasAll l.constant l.counts H) [[rc], [g], [table]]) :=
  if ok : g.val < 2 ^ 128 ∧ price l H table < 2 ^ 128 then
    if enough : price l H table ≤ g.val then
      have fits : g.val - price l H table < PRIME := Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt
      some ⟨0, [[rc + 1], [⟨_, fits⟩]], ⟨rc, g, table, rfl, ok⟩,
        ⟨rc, g, table, rfl, rc, g, ⟨_, fits⟩, rfl, rfl, .inl ⟨rfl, enough, rfl⟩⟩⟩
    else some ⟨1, [[rc + 1], [g]], ⟨rc, g, table, rfl, ok⟩,
      ⟨rc, g, table, rfl, rc, g, g, rfl, rfl, .inr ⟨rfl, Nat.lt_of_not_le enough, rfl⟩⟩⟩
  else none

/-- Charge the price read from the table. -/
def answer (l : Shape) (H : Heap) (_ : Felt) :
    (xs : List Value) → Option (Executable.Witness (withdrawGasAll l.constant l.counts H) xs)
  | [[rc], [g], [table]] => withdraw l H rc g table
  | _ => none

private theorem total (l : Shape) (H : Heap) (vs : List Value)
    (pre : (withdrawGasAll l.constant l.counts H).pre vs) : (answer l H 0 vs).isSome := by
  obtain ⟨rc, g, table, rfl, ok⟩ := pre
  change (withdraw l H rc g table).isSome
  unfold withdraw
  have ok' : g.val < 2 ^ 128 ∧ price l H table < 2 ^ 128 := ok
  rw [dite_eq_left_of_eq_true (eq_true ok')]
  split <;> rfl

private theorem free (k : Nat) : ∀ terms : List (Nat × Nat), Price.total (fun _ => some 0) 0 k terms = k
  | [] => rfl
  | t :: ts => by
    have step : k + (Price.read (fun _ => some 0) 0 t.1).val * t.2 = k := Nat.zero_mul t.2 ▸ rfl
    unfold Price.total
    rw [List.foldl_cons, step]
    exact free k ts

/-- The family record. -/
def relation : HeapRelation where
  key := "pricedGas"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["withdraw_gas_all"]
  names := fun _ => ["withdraw_gas_all"]
  arity := fun _ => 0
  select := fun _ i => match i with | .withdrawGasAll k counts => some ⟨k, counts⟩ | _ => none
  Legal := fun l => l.constant < 2 ^ 128
  legal := fun _ => inferInstance
  impl := fun l => .withdrawGasAll l.constant l.counts
  sem := fun l => withdrawGasAll l.constant l.counts
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun l legal => by
    have pre : (withdrawGasAll l.constant l.counts (fun _ => some 0)).pre [[0], [0], [0]] :=
      ⟨0, 0, 0, rfl, by decide, by rw [free]; exact legal⟩
    obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp (total l _ _ pre)
    exact ⟨_, _, _, _, pre, w.valid⟩
  answer := answer
  total := fun l _ H xs _ _ pre _ => ⟨0, total l H xs pre⟩
  Law := fun l H xs b ys => ∃ rc g table, xs = [[rc], [g], [table]] ∧ ∃ r : Felt, ys = [[rc + 1], [r]] ∧
    ((b = 0 ∧ price l H table ≤ g.val ∧ r.val = g.val - price l H table) ∨
      (b = 1 ∧ g.val < price l H table ∧ r = g))
  law := fun l H xs b ys _ rel => by
    obtain ⟨rc, g, table, rfl, rc', g', r, e, rfl, cases⟩ := rel
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rc, g, table, rfl, r, rfl, cases⟩

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- 100 steps of constant charge and three uses of a token priced at 7. -/
theorem witness : HeapRelation.Realized relation ⟨100, [3, 0, 0, 0, 0, 0, 0]⟩ [[200], [1000], [300]] := by
  derive_heap_frame (.withdrawGasAll 100 [3, 0, 0, 0, 0, 0, 0]) on
    [Direct.slot 0, Direct.slot 1, Direct.slot 2]
    cells [(50, 200), (51, 1000), (52, 300), (300, 7), (63, 1), (60, 7), (61, 21), (62, 121), (64, 879),
      (200, 879)]
    to ⟨16, 65, 50⟩ steps 6 typed ⟨200, 1000, 300, rfl,
      show (1000 : Felt).val < 2 ^ 128 ∧ Price.total _ _ _ _ < 2 ^ 128 by decide +kernel⟩

end HairyCairoChecker.Math.PricedGas
