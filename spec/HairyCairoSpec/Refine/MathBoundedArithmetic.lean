import HairyCairoSpec.Math.BoundedArithmetic
import HairyCairoSpec.Refine.MathBounded

/-! # Bounded integer results and the corresponding deferred Sierra field operation

Field arithmetic alone would identify many different raw mathematical
values. Each argument is decoded using its own declared interval. The
output endpoint theorem ensures recovery of the original integer result.
-/

namespace HairyCairoSpec.Refine.MathBoundedArithmetic

open Math.BoundedArithmetic MathUnsigned Sierra

/-- Both operands and the complete output interval have legal representations. -/
abbrev Valid := Legal PRIME

-- The two unary operations partition all legal intervals and use the same
-- encoding. This choice merely reuses their proven interval decoder.
private def carrier (i : Interval) : Math.Bounded.Op :=
  if i.lo ≤ 0 ∧ 0 ≤ i.hi then .zero i.lo i.hi else .wrap i.lo i.hi

/-- Interval-specific representative of a felt. -/
def integer (i : Interval) (x : Felt) := MathBounded.integer (carrier i) x

variable {i : Interval} {k : Rule} {x y : Int}

theorem decode_encode (valid : i.valid PRIME) (inside : i.contains x) :
    integer i (Felt.ofInt x) = x := by
  apply MathBounded.decode_encode
  · unfold carrier
    split
    · exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2, by assumption⟩
    · exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2, by omega⟩
  · unfold carrier
    split <;> exact inside

theorem encode_decode (i : Interval) (v : Felt) : Felt.ofInt (integer i v) = v :=
  MathBounded.encode_decode _ _

/-- The argument order is fixed. -/
def inputs (x y : Int) : List Sierra.Value := [[Felt.ofInt x], [Felt.ofInt y]]

/-- Encode one independent result on the sole branch. -/
def answer (op : Op) (x y : Int) : Answer := ⟨0, [[Felt.ofInt (value op x y)]]⟩

theorem recovers (legal : Valid k) (inside : Admits k x y) :
    ∃ z, (answer k.op x y).outputs = [[z]] ∧ integer (output k) z = value k.op x y :=
  ⟨_, rfl, decode_encode legal.2.2 (enclosed inside)⟩

/-- Corresponding cell operation for the deferred expression. -/
def cell : Op → CellOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

private theorem mod_value (z : Int) :
    ((Felt.ofInt z).val : Int) = z % (PRIME : Int) := by
  rw [Felt.val_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (PRIME : Int) ≠ 0))]

theorem implements (op : Op) (x y : Int) :
    (cell op).fn (Felt.ofInt x) (Felt.ofInt y) = Felt.ofInt (value op x y) := by
  apply Fin.ext
  cases op with
  | add =>
    change (Felt.ofInt x + Felt.ofInt y).val = (Felt.ofInt (x + y)).val
    rw [← Int.ofNat_inj, mod_value, Int.add_emod, Felt.val_add, Int.natCast_emod,
      Int.natCast_add, mod_value, mod_value]
  | sub =>
    change (Felt.ofInt x - Felt.ofInt y).val = (Felt.ofInt (x - y)).val
    rw [asInt_sub, Felt.val_ofInt, Int.sub_emod, asInt_mod, asInt_mod, mod_value, mod_value,
      ← Int.sub_emod]
  | mul =>
    change (Felt.ofInt x * Felt.ofInt y).val = (Felt.ofInt (x * y)).val
    rw [← Int.ofNat_inj, mod_value, Int.mul_emod, Felt.val_mul, Int.natCast_emod,
      Int.natCast_mul, mod_value, mod_value]

/-- The Sierra implementation supplies its exact deterministic result. -/
theorem exact_result (op : Op) (x y : Int) :
    Exact (felt252BinOp (cell op).fn) (inputs x y) (answer op x y) := by
  refine ⟨⟨_, _, rfl⟩, Nat.zero_lt_one, ⟨rfl, _, _, rfl, ?_⟩, felt252BinOp_det _⟩
  exact congrArg (fun z => [[z]]) (implements op x y).symm

/-- Reject malformed and out-of-domain arguments before comparing the result. -/
def predict (k : Rule) : List Sierra.Value → Option Answer
  | [[u], [v]] =>
    let x := integer k.left u
    let y := integer k.right v
    if Valid k ∧ Admits k x y then some (answer k.op x y) else none
  | _ => none

theorem total (legal : Valid k) (inside : Admits k x y) :
    predict k (inputs x y) = some (answer k.op x y) := by
  simp [inputs, predict, decode_encode legal.1 inside.1, decode_encode legal.2.1 inside.2,
    legal, inside]

theorem predict_iff (k : Rule) (xs : List Sierra.Value) (a : Answer) :
    predict k xs = some a ↔ Valid k ∧ ∃ x y, Admits k x y ∧ xs = inputs x y ∧ a = answer k.op x y := by
  constructor
  · intro pred
    unfold predict at pred
    split at pred <;> try contradiction
    rename_i u v
    dsimp only at pred
    split at pred
    next valid =>
      exact ⟨valid.1, _, _, valid.2, by simp [inputs, encode_decode], (Option.some.inj pred).symm⟩
    next => contradiction
  · rintro ⟨legal, x, y, inside, rfl, rfl⟩
    exact total legal inside

/-- The field relation is exact at the mathematical domain, including
the branch, full argument shape, result count and concrete output. -/
theorem relation_iff (k : Rule) (xs : List Sierra.Value) (a : Answer) :
    predict k xs = some a ↔ Valid k ∧ (∃ x y, Admits k x y ∧ xs = inputs x y) ∧
      (felt252BinOp (cell k.op).fn).rel a.branch xs a.outputs := by
  rw [predict_iff]
  constructor
  · rintro ⟨legal, x, y, inside, rfl, rfl⟩
    exact ⟨legal, ⟨x, y, inside, rfl⟩, (exact_result k.op x y).valid⟩
  · rintro ⟨legal, ⟨x, y, inside, rfl⟩, rel⟩
    obtain ⟨b, ys⟩ := ((exact_result k.op x y).iff _ _).mp rel
    exact ⟨legal, x, y, inside, rfl, congr (congrArg Answer.mk b) ys⟩

end HairyCairoSpec.Refine.MathBoundedArithmetic
