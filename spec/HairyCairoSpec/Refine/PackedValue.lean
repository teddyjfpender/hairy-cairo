import HairyCairoSpec.Refine.Tower
import HairyCairoSpec.Sierra.Libfuncs.Packed

/-! # Canonical QM31 encodings

Uniqueness of the radix-2^36 digits excludes malleable decompositions.
Only the sum of four range-checked candidates needs the final tighter
bound. The original packed cell has a reduced encoding by Sierra typing.
-/

namespace HairyCairoSpec.Casm.Packed

open HairyCairoSpec.Sierra.Qm

private theorem lt (a : M) : a.val < 2 ^ 36 :=
  Nat.lt_trans a.isLt (by decide : modulus < 2 ^ 36)

theorem cell_val (a : M) : (cell a).val = a.val := by
  rw [cell, Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (lt _) (by decide))]

theorem pack_val (q : Q) : q.pack.val =
    q.x.a.val + q.x.b.val * 2 ^ 36 + q.y.a.val * 2 ^ 72 + q.y.b.val * 2 ^ 108 := by
  have a := lt q.x.a
  have b := lt q.x.b
  have c := lt q.y.a
  have d := lt q.y.b
  have := two_pow_251_lt_PRIME
  rw [Q.pack, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem pack_inj {x y : Q} (eq : x.pack = y.pack) : x = y := by
  have h := congrArg Fin.val eq
  rw [pack_val, pack_val] at h
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨e,f⟩,⟨g,i⟩⟩
  simp only [Q.mk.injEq, C.mk.injEq, Fin.ext_iff]
  simp only at h
  have := lt a
  have := lt b
  have := lt c
  have := lt d
  have := lt e
  have := lt f
  have := lt g
  have := lt i
  omega

/-- The Horner expression used by both the packer and the unpacker. -/
def assemble (a b c d : Felt) :=
  let r := Felt.ofInt (2 ^ 36)
  ((d * r + c) * r + b) * r + a

theorem assemble_val {a b c d : Felt} (ha : a.val < 2 ^ 36) (hb : b.val < 2 ^ 36)
    (hc : c.val < 2 ^ 36) (hd : d.val < 2 ^ 36) :
    (assemble a b c d).val = a.val + b.val * 2 ^ 36 + c.val * 2 ^ 72 + d.val * 2 ^ 108 := by
  have := two_pow_251_lt_PRIME
  simp only [assemble, Felt.val_mul, Felt.val_add, show (Felt.ofInt (2 ^ 36)).val = 2 ^ 36 by decide, PRIME_eq]
  omega

theorem cell_lt (a : M) : (cell a).val < 2 ^ 36 := by rw [cell_val]; exact lt _

theorem assemble_pack (q : Q) :
    assemble (cell q.x.a) (cell q.x.b) (cell q.y.a) (cell q.y.b) = q.pack := by
  apply Fin.ext
  rw [assemble_val (cell_lt _) (cell_lt _) (cell_lt _) (cell_lt _), pack_val]
  simp only [cell_val]

theorem recover {a b c d : Felt} {q : Q}
    (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128)
    (hc : c.val < 2 ^ 128) (hd : d.val < 2 ^ 128)
    (rebuild : assemble a b c d = q.pack)
    (sum : (a + b + (c + d) + Felt.ofInt (2 ^ 128 - 2 ^ 36)).val < 2 ^ 128) :
    a = cell q.x.a ∧ b = cell q.x.b ∧ c = cell q.y.a ∧ d = cell q.y.b := by
  have := two_pow_251_lt_PRIME
  simp only [Felt.val_add,
    show (Felt.ofInt (2^128 - 2^36)).val = 2^128 - 2^36 by decide, PRIME_eq] at sum
  have small : a.val + b.val + c.val + d.val < 2 ^ 36 := by omega
  have h := congrArg Fin.val rebuild
  rw [assemble_val (by omega) (by omega) (by omega) (by omega), pack_val] at h
  have := lt q.x.a
  have := lt q.x.b
  have := lt q.y.a
  have := lt q.y.b
  simp only [Fin.ext_iff, cell_val]
  omega

theorem Q.sub_of_add {q x y : Q} (eq : q.add y = x) : q = x.sub y := by
  cases eq
  rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [add, sub, C.add, C.sub, Q.mk.injEq, C.mk.injEq]
  grind

theorem base_mul (x y : M) : (base x).mul (base y) = base (x*y) := by
  simp [base, Q.mul, C.mul, C.twist, C.add, Fin.mul_zero, Fin.zero_mul, Fin.add_zero]
  grind

theorem base_inv {y : M} (nz : base y ≠ base 0) :
    (base y).inv = base (reciprocal y) := by
  have small : y ≠ 0 := fun h => nz (by rw [h])
  have div := (Q.div_iff (x := base 1) (z := base (reciprocal y)) nz).mp
    (by rw [base_mul, reciprocal_mul small])
  rw [Q.mul_comm, Q.mul_one] at div
  exact div.symm

theorem domain_closed {scalar : Bool} {x y : Q} {op : Op}
    (hx : Domain scalar x) (hy : Domain scalar y) (nz : op = .div → y ≠ base 0) :
    Domain scalar (op.value x y) := by
  intro scalar'
  obtain ⟨x, rfl⟩ := hx scalar'
  obtain ⟨y, rfl⟩ := hy scalar'
  cases op with
  | add => exact ⟨x+y, by simp [Op.value, base, Q.add, C.add]⟩
  | sub => exact ⟨x-y, by simp [Op.value, base, Q.sub, C.sub]⟩
  | mul => exact ⟨x*y, base_mul x y⟩
  | div => exact ⟨x * reciprocal y, by rw [Op.value, base_inv (nz rfl), base_mul]⟩

/-- A sum assertion at this opcode has a unique reduced value. -/
theorem add_eq {a b : Q} {z : Felt} (h : Holds .add a.pack b.pack z) :
    z = (a.add b).pack := by
  obtain ⟨_, _, x, y, eq⟩ := h
  cases pack_inj x
  cases pack_inj y
  exact eq

theorem sub_eq {a b : Q} {z : Felt} (h : Holds .add z b.pack a.pack) :
    z = (a.sub b).pack := by
  obtain ⟨x, _, rfl, y, eq⟩ := h
  cases pack_inj y
  rw [Q.sub_of_add (pack_inj (show (x.add b).pack = a.pack from Eq.symm eq))]

theorem mul_eq {a b : Q} {z : Felt} (h : Holds .mul a.pack b.pack z) :
    z = (a.mul b).pack := by
  obtain ⟨_, _, x, y, eq⟩ := h
  cases pack_inj x
  cases pack_inj y
  exact eq

theorem div_eq {a b : Q} {z : Felt} (nz : b ≠ base 0) (h : Holds .mul z b.pack a.pack) :
    z = (a.mul b.inv).pack := by
  obtain ⟨x, _, rfl, y, eq⟩ := h
  cases pack_inj y
  rw [(Q.div_iff nz).mp (pack_inj (show (x.mul b).pack = a.pack from Eq.symm eq))]

end HairyCairoSpec.Casm.Packed
