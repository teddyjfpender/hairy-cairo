import HairyCairoSpec.Casm.Reciprocal
import HairyCairoSpec.Refine.Mersenne

/-! # Division in the QM31 quadratic tower

The two norms vanish only for zero. The first obstruction would make
-1 a square. The second would make 5, the norm of 2+i, a square. The
two Euler tests use the same binary powering ladder as the inverse.
-/

namespace HairyCairoSpec.Casm.Packed

open HairyCairoSpec.Refine

private theorem power_add (x : M) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Fin.pow_zero, Fin.mul_one]
  | succ n ih => rw [Nat.add_succ, Fin.pow_succ, ih, Fin.mul_assoc, Fin.pow_succ]

theorem ladder_pow (x : M) (k : Nat) : ladder x k = x ^ (2 ^ k - 1) := by
  induction k with
  | zero => exact (Fin.pow_zero x).symm
  | succ k ih =>
    rw [ladder, ih, ← power_add, ← Fin.pow_succ, Nat.pow_succ]
    have := Nat.pow_pos (by decide : 0 < 2) (n := k)
    congr 1
    omega

theorem ladder_mul (x y : M) (k : Nat) : ladder (x*y) k = ladder x k * ladder y k := by
  induction k with
  | zero => rw [ladder, ladder, ladder, Fin.one_mul]
  | succ k ih => simp only [ladder, ih]; grind

theorem ladder_square {x : M} (nz : x ≠ 0) : ladder (x*x) 30 = 1 := by
  rw [ladder_mul, ladder_pow, ← power_add]
  exact FiniteResidue.fermat (by decide : 1 < modulus) cancel nz

theorem nonsquare {x y z : M} (test : ladder z 30 ≠ 1) (nz : z ≠ 0)
    (eq : x*x = z * (y*y)) : x = 0 ∧ y = 0 := by
  by_cases h : x = 0
  · rw [h, Fin.zero_mul] at eq
    have sq := (mul_zero eq.symm).resolve_left nz
    exact ⟨h, (mul_zero sq).elim id id⟩
  have ne : y ≠ 0 := by
    intro bad
    rw [bad, Fin.zero_mul, Fin.mul_zero] at eq
    exact h ((mul_zero eq).elim id id)
  have identity := congrArg (fun a => ladder a 30) eq
  change ladder (x*x) 30 = ladder (z*(y*y)) 30 at identity
  rw [ladder_square h, ladder_mul, ladder_square ne, Fin.mul_one] at identity
  exact False.elim (test identity.symm)

theorem reciprocal_mul {x : M} (nz : x ≠ 0) : reciprocal x * x = 1 := by
  unfold reciprocal
  simp only [ladder_pow]
  rw [← power_add, ← power_add, ← Fin.pow_succ, ← Fin.pow_succ]
  exact FiniteResidue.fermat (by decide : 1 < modulus) cancel nz

private theorem minus_one : ladder (0-1) 30 ≠ 1 := by decide
private theorem five : ladder 5 30 ≠ 1 := by decide

theorem C.norm_zero {x : C} (h : x.norm = 0) : x = ⟨0, 0⟩ := by
  obtain ⟨a, b⟩ := nonsquare (x := x.a) (y := x.b) minus_one (by decide)
    (by
      have eq (a b : M) (h : a + b = 0) : a = (0 - 1 : M) * b := by
        rw [show ∀ x y z : M, (x - y)*z = x*z - y*z by intros; grind, Fin.zero_mul, Fin.one_mul]
        grind
      exact eq _ _ h)
  exact (show x = ⟨x.a, x.b⟩ from rfl).trans (by rw [a, b])

theorem C.norm_mul (x y : C) : (x.mul y).norm = x.norm * y.norm := by
  simp only [norm, mul]
  grind

theorem C.norm_twist (x : C) : x.twist.norm = 5 * x.norm := by
  simp only [norm, twist]
  grind

theorem C.inv_mul {x : C} (nz : x ≠ ⟨0, 0⟩) : x.inv.mul x = ⟨1, 0⟩ := by
  have prod := reciprocal_mul (x := x.norm) (fun h => nz (norm_zero h))
  have identity (a b k : M) (eq : k * (a*a+b*b) = 1) :
      (⟨a*k, (0-b)*k⟩ : C).mul ⟨a,b⟩ = ⟨1,0⟩ := by
    simp only [mul, C.mk.injEq]
    grind
  exact identity _ _ _ prod

theorem Q.norm_zero {a : Q} (h : a.norm = ⟨0, 0⟩) : a = base 0 := by
  have sub : ∀ x y : C, x.sub y = ⟨0, 0⟩ → x = y := by
    intro x y h
    simp only [C.sub, C.mk.injEq] at h
    cases x
    cases y
    grind
  have eq := congrArg C.norm (sub _ _ h)
  rw [C.norm_mul, C.norm_twist, C.norm_mul] at eq
  obtain ⟨zero, zero'⟩ := nonsquare five (by decide) eq
  exact (show a = ⟨a.x, a.y⟩ from rfl).trans (by rw [C.norm_zero zero, C.norm_zero zero']; rfl)

private theorem Q.conjugate (x y k : C) :
    (⟨k.mul x, (⟨0, 0⟩ : C).sub (k.mul y)⟩ : Q).mul ⟨x, y⟩ =
      ⟨k.mul ((x.mul x).sub (y.mul y).twist), ⟨0, 0⟩⟩ := by
  simp only [mul, C.mul, C.add, C.sub, C.twist, Q.mk.injEq, C.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, by grind, by grind⟩

theorem Q.inv_mul {a : Q} (nz : a ≠ base 0) : a.inv.mul a = base 1 := by
  have h := C.inv_mul (x := a.norm) (fun zero => nz (norm_zero zero))
  exact (conjugate a.x a.y a.norm.inv).trans (congrArg (fun v => Q.mk v ⟨0, 0⟩) h)

theorem Q.mul_assoc (a b c : Q) : (a.mul b).mul c = a.mul (b.mul c) := by
  simp only [mul, C.mul, C.add, C.twist, Q.mk.injEq, C.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, by grind, by grind⟩

theorem Q.mul_comm (a b : Q) : a.mul b = b.mul a := by
  simp only [mul, C.mul, C.add, C.twist, Q.mk.injEq, C.mk.injEq]
  grind

theorem Q.mul_one (a : Q) : a.mul (base 1) = a := by
  rcases a with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [mul, base, C.mul, C.add, C.twist, Q.mk.injEq, C.mk.injEq]
  grind

theorem Q.div_iff {x y z : Q} (nz : y ≠ base 0) : z.mul y = x ↔ z = x.mul y.inv := by
  constructor
  · rintro rfl
    rw [mul_assoc, mul_comm y, inv_mul nz, mul_one]
  · rintro rfl
    rw [mul_assoc, inv_mul nz, mul_one]

end HairyCairoSpec.Casm.Packed
