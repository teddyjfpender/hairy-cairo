import HairyCairoSpec.Refine.Quotient
import HairyCairoSpec.Sierra.Libfuncs.Curve

/-! # Curve arithmetic at the Cairo prime

The cubic x^3+x+β has no root. A short polynomial calculation modulo
that cubic exhibits an inverse of X^(P−1)−1. Evaluation at a putative
root would contradict Fermat's theorem. This discharges the nonzero-y
obligation of the EC representation, including at the point constructors.

The failure path of FieldSqrt uses a nonsquare multiplier. Its success
path picks the unique square root in the lower half of the field.
-/

namespace HairyCairoSpec.Refine.CurveProof

open HairyCairoSpec.Sierra.Curve

private theorem pow_add (x : Felt) (a b : Nat) : x ^ (a+b) = x ^ a * x ^ b := by
  apply Fin.ext
  rw [Fin.val_pow, Nat.pow_add, Felt.val_mul, Fin.val_pow, Fin.val_pow, ← Nat.mul_mod]

private theorem pow_mul (x : Felt) (a b : Nat) : x ^ (a*b) = (x ^ a) ^ b := by
  apply Fin.ext
  rw [Fin.val_pow, Nat.pow_mul, Fin.val_pow, Fin.val_pow, ← Nat.pow_mod]

private theorem pow_one (x : Felt) : x ^ 1 = x := by
  apply Fin.ext
  rw [Fin.val_pow, Nat.pow_one, Nat.mod_eq_of_lt x.isLt]

private theorem pow_two (x : Felt) : x ^ 2 = x*x := by
  rw [show 2 = 1+1 by rfl, pow_add, pow_one]

private theorem fermat {x : Felt} (h : x ≠ 0) : x ^ (PRIME-1) = 1 := by
  apply Fin.ext
  rw [Fin.val_pow, CairoPrime.fermat h]
  rfl

namespace Cubic

/-- Coefficients in ascending order, reduced modulo the monic cubic. -/
private structure Poly where
  a : Felt
  b : Felt
  c : Felt
  deriving DecidableEq

private def X : Poly := ⟨0,1,0⟩
private def one : Poly := ⟨1,0,0⟩
private def minusOne : Poly := ⟨0-1,0,0⟩

private def Poly.eval (p : Poly) (x : Felt) : Felt := p.a + x*(p.b + x*p.c)

/-- Multiply by X using X^3 = −X−β. -/
private def Poly.shift (p : Poly) : Poly :=
  ⟨0 - Felt.ofInt beta*p.c, p.a - p.c, p.b⟩

private def Poly.scale (p : Poly) (k : Felt) : Poly := ⟨k*p.a, k*p.b, k*p.c⟩

private def Poly.plus (p q : Poly) : Poly := ⟨p.a+q.a, p.b+q.b, p.c+q.c⟩

private def Poly.mul (p q : Poly) : Poly :=
  (q.scale p.a).plus (((q.scale p.b).plus (q.scale p.c).shift).shift)

private def Poly.sq (p : Poly) : Nat → Poly
  | 0 => p
  | n+1 =>
    let y := p.sq n
    y.mul y

private theorem eval_shift {x : Felt} (zero : rhs x = 0) (p : Poly) :
    p.shift.eval x = x * p.eval x := by
  unfold rhs at zero
  simp only [Poly.shift, Poly.eval]
  grind

private theorem eval_plus (x : Felt) (p q : Poly) :
    (p.plus q).eval x = p.eval x + q.eval x := by
  simp only [Poly.plus, Poly.eval]
  grind

private theorem eval_scale (x k : Felt) (p : Poly) :
    (p.scale k).eval x = k * p.eval x := by
  simp only [Poly.scale, Poly.eval]
  grind

private theorem eval_mul {x : Felt} (zero : rhs x = 0) (p q : Poly) :
    (p.mul q).eval x = p.eval x * q.eval x := by
  simp only [Poly.mul, eval_plus, eval_scale, eval_shift zero]
  unfold Poly.eval
  grind

private theorem eval_sq {x : Felt} (zero : rhs x = 0) (p : Poly) (n : Nat) :
    (p.sq n).eval x = p.eval x ^ (2 ^ n) := by
  induction n with
  | zero => rw [Poly.sq, Nat.pow_zero, pow_one]
  | succ n ih =>
    rw [Poly.sq, eval_mul zero, ih, Nat.pow_succ, pow_mul, pow_two]

private def ladder (p : Poly) : Poly :=
  let t := p.sq 192
  (t.sq 59).mul ((t.sq 4).mul t)

private theorem eval_ladder {x : Felt} (zero : rhs x = 0) :
    (ladder X).eval x = x ^ (PRIME-1) := by
  have e : X.eval x = x := by simp [X, Poly.eval, Fin.mul_zero, Fin.mul_one]
  simp only [ladder, eval_mul zero, eval_sq zero, e]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  rfl

/-- Coefficients of the inverse used only in the checked identity. -/
private def witness : Poly :=
  ⟨408015277039056145888672602642878179139954158470080585609361087337767781229,
   1667143887618472075564350931345382675013501549833562432800875398127989515650,
   2935106962080035537842611299988581372091173088494006736581926048054027181133⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem certificate : ((ladder X).plus minusOne).mul witness = one := by decide

/-- No finite point has ordinate zero. -/
theorem no_root (x : Felt) : rhs x ≠ 0 := by
  intro zero
  have nz : x ≠ 0 := by
    rintro rfl
    exact (by decide : rhs 0 ≠ 0) zero
  have eq := congrArg (fun p => p.eval x) certificate
  change (((ladder X).plus minusOne).mul witness).eval x = one.eval x at eq
  rw [eval_mul zero, eval_plus, eval_ladder zero, fermat nz,
    show minusOne.eval x = 0-1 by simp only [Poly.eval, minusOne, Fin.mul_zero, Fin.add_zero],
    show one.eval x = 1 by simp [Poly.eval, one, Fin.mul_zero]] at eq
  rw [show (1 : Felt) + (0-1) = 0 by decide, Fin.zero_mul] at eq
  exact (by decide : (0 : Felt) ≠ 1) eq

end Cubic

theorem ordinate_nonzero {x y : Felt} (h : On x y) : y ≠ 0 := by
  rintro rfl
  exact Cubic.no_root x (h.symm.trans (Fin.zero_mul _))

private theorem half_power (n a b : Nat) :
    n ^ (2 ^ a + 2 ^ b * 17) % PRIME =
      CairoPrime.squares n PRIME a * (CairoPrime.squares n PRIME b ^ 17 % PRIME) % PRIME := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (n ^ (2 ^ b)), ← CairoPrime.squares_correct,
      ← CairoPrime.squares_correct]

private theorem euler_ne (a b : Nat) {n : Nat} {x : Felt}
    (e : n = 2 ^ a + 2 ^ b * 17)
    (ne : CairoPrime.squares x.val PRIME a * (CairoPrime.squares x.val PRIME b ^ 17 % PRIME)
      % PRIME ≠ (1 : Felt).val) : x ^ n ≠ 1 := by
  subst n
  intro eq
  have h := congrArg Fin.val eq
  rw [Fin.val_pow, half_power] at h
  exact ne h

set_option maxRecDepth 4096 in
/-- Three fails the Euler test for squares at the actual Cairo prime. -/
theorem euler_three : (3 : Felt) ^ ((PRIME - 1) / 2) ≠ 1 :=
  euler_ne 250 191 (by decide) (by decide)

theorem three_nonsquare (z : Felt) : z*z ≠ 3 := by
  intro eq
  have nz : z ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : Felt)*0 ≠ 3) eq
  apply euler_three
  rw [← eq, ← pow_two, ← pow_mul, show 2*((PRIME-1)/2) = PRIME-1 by decide, fermat nz]

/-- A square root of three times the right hand side excludes every true root. -/
theorem no_point {x y : Felt} (eq : y*y = rhs x * Felt.ofInt 3) : ¬∃ z, On x z := by
  rintro ⟨z, hz⟩
  obtain ⟨u, hu⟩ := CairoPrime.inverse_complete (ordinate_nonzero hz)
  have one := Felt.inverse?_sound hu
  rw [show Felt.ofInt 3 = 3 by decide, ← hz] at eq
  apply three_nonsquare (y*u)
  grind

theorem canonical_unique {x y z : Felt} (hy : Canonical x y) (hz : Canonical x z) : y = z := by
  obtain ⟨ey, ly⟩ := hy
  obtain ⟨ez, lz⟩ := hz
  have eq := Eq.trans ey ez.symm
  have prod : (y-z)*(y+z) = 0 := by grind
  rcases CairoPrime.mul_zero prod with sub | add
  · rw [← CairoPrime.sub_add y z, sub, Fin.zero_add]
  have sum := congrArg Fin.val add
  rw [Felt.val_add_of_lt (by omega), show (0 : Felt).val = 0 by rfl] at sum
  apply Fin.ext
  omega

theorem fromX_det : fromX.Deterministic := by
  rintro vs b b' ws ws' - ⟨p,x,rfl,h⟩ ⟨p',x',he,h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases h with ⟨rfl, y, rfl, ok⟩ | ⟨rfl, rfl, fail⟩ <;>
    rcases h' with ⟨rfl, z, rfl, ok'⟩ | ⟨rfl, rfl, fail'⟩
  · rw [canonical_unique ok ok']
    exact ⟨rfl, rfl⟩
  · exact False.elim (fail' ⟨y, ok.1⟩)
  · exact False.elim (fail ⟨z, ok'.1⟩)
  · exact ⟨rfl, rfl⟩

theorem neg_on {x y : Felt} (h : On x y) : On x (0-y) := by
  unfold On at *
  grind

/-- The reflected secant intersection is again on the curve. This is
a field calculation after multiplying by the nonzero denominator. -/
theorem secant_on {x y u v m : Felt} (hx : On x y) (hu : On u v)
    (hm : m*(x-u) = y-v) (nz : x-u ≠ 0) :
    let a := m*m - (x+u)
    On a (m*(x-a)-y) := by
  unfold On rhs at *
  dsimp
  apply CairoPrime.mul_cancel nz
  grind

theorem secant_of_slope {x y u v m : Felt} (hm : m*(x-u) = y-v) (nz : x-u ≠ 0) :
    let a := m*m - (x+u)
    secant x y u v = some (a, m*(x-a)-y) := by
  rw [secant, (CairoPrime.div_iff nz).mp hm]
  rfl

/-- When both secants are defined, removing the same initial point from
the updated accumulator recovers the supplied point. -/
theorem remove_offset {x y u v a b : Felt}
    (h : secant x y u v = some (a,b)) (hx : x ≠ u) (ha : a ≠ u) :
    secant a b u (0-v) = some (x,y) := by
  have nz : x-u ≠ 0 := fun hz => hx (by rw [← CairoPrime.sub_add x u, hz, Fin.zero_add])
  unfold secant at h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  have eq := (CairoPrime.div_iff nz).mpr hm
  cases h
  have nz' : m*m - (x + u) - u ≠ 0 := fun hz => ha (by
    rw [← CairoPrime.sub_add (m*m - (x+u)) u, hz, Fin.zero_add])
  have slope : (0-m)*(m*m - (x + u) - u) = m*(x-(m*m-(x+u)))-y - (0-v) := by grind
  rw [secant_of_slope slope nz']
  clear hm h
  apply congrArg some
  apply Prod.ext <;> dsimp only <;> grind

private theorem ordinate_fixed {y v : Felt} (h : y-v-y = v) : v = 0 := by
  have sum : (2:Felt)*v = 0 := by grind
  exact (CairoPrime.mul_zero sum).resolve_left (by decide)

/-- A proper secant cannot return the second point unchanged. Equality
of the x coordinates would produce its reflection instead. -/
theorem no_fixed_point {x y u v : Felt} (valid : On u v) (hx : x ≠ u) :
    secant x y u v ≠ some (u,v) := by
  intro h
  have nz : x-u ≠ 0 := fun hz => hx (by rw [← CairoPrime.sub_add x u, hz, Fin.zero_add])
  have nzv := ordinate_nonzero valid
  unfold secant at h
  obtain ⟨m, hm, ret⟩ := Option.bind_eq_some_iff.mp h
  have slope := (CairoPrime.div_iff nz).mpr hm
  clear h hm
  have eq : (m*m-(x+u), m*(x-(m*m-(x+u)))-y) = (u,v) := Option.some.inj ret
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rw [a, slope] at b
  exact nzv (ordinate_fixed b)

/-- A single update followed by finalization recovers the input point,
independently of which valid random point and box the hints provided.
The VM may refuse some offsets by its distinct-x checks. -/
theorem roundtrip {H : HairyCairoSpec.Sierra.Heap} {x y : Felt} {s t ws} {br : Nat}
    (start : (init H).rel 0 [] s) (step : add.rel 0 (s ++ [[x,y]]) t)
    (done : (finalize H).rel br t ws) : br = 0 ∧ ws = [[x,y]] := by
  obtain ⟨-, -, u, v, p, rfl, valid, saved⟩ := start
  obtain ⟨-, _, _, _, _, _, a, b, he, rfl, diff, entered, -⟩ := step
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at he
  obtain ⟨⟨rfl,rfl,rfl⟩, rfl,rfl⟩ := he
  obtain ⟨_, _, _, u', v', he, loads, result⟩ := done
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  cases loads.1.symm.trans saved.1
  cases loads.2.1.symm.trans saved.2.1
  rcases result with ⟨rfl, i, j, rfl, ne, exit, -⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have eq := Option.some.inj (exit.symm.trans (remove_offset entered diff ne))
    cases eq
    exact ⟨rfl, rfl⟩
  · exact False.elim (no_fixed_point valid diff entered)

end HairyCairoSpec.Refine.CurveProof
