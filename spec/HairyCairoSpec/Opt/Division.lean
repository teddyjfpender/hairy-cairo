import HairyCairoSpec.Opt.Fold

/-! # Checked quotient and residue sums by Euclidean descent

At each step strip the integer parts of both coefficients. For the
remaining line, sum columns instead of rows. Its new denominator is the
old slope modulo the old denominator, hence strictly smaller. -/

namespace HairyCairoSpec.Opt.Fold

open HairyCairoSpec

/-- Range checks and one field equation completely determine both results
of DivMod. In particular a forged quotient cannot wrap around the field. -/
theorem divmod_unique (x m q r : Nat)
    (hx : x < 2^128) (hm : 0 < m) (hu : m < 2^32)
    (hq : q < 2^128) (hr : r < 2^128)
    (hb : (Felt.ofNat' r + Felt.ofNat' (2^128-m)).val < 2^128)
    (he : Felt.ofNat' x = Felt.ofNat' q * Felt.ofNat' m + Felt.ofNat' r) :
    q = x/m ∧ r = x%m := by
  have hp := two_pow_251_lt_PRIME
  have h := (guard_true hr (show m ≤ 2^128 by omega)).mp hb
  have prod := Nat.mul_le_mul (show q ≤ 2^128 by omega) (show m ≤ 2^32 by omega)
  have v := congrArg Fin.val he
  simp only [Felt.val_add, Felt.val_mul, Felt.val_ofNat'] at v
  rw [Nat.mod_eq_of_lt (show x < PRIME by omega), Nat.mod_eq_of_lt (show q < PRIME by omega),
      Nat.mod_eq_of_lt (show m < PRIME by omega), Nat.mod_eq_of_lt (show q*m < PRIME by omega),
      Nat.mod_eq_of_lt (show r < PRIME by omega), Nat.mod_eq_of_lt (show q*m+r < PRIME by omega)] at v
  have e : x = r+q*m := by omega
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨(Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)).symm, rfl⟩

/-- Sum of floors of a line over zero-based indices. -/
def floors (a b m n : Nat) := total (fun i => (a*i+b)/m) n

/-- Corresponding sum of residues. -/
def residues (a b m n : Nat) := total (fun i => (a*i+b)%m) n

/-- Original checked source semantics for the two accumulating u32 values. -/
def checkedDiv (a b m : Nat) : Nat → Option (Nat × Nat)
  | 0 => some (0,0)
  | i+1 => do
    let (q,r) ← checkedDiv a b m i
    let x := a*i+b
    guard (a*i < 2^32 && x < 2^32 && 0 < m && q+x/m < 2^32 && r+x%m < 2^32)
    return (q+x/m, r+x%m)

/-- The three entry guards imply safety of every checked arithmetic step. -/
theorem division_safe (a b m n : Nat) (hm : 0 < m) (hn : n ≤ m)
    (hr : n*m < 2^32) (hx : a*(n-1)+b < 2^32) :
    checkedDiv a b m n = some (floors a b m n, residues a b m n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := Nat.mul_le_mul_left a (show n-1 ≤ n+1-1 by omega)
    have prev' := Nat.mul_le_mul_right m (show n ≤ n+1 by omega)
    have ok := ih (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hx
    have quot : floors a b m (n+1) ≤ (n+1)*((2^32-1)/m) := by
      apply total_bound
      intro i hi
      have := Nat.mul_le_mul_left a (show i ≤ n by omega)
      exact Nat.div_le_div_right (by omega)
    have rem : residues a b m (n+1) ≤ (n+1)*m :=
      total_bound _ _ _ fun i _ => Nat.le_of_lt (Nat.mod_lt _ hm)
    have high := Nat.le_trans (Nat.mul_le_mul_right ((2^32-1)/m) hn) (Nat.mul_div_le (2^32-1) m)
    simp only [floors, residues, total] at quot rem
    have v : a*n+b < 2^32 := by omega
    have v' : a*n < 2^32 := by omega
    have q : floors a b m n + (a*n+b)/m < 2^32 := by unfold floors; omega
    have r : residues a b m n + (a*n+b)%m < 2^32 := by unfold residues; omega
    rw [checkedDiv,ok]
    simp [v,v',hm,q,r,guard]
    exact ⟨rfl,rfl⟩

/-- Sum of the indices. -/
def triangular (n : Nat) : Nat := total id n

/-- Avoid a division until the two consecutive factors have been multiplied. -/
theorem triangular_twice (n : Nat) : triangular n * 2 = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (triangular n + n) * 2 = _
    rw [Nat.add_mul, ih]
    cases n <;> simp <;> grind

/-- Once the quotient sum is known, obtain the residue sum without a
second pass over the range. -/
theorem residue_sum (a b m n : Nat) :
    floors a b m n * m + residues a b m n = triangular n * a + n*b := by
  induction n with
  | zero => simp [floors, residues, triangular, total]
  | succ n ih =>
    have := Nat.div_add_mod (a*n+b) m
    simp only [floors,residues,triangular,total,id] at ih ⊢
    grind

private theorem add_denominator (a b m n : Nat) (hm : 0 < m) :
    floors a (b+m) m n = floors a b m n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [floors,total] at ih ⊢
    rw [ih, ← Nat.add_assoc (a*n) b m, Nat.add_div_right _ hm]
    omega

private theorem shift_line (a b m n : Nat) :
    floors a b m (n+1) = b/m + floors a (a+b) m n := by
  induction n with
  | zero => simp [floors,total]
  | succ n ih =>
    change floors a b m (n+1) + (a*(n+1)+b)/m = _
    rw [ih,Nat.mul_succ,Nat.add_assoc (a*n),Nat.add_assoc]
    rfl

-- Adding a to the final ordinate either shifts all columns by one,
-- or does the same and introduces a new column of height zero.
private theorem column_step (a m y : Nat) (ha : a < m) (pos : 0 < a) :
    floors m ((y+a)%m) a ((y+a)/m) = floors m (y%m) a (y/m) + y/m := by
  have hm : 0 < m := by omega
  have hr := Nat.mod_lt y hm
  by_cases h : y%m+a < m
  · have e : y+a = (y%m+a)+m*(y/m) := by have := Nat.div_add_mod y m; omega
    rw [e,Nat.add_mul_div_left _ _ hm,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.zero_add]
    exact add_denominator _ _ _ _ (by omega)
  · let r := y%m+a-m
    have lt : r < a := by unfold r; omega
    have h' : r < m := by omega
    have e : y+a = r+m*(y/m+1) := by
      have := Nat.div_add_mod y m
      rw [Nat.mul_succ]
      unfold r
      omega
    rw [e,Nat.add_mul_div_left _ _ hm,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h',Nat.div_eq_of_lt h',Nat.zero_add]
    rw [shift_line,Nat.div_eq_of_lt lt,Nat.zero_add,
        show m+r = y%m+a by unfold r; omega]
    exact add_denominator _ _ _ _ (by omega)

/-- Exchange rows and columns of the lattice below a line with reduced
coefficients. A zero slope gives an empty column sum. -/
theorem interchange (a b m n : Nat) (ha : a < m) (hb : b < m) :
    floors a b m n = floors m ((a*n+b)%m) a ((a*n+b)/m) := by
  by_cases hz : a = 0
  · subst a
    induction n with
    | zero => simp [floors,total,Nat.div_eq_of_lt hb]
    | succ n ih =>
      simp [floors,total,Nat.div_eq_of_lt hb] at ih ⊢
      exact ih
  induction n with
  | zero => simp [floors,total,Nat.div_eq_of_lt hb]
  | succ n ih =>
    change floors a b m n + (a*n+b)/m = _
    rw [ih,Nat.mul_succ,Nat.add_right_comm (a*n) a b]
    exact (column_step a m _ ha (by omega)).symm

/-- Strip both integer coefficients before taking the reciprocal slope. -/
theorem strip (a b m n : Nat) (hm : 0 < m) :
    floors a b m n = triangular n*(a/m) + n*(b/m) + floors (a%m) (b%m) m n := by
  induction n with
  | zero => simp [floors,triangular,total]
  | succ n ih =>
    have split : a*n+b = (a%m*n+b%m) + (a/m*n+b/m)*m := by
      have := congrArg (· * n) (Nat.div_add_mod a m)
      have := Nat.div_add_mod b m
      grind
    change floors a b m n + (a*n+b)/m = _
    rw [ih,split,Nat.add_mul_div_right _ _ hm]
    simp only [floors,triangular,total,id]
    grind

/-- One iteration of Euclidean descent. The new denominator is strictly
smaller and the new count cannot be larger than the previous count. -/
theorem descent (a b m n : Nat) (hm : 0 < m) :
    let y := a%m*n + b%m
    a%m < m ∧ y/m ≤ n ∧ (y/m ≠ 0 → 0 < a%m) ∧
    floors a b m n = triangular n*(a/m) + n*(b/m) + floors m (y%m) (a%m) (y/m) := by
  intro y
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  refine ⟨ha, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right n (Nat.le_of_lt ha)
    have h : y/m < n+1 := by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, Nat.mul_comm n m]
      unfold y
      omega
    omega
  · intro h
    by_cases hz : a%m = 0
    · simp [y,hz,Nat.div_eq_of_lt hb] at h
    · omega
  · rw [strip _ _ _ _ hm, interchange _ _ _ _ ha hb]

/-- The accumulated quotient at the bottom of the Euclidean loop. -/
def euclid (a b m n acc : Nat) : Nat :=
  if _hm : 0 < m then
    let y := a%m*n + b%m
    let next := acc + triangular n*(a/m) + n*(b/m)
    if y/m == 0 then next
    else euclid m (y%m) (a%m) (y/m) next
  else acc
termination_by m
decreasing_by exact Nat.mod_lt _ _hm

/-- The descent invariant also guarantees valid divmod inputs. Each next
line has u32 coefficients, its divisor is nonzero on every back edge,
and all ordinates used as division inputs fit in u64. -/
theorem euclid_exact (a b m n acc : Nat) (hm : 0 < m) (hu : m < 2^32)
    (hn : n < 2^32) (ha : a < 2^32) (hb : b < 2^32) :
    euclid a b m n acc = acc + floors a b m n ∧
    a%m*n+b%m < 2^64 ∧ a/m < 2^32 ∧ b/m < 2^32 := by
  induction m using Nat.strongRecOn generalizing a b n acc with
  | ind m ih =>
    let y := a%m*n+b%m
    obtain ⟨lt,le,nz,step⟩ := descent a b m n hm
    have hv : y < 2^64 := by
      have := Nat.mul_le_mul (show a%m ≤ 2^32-1 by omega) (show n ≤ 2^32-1 by omega)
      have := Nat.mod_lt b hm
      unfold y
      omega
    refine ⟨?_, hv, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha,
                      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb⟩
    rw [euclid, dite_eq_left hm, step]
    by_cases h : y/m = 0
    · unfold y at h
      simp only [h, beq_self_eq_true, ite_true]
      rw [show floors m _ _ 0 = 0 from rfl]
      omega
    · have small := Nat.mod_lt y hm
      have eq := (ih (a%m) lt m (y%m) (y/m) (acc + triangular n*(a/m) + n*(b/m))
        (nz h) (by omega) (by unfold y; omega) hu (by omega)).1
      unfold y at eq h
      simp only [beq_iff_eq, h, ite_false, eq]
      omega

/-- The fast result coincides with all source additions and the original
checked multiply, including its return field order. -/
theorem division_refine (a b m n : Nat) (hm : 0 < m) (hu : m < 2^32)
    (ha : a < 2^32) (hb : b < 2^32)
    (hn : n ≤ m) (hr : n*m < 2^32) (hx : a*(n-1)+b < 2^32) :
    let q := euclid a b m n 0
    checkedDiv a b m n = some (q, triangular n*a + n*b - q*m) := by
  have eq := (euclid_exact a b m n 0 hm hu (by omega) ha hb).1
  simp only [Nat.zero_add] at eq
  intro q
  unfold q
  rw [division_safe a b m n hm hn hr hx, eq, ← residue_sum a b m n, Nat.add_sub_cancel_left]

/-- The original endpoints determine twice the linear total. -/
theorem endpoint_total (a b n : Nat) :
    (a*(n-1)+b+b)*n = (triangular n*a+n*b)*2 := by
  have := congrArg (· * a) (triangular_twice n)
  grind

/-- A one-element range needs no guards beyond the typed input. -/
theorem singleton (a b m : Nat) (hb : b < 2^32) (hm : 0 < m) :
    checkedDiv a b m 1 = some (b/m, b%m) := by
  have hq := Nat.lt_of_le_of_lt (Nat.div_le_self b m) hb
  have hr := Nat.lt_of_le_of_lt (Nat.mod_le b m) hb
  simp [checkedDiv, hm, hb, hq, hr, guard]

end HairyCairoSpec.Opt.Fold
