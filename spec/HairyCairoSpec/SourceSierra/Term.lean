import HairyCairoSpec.Felt

/-!
# Integer terms and checked arithmetic

The source-to-Sierra validator writes every number as an integer term over the variables of a path.
A felt cell is the residue of such a term. A path collects facts: a term is not negative, its
residue is zero, or its residue is not zero.

Nobody trusts the search for an argument. A certificate gives a term as a sum of products of known
nonnegative terms, and `proves_sound` turns an accepted certificate into the bound. Equality of
terms is equality of the polynomial normal form of Lean core, whose correctness is proved there.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

/-- An integer term. The syntax and its normal form are those of Lean core. -/
abbrev Term := Lean.Grind.CommRing.Expr

deriving instance DecidableEq for Lean.Grind.CommRing.Expr

/-- A valuation of the variables. -/
abbrev World := Nat → Int

namespace Term

/-- The value of a term. -/
def eval (w : World) : Term → Int
  | .num k | .intCast k => k
  | .natCast k => k
  | .var i => w i
  | .neg a => - eval w a
  | .add a b => eval w a + eval w b
  | .sub a b => eval w a - eval w b
  | .mul a b => eval w a * eval w b
  | .pow a k => eval w a ^ k

/-- All variables are below `n`. -/
def below (n : Nat) : Term → Bool
  | .num _ | .intCast _ | .natCast _ => true
  | .var i => decide (i < n)
  | .neg a | .pow a _ => below n a
  | .add a b | .sub a b | .mul a b => below n a && below n b

/-- One more than the greatest variable. -/
def span : Term → Nat
  | .num _ | .intCast _ | .natCast _ => 0
  | .var i => i + 1
  | .neg a | .pow a _ => span a
  | .add a b | .sub a b | .mul a b => max (span a) (span b)

/-- Replaces the variables. -/
def subst (g : Nat → Term) : Term → Term
  | .num k => .num k
  | .intCast k => .intCast k
  | .natCast k => .natCast k
  | .var i => g i
  | .neg a => .neg (subst g a)
  | .add a b => .add (subst g a) (subst g b)
  | .sub a b => .sub (subst g a) (subst g b)
  | .mul a b => .mul (subst g a) (subst g b)
  | .pow a k => .pow (subst g a) k

theorem eval_subst (w : World) (g : Nat → Term) (t : Term) :
    eval w (subst g t) = eval (fun i => eval w (g i)) t := by
  induction t with
  | num | natCast | intCast | var => rfl
  | neg a ih | pow a _ ih => simp only [subst, eval, ih]
  | add a b x y | sub a b x y | mul a b x y => simp only [subst, eval, x, y]

/-- Only the variables of a term matter. -/
theorem eval_congr {n : Nat} {w v : World} (h : ∀ i < n, w i = v i) {t : Term}
    (b : below n t = true) : eval w t = eval v t := by
  induction t with
  | num | natCast | intCast => rfl
  | var i => exact h i (by simpa [below] using b)
  | neg a ih | pow a _ ih => simp only [eval, ih b]
  | add a b x y | sub a b x y | mul a b x y =>
    simp only [below, Bool.and_eq_true] at b
    simp only [eval, x b.1, y b.2]

theorem below_mono {n m : Nat} (le : n ≤ m) {t : Term} (h : below n t = true) :
    below m t = true := by
  induction t with
  | num | natCast | intCast => rfl
  | var i => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) le)
  | neg a ih | pow a _ ih => exact ih h
  | add a b x y | sub a b x y | mul a b x y =>
    simp only [below, Bool.and_eq_true] at h ⊢; exact ⟨x h.1, y h.2⟩

theorem below_span (t : Term) : below (span t) t = true := by
  induction t with
  | num | natCast | intCast => rfl
  | var i => simp [below, span]
  | neg a ih | pow a _ ih => exact ih
  | add a b x y | sub a b x y | mul a b x y =>
    simp only [below, span, Bool.and_eq_true]
    exact ⟨below_mono (Nat.le_max_left ..) x, below_mono (Nat.le_max_right ..) y⟩

private theorem pair {α : Type} (f : α → α → α) {a b c d : α} (h : a = b) (k : c = d) :
    f a c = f b d := by rw [h, k]

/-- The values of the variables up to `n`, in the form that Lean core reads. -/
def context (w : World) : Nat → Lean.RArray Int
  | 0 => .leaf (w 0)
  | n + 1 => .branch (n + 1) (context w n) (.leaf (w (n + 1)))

theorem context_get (w : World) : ∀ {n i : Nat}, i ≤ n → (context w n).get i = w i
  | 0, i, h => by cases Nat.le_zero.mp h; rfl
  | n + 1, i, h => by
    show (Nat.ble (n + 1) i).rec ((context w n).get i) (w (n + 1)) = w i
    cases e : Nat.ble (n + 1) i with
    | false =>
      have : ¬ n + 1 ≤ i := fun g => by rw [Nat.ble_eq.mpr g] at e; cases e
      exact context_get w (by omega)
    | true => rw [show i = n + 1 from Nat.le_antisymm h (Nat.ble_eq.mp e)]

/-- The evaluation of Lean core agrees. -/
theorem eval_denote {w : World} {n : Nat} {t : Term} (h : below n t = true) :
    t.denote (context w n) = eval w t := by
  induction t with
  | num k => exact Lean.Grind.CommRing.denoteInt_eq k
  | natCast | intCast => rfl
  | var i =>
    simp only [below, decide_eq_true_eq] at h
    exact context_get w (Nat.le_of_lt h)
  | neg a ih => exact congrArg (- ·) (ih h)
  | pow a k ih => exact congrArg (· ^ k) (ih h)
  | add a b x y =>
    simp only [below, Bool.and_eq_true] at h
    exact pair (· + ·) (x h.1) (y h.2)
  | sub a b x y =>
    simp only [below, Bool.and_eq_true] at h
    exact pair (· - ·) (x h.1) (y h.2)
  | mul a b x y =>
    simp only [below, Bool.and_eq_true] at h
    exact pair (· * ·) (x h.1) (y h.2)

/-- The terms have one normal form. -/
def same (a b : Term) : Bool := a.toPoly == b.toPoly

theorem same_sound {a b : Term} (h : same a b = true) (w : World) : eval w a = eval w b := by
  have grow : ∀ t : Term, span t ≤ span a + span b + 1 →
      below (span a + span b + 1) t = true := fun t le => below_mono le (below_span t)
  rw [← eval_denote (n := span a + span b + 1) (grow a (by omega)),
    ← eval_denote (n := span a + span b + 1) (grow b (by omega)),
    ← Lean.Grind.CommRing.Expr.denote_toPoly, ← Lean.Grind.CommRing.Expr.denote_toPoly,
    eq_of_beq h]

end Term

/-! ## Facts -/

/-- What is known of the variables on a path. -/
inductive Fact where
  /-- The integer is not negative. -/
  | nonneg (t : Term)
  /-- The residue is zero. -/
  | same (t : Term)
  /-- The residue is not zero. -/
  | differ (t : Term)
  deriving DecidableEq

namespace Fact

/-- The meaning. -/
def holds (w : World) : Fact → Prop
  | .nonneg t => 0 ≤ t.eval w
  | .same t => Felt.ofInt (t.eval w) = 0
  | .differ t => Felt.ofInt (t.eval w) ≠ 0

/-- The term. -/
def term : Fact → Term
  | .nonneg t | .same t | .differ t => t

/-- Replaces the variables. -/
def subst (g : Nat → Term) : Fact → Fact
  | .nonneg t => .nonneg (t.subst g)
  | .same t => .same (t.subst g)
  | .differ t => .differ (t.subst g)

theorem holds_subst {w : World} {g : Nat → Term} {f : Fact} :
    (f.subst g).holds w ↔ f.holds fun i => (g i).eval w := by
  cases f <;> simp only [subst, holds, Term.eval_subst]

theorem holds_congr {n : Nat} {w v : World} (h : ∀ i < n, w i = v i) {f : Fact}
    (b : f.term.below n = true) (k : f.holds w) : f.holds v := by
  cases f <;> simp only [holds, term] at * <;> rwa [← Term.eval_congr h b]

end Fact

/-- All facts hold. -/
abbrev Holds (w : World) (fs : List Fact) : Prop := ∀ f ∈ fs, f.holds w

/-! ## Certificates for bounds -/

/-- An argument for `0 ≤ t`: `scale * t` is `slack` plus products of nonnegative facts, each with a
nonnegative factor. Facts are named by position. -/
structure Cert where
  /-- One less than the factor of `t`. -/
  scale : Nat := 0
  /-- The constant. -/
  slack : Nat := 0
  /-- Factors and the positions of the facts in each product. -/
  prods : List (Nat × List Nat) := []

/-- The product of the named facts. -/
def product (fs : List Fact) : List Nat → Option Term
  | [] => some (.num 1)
  | i :: is => match fs[i]?, product fs is with
    | some (.nonneg t), some r => some (.mul t r)
    | _, _ => none

/-- The sum that a certificate names. -/
def total (fs : List Fact) (slack : Nat) : List (Nat × List Nat) → Option Term
  | [] => some (.num slack)
  | (k, is) :: r => match product fs is, total fs slack r with
    | some a, some b => some (.add (.mul (.num k) a) b)
    | _, _ => none

/-- Does the certificate give `0 ≤ t`? -/
def proves (fs : List Fact) (t : Term) (c : Cert) : Bool :=
  match total fs c.slack c.prods with
  | some s => Term.same (.mul (.num (c.scale + 1 : Nat)) t) s
  | none => false

variable {w : World} {fs : List Fact}

theorem product_sound (h : Holds w fs) : ∀ {is : List Nat} {r : Term},
    product fs is = some r → 0 ≤ r.eval w
  | [], r, e => by cases e; exact Int.zero_le_ofNat 1
  | i :: is, r, e => by
    simp only [product] at e
    split at e
    · next t r' hf hr =>
      cases e
      exact Int.mul_nonneg (h _ (List.mem_of_getElem? hf)) (product_sound h hr)
    · cases e

theorem total_sound (h : Holds w fs) {k : Nat} : ∀ {ps : List (Nat × List Nat)} {r : Term},
    total fs k ps = some r → 0 ≤ r.eval w
  | [], r, e => by cases e; exact Int.natCast_nonneg _
  | (m, is) :: ps, r, e => by
    simp only [total] at e
    split at e
    · next a b ha hb =>
      cases e
      exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (product_sound h ha))
        (total_sound h hb)
    · cases e

/-- **An accepted certificate proves the bound**, whoever wrote it. -/
theorem proves_sound {t : Term} {c : Cert} (h : Holds w fs) (ok : proves fs t c = true) :
    0 ≤ t.eval w := by
  unfold proves at ok
  split at ok
  · next s hs =>
    have e := Term.same_sound ok w
    have := total_sound h hs
    simp only [Term.eval] at e
    rw [← e] at this
    exact Int.nonneg_of_mul_nonneg_right this (by omega)
  · cases ok

/-- **An impossible path is dropped.** -/
theorem absurd_sound {c : Cert} (ok : proves fs (.num (-1)) c = true) : ¬ Holds w fs :=
  fun h => absurd (proves_sound h ok) (by simp [Term.eval])

/-! ## Residues -/

theorem ofInt_zero_iff {z : Int} : Felt.ofInt z = 0 ↔ (PRIME : Int) ∣ z := by
  constructor
  · intro h
    have h := congrArg Fin.val h
    rw [Felt.val_ofInt] at h
    have h0 : 0 ≤ z % (PRIME : Int) := Int.emod_nonneg _ (by rw [PRIME_eq]; decide)
    have z0 : ((0 : Felt).val) = 0 := rfl
    rw [z0] at h
    exact Int.dvd_of_emod_eq_zero (by omega)
  · intro h
    apply Fin.ext
    rw [Felt.val_ofInt, Int.emod_eq_zero_of_dvd h]; rfl

theorem ofInt_eq_iff {a b : Int} : Felt.ofInt a = Felt.ofInt b ↔ Felt.ofInt (a - b) = 0 := by
  rw [ofInt_zero_iff]
  have p : (0 : Int) < PRIME := by rw [PRIME_eq]; decide
  constructor
  · intro h
    have h := congrArg Fin.val h
    rw [Felt.val_ofInt, Felt.val_ofInt] at h
    have h0 := Int.emod_nonneg a (Int.ne_of_gt p)
    have h1 := Int.emod_nonneg b (Int.ne_of_gt p)
    exact Int.dvd_of_emod_eq_zero (Int.emod_emod_of_dvd _ (Int.dvd_refl _) ▸ by
      rw [Int.sub_emod, show a % (PRIME : Int) = b % PRIME by omega]; simp)
  · rintro ⟨k, e⟩
    apply Fin.ext
    rw [Felt.val_ofInt, Felt.val_ofInt, show a = b + PRIME * k by omega,
      Int.add_mul_emod_self_left]

private theorem prime_pos : (0 : Int) < PRIME := by rw [PRIME_eq]; decide

/-- The canonical integer of a residue. -/
theorem ofInt_val (x : Felt) : Felt.ofInt x.val = x :=
  Fin.ext (by rw [Felt.val_ofInt_of_nonneg (Int.natCast_nonneg _) (by exact_mod_cast x.isLt)]; rfl)

/-- The canonical integer, as a remainder. -/
theorem val_int (z : Int) : ((Felt.ofInt z).val : Int) = z % PRIME := by
  rw [Felt.val_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt prime_pos))]

theorem ofInt_mod (z : Int) : Felt.ofInt (z % PRIME) = Felt.ofInt z := by
  rw [← val_int, ofInt_val]

theorem ofInt_add (a b : Int) : Felt.ofInt (a + b) = Felt.ofInt a + Felt.ofInt b := by
  rw [← ofInt_val (Felt.ofInt a + Felt.ofInt b), Felt.val_add, Int.natCast_emod, Int.natCast_add,
    val_int, val_int, ofInt_mod, ofInt_eq_iff, ofInt_zero_iff]
  have x := Int.dvd_self_sub_emod (x := a) (m := PRIME)
  have y := Int.dvd_self_sub_emod (x := b) (m := PRIME)
  have := Int.dvd_add x y
  rwa [show a - a % (PRIME : Int) + (b - b % PRIME) = a + b - (a % PRIME + b % PRIME) by omega]
    at this

theorem ofInt_mul (a b : Int) : Felt.ofInt (a * b) = Felt.ofInt a * Felt.ofInt b := by
  rw [← ofInt_val (Felt.ofInt a * Felt.ofInt b), Felt.val_mul, Int.natCast_emod, Int.natCast_mul,
    val_int, val_int, ofInt_mod, ← ofInt_mod (a * b), Int.mul_emod, ofInt_mod]

theorem ofInt_sub (a b : Int) : Felt.ofInt (a - b) = Felt.ofInt a - Felt.ofInt b := by
  have h : Felt.ofInt a = Felt.ofInt (a - b) + Felt.ofInt b := by
    rw [← ofInt_add, Int.sub_add_cancel]
  apply Fin.ext
  have v := congrArg Fin.val h
  rw [Felt.val_add] at v
  rw [Felt.val_sub, v]
  have := (Felt.ofInt (a - b)).isLt
  have := (Felt.ofInt b).isLt
  generalize (Felt.ofInt (a - b)).val = x at *
  generalize (Felt.ofInt b).val = y at *
  simp only [PRIME_eq] at *
  omega

/-- A small residue of zero is zero. This is the only way from the field back to the integers. -/
theorem small {z : Int} (h : Felt.ofInt z = 0) (lo : -(PRIME : Int) < z) (hi : z < PRIME) :
    z = 0 := by
  obtain ⟨k, rfl⟩ := ofInt_zero_iff.mp h
  rw [PRIME_eq] at lo hi ⊢; omega

/-- An equation of the field follows from another by a polynomial identity and a multiple of the
prime. -/
theorem congruent {z y m k : Int} (h : Felt.ofInt y = 0) (e : z = m * y + PRIME * k) :
    Felt.ofInt z = 0 := by
  obtain ⟨q, rfl⟩ := ofInt_zero_iff.mp h
  exact ofInt_zero_iff.mpr ⟨m * q + k, by
    rw [e, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm m]⟩

/-- **Quotient by witness**: the quotient and remainder of Sierra are those of the source. -/
theorem quotient {a b q r : Int} (e : a = q * b + r) (r0 : 0 ≤ r) (rb : r < b) (a0 : 0 ≤ a) :
    a.tdiv b = q ∧ a.tmod b = r := by
  have b0 : 0 < b := by omega
  have d : a / b = q := by
    rw [e, Int.add_comm, Int.add_mul_ediv_right _ _ (Int.ne_of_gt b0),
      Int.ediv_eq_zero_of_lt r0 rb]; omega
  have m : a % b = r := by
    rw [e, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt r0 rb]
  exact ⟨(Int.tdiv_eq_ediv_of_nonneg a0).trans d, (Int.tmod_eq_emod_of_nonneg a0).trans m⟩

/-- A term whose residue is `z`'s, up to a multiple of the prime: `z = m * y + PRIME * k`. -/
def residue (z y k : Term) (m : Int) : Bool :=
  Term.same z (.add (.mul (.num m) y) (.mul (.num (PRIME : Nat)) k))

theorem residue_sound {z y k : Term} {m : Int} (ok : residue z y k m = true)
    (h : Felt.ofInt (y.eval w) = 0) : Felt.ofInt (z.eval w) = 0 :=
  congruent h (by simpa only [Term.eval] using Term.same_sound ok w)

/-! ## Controls -/

private def top : Term := .num (2 ^ 32 - 1)
private def box : List Fact :=
  [.nonneg (.var 0), .nonneg (.sub top (.var 0)), .nonneg (.var 1), .nonneg (.sub top (.var 1))]

/-- `a * b ≤ (2^32-1)^2` from the four ranges. A bound that is one too small is refused. -/
example : proves box (.sub (.mul top top) (.mul (.var 0) (.var 1)))
      { prods := [(2 ^ 32 - 1, [1]), (1, [0, 3])] } = true ∧
    proves box (.sub (.sub (.mul top top) (.num 1)) (.mul (.var 0) (.var 1)))
      { prods := [(2 ^ 32 - 1, [1]), (1, [0, 3])] } = false := by decide +kernel

/-- `0 ≤ 2 * x` gives `0 ≤ x`, and `0 ≤ x` with `x ≤ -1` is impossible. -/
example : proves [.nonneg (.mul (.num 2) (.var 0))] (.var 0)
      { scale := 1, prods := [(1, [0])] } = true ∧
    proves [.nonneg (.var 0), .nonneg (.sub (.num (-1)) (.var 0))] (.num (-1))
      { prods := [(1, [0]), (1, [1])] } = true := by decide +kernel

/-- An integer that is not zero can have the residue zero, so the facts keep the two apart. -/
example : (PRIME : Int) ≠ 0 ∧ Felt.ofInt PRIME = 0 :=
  ⟨by rw [PRIME_eq]; decide, ofInt_zero_iff.mpr (Int.dvd_refl _)⟩

end HairyCairoSpec.SourceSierra
