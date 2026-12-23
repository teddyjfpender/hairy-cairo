/-!
# How far one wallet is ahead

Some builtins have their own price, which the operating system fixes at run time. A lead is an
amount of gas and a count for each of these builtins. Leads are compared entry by entry, so that a
comparison holds for all prices.
-/

namespace HairyCairoSpec.Improve

/-- Gas, and then uses of each priced builtin. Missing entries are zero. -/
abbrev Lead := List Int

namespace Lead

/-- The value of the entries from builtin `i` on. -/
def rest (π : Nat → Nat) : Nat → List Int → Int
  | _, [] => 0
  | i, x :: xs => x * π i + rest π (i + 1) xs

/-- The value when the builtins cost `π`. -/
def worth (π : Nat → Nat) : Lead → Int
  | [] => 0
  | x :: xs => x + rest π 0 xs

/-- Combine the entries. `f` has to give zero for two zeros. -/
def zip (f : Int → Int → Int) : List Int → List Int → List Int
  | [], ys => ys.map (f 0)
  | x :: xs, ys => f x (ys.headD 0) :: zip f xs ys.tail

/-- The sum. -/
def add (a b : Lead) : Lead := zip (· + ·) a b

/-- The difference. -/
def sub (a b : Lead) : Lead := zip (· - ·) a b

/-- At most as much, for each entry. -/
def le (a b : Lead) : Bool := (sub b a).all (0 ≤ ·)

private theorem rest_split (π : Nat → Nat) (i : Nat) : ∀ ys : List Int,
    rest π i ys = ys.headD 0 * π i + rest π (i + 1) ys.tail
  | [] => by simp [rest]
  | _ :: _ => rfl

private theorem worth_split (π : Nat → Nat) : ∀ ys : Lead,
    ys.worth π = ys.headD 0 + rest π 0 ys.tail
  | [] => rfl
  | _ :: _ => rfl

private theorem zip_add (π : Nat → Nat) : ∀ (i : Nat) (a b : List Int),
    rest π i (zip (· + ·) a b) = rest π i a + rest π i b
  | i, [], ys => by simp [zip, rest]
  | i, x :: xs, ys => by
    rw [rest_split π i ys]; simp only [zip, rest, zip_add π (i + 1) xs ys.tail, Int.add_mul]; omega

private theorem rest_neg (π : Nat → Nat) : ∀ (i : Nat) (ys : List Int),
    rest π i (ys.map (0 - ·)) = - rest π i ys
  | _, [] => rfl
  | i, y :: ys => by
    rw [List.map_cons, rest, rest_neg π (i + 1) ys, rest, Int.zero_sub, Int.neg_mul]; omega

private theorem zip_sub (π : Nat → Nat) : ∀ (i : Nat) (a b : List Int),
    rest π i (zip (· - ·) a b) = rest π i a - rest π i b
  | i, [], ys => by simp only [zip, rest_neg, rest]; omega
  | i, x :: xs, ys => by
    rw [rest_split π i ys]; simp only [zip, rest, zip_sub π (i + 1) xs ys.tail, Int.sub_mul]; omega

theorem worth_add (π : Nat → Nat) (a b : Lead) : (add a b).worth π = a.worth π + b.worth π := by
  cases a with
  | nil => simp [add, zip, worth]
  | cons x xs => rw [worth_split π b]; simp only [add, zip, worth, zip_add]; omega

theorem worth_sub (π : Nat → Nat) (a b : Lead) : (sub a b).worth π = a.worth π - b.worth π := by
  cases a with
  | nil => cases b <;> simp only [sub, zip, worth, List.map_nil, List.map_cons, rest_neg] <;> omega
  | cons x xs => rw [worth_split π b]; simp only [sub, zip, worth, zip_sub]; omega

private theorem rest_nonneg (π : Nat → Nat) : ∀ (i : Nat) (a : List Int), a.all (0 ≤ ·) = true →
    0 ≤ rest π i a
  | _, [], _ => Int.le_refl 0
  | i, x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have a := Int.mul_nonneg h.1 (Int.natCast_nonneg (π i))
    have b := rest_nonneg π (i + 1) xs h.2
    simp only [rest]; omega

private theorem worth_nonneg (π : Nat → Nat) : ∀ {a : Lead}, a.all (0 ≤ ·) = true → 0 ≤ a.worth π
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := rest_nonneg π 0 xs h.2
    simp only [worth]; omega

/-- The comparison holds for all prices. -/
theorem le_sound (π : Nat → Nat) {a b : Lead} (h : a.le b = true) : a.worth π ≤ b.worth π := by
  have s := worth_nonneg π h
  rw [worth_sub] at s; omega

end Lead

end HairyCairoSpec.Improve
