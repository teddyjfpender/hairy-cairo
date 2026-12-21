import HairyCairoSpec.Opt.Poly
import HairyCairoSpec.Felt

/-! # A finite certificate for cyclic convolution over the Cairo field

Check the character law for each forward row and the left-inverse relation.
The two cubic checks suffice for every pair of runtime input vectors. No
assumption about a generator, the FFT implementation or primality is needed.
-/

namespace HairyCairoSpec.Opt.Convolution

/-- Field sum over an explicit set of indices in list order. -/
def total : List Nat → (Nat → Felt) → Felt
  | [], _ => 0
  | i :: is, f => f i + total is f

private theorem congrTotal {is : List Nat} {f g : Nat → Felt}
    (h : ∀ i ∈ is, f i = g i) : total is f = total is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [total, total, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

private theorem addTotal (is : List Nat) (f g : Nat → Felt) :
    total is f + total is g = total is (fun i => f i + g i) := by
  induction is with
  | nil => simp [total] <;> grind
  | cons i is ih => simp only [total]; rw [← ih]; grind

private theorem mulTotal (is : List Nat) (c : Felt) (f : Nat → Felt) :
    c * total is f = total is (fun i => c * f i) := by
  induction is with
  | nil => simp [total] <;> grind
  | cons i is ih => simp only [total]; rw [← ih]; grind

private theorem totalMul (is : List Nat) (f : Nat → Felt) (c : Felt) :
    total is f * c = total is (fun i => f i * c) := by
  induction is with
  | nil => simp [total] <;> grind
  | cons i is ih => simp only [total]; rw [← ih]; grind

private theorem swap (is js : List Nat) (f : Nat → Nat → Felt) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil =>
    simp only [total]
    induction js with
    | nil => rfl
    | cons j js ih => rw [total, ← ih]; exact (by decide : (0 : Felt) = 0 + 0)
  | cons i is ih => simp only [total]; rw [ih, addTotal]

/-- Evaluation of a matrix row. -/
def row (n : Nat) (a : Nat → Nat → Felt) (x : Nat → Felt) (r : Nat) : Felt :=
  total (List.range n) fun i => a r i * x i

/-- Coefficient k of the product modulo X^n - 1. -/
def cyclic (n : Nat) (x y : Nat → Felt) (k : Nat) : Felt :=
  total (List.range n) fun i => total (List.range n) fun j =>
    (if (i+j)%n = k then 1 else 0 : Felt) * (x i * y j)

/-- Sparse form used by the checker to recognize original code. -/
def coefficient (n : Nat) (x y : Nat → Atom) (k : Nat) : Poly :=
  (List.range n).map fun i => (1, [x i, y ((k+n-i)%n)])

private theorem rotate {i j k n : Nat} (hi : i < n) (hj : j < n) (hk : k < n) :
    (i+j)%n = k ↔ j = (k+n-i)%n := by
  by_cases a : i+j < n
  · rw [Nat.mod_eq_of_lt a]
    by_cases b : k+n-i < n
    · rw [Nat.mod_eq_of_lt b]; omega
    · rw [Nat.mod_eq_sub_mod (show n ≤ k+n-i by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (show n ≤ i+j by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases b : k+n-i < n
    · rw [Nat.mod_eq_of_lt b]; omega
    · rw [Nat.mod_eq_sub_mod (show n ≤ k+n-i by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem select (is : List Nat) (r : Nat) (f : Nat → Felt) (hd : is.Nodup) :
    total is (fun j => (if j = r then 1 else 0 : Felt) * f j) = if r ∈ is then f r else 0 := by
  induction is with
  | nil => simp [total]
  | cons i is ih =>
    obtain ⟨h,hd⟩ := List.nodup_cons.mp hd
    rw [total, ih hd]
    by_cases e : i = r
    · subst i; simp [h] <;> grind
    · simp [e, Ne.symm e] <;> grind

/-- The polynomial compared against each input root denotes exactly the
coefficient used in the transform theorem, in every valuation of the frame. -/
theorem coefficient_eval (ρ : Val) (n : Nat) (x y : Nat → Atom) (k : Nat) (hk : k < n) :
    Poly.eval ρ (coefficient n x y k) = cyclic n (ρ ∘ x) (ρ ∘ y) k := by
  have expand (is : List Nat) :
      Poly.eval ρ (is.map fun i => (1, [x i, y ((k+n-i)%n)])) =
      total is (fun i => ρ (x i) * ρ (y ((k+n-i)%n))) := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, Poly.eval, Mono.eval, total, ih]; grind
  rw [coefficient, expand, cyclic]
  apply congrTotal
  intro i hi
  have hi' := List.mem_range.mp hi
  let r := (k+n-i)%n
  have hr : r ∈ List.range n := List.mem_range.mpr (Nat.mod_lt _ (by omega))
  rw [← ite_eq_left hr (t := ρ (x i) * ρ (y r)) (e := (0 : Felt)),
      ← select (List.range n) r (fun j => ρ (x i) * ρ (y j)) List.nodup_range]
  apply congrTotal
  intro j hj
  simp only [rotate hi' (List.mem_range.mp hj) hk, Function.comp_apply, r]

/-- Finite matrix obligations. The inverse matrix includes normalization. -/
def valid (n : Nat) (a b : Nat → Nat → Felt) : Bool :=
  let s := List.range n
  (s.all fun r => s.all fun i => s.all fun j => a r i * a r j == a r ((i+j)%n)) &&
  (s.all fun k => s.all fun t =>
    total s (fun r => b k r * a r t) == (if t = k then 1 else 0 : Felt))

private theorem expand (n : Nat) (a : Nat → Nat → Felt) (x y : Nat → Felt)
    (r : Nat) (c : Felt) :
    c * (row n a x r * row n a y r) =
      total (List.range n) (fun i => total (List.range n) (fun j =>
        c * (a r i * a r j) * (x i * y j))) := by
  unfold row
  rw [totalMul, mulTotal]
  apply congrTotal
  intro i _
  rw [mulTotal, mulTotal]
  apply congrTotal
  intro j _
  grind

/-- All-input identity for two forward transforms, pointwise multiplication
and the scaled inverse. Applied to the same rows as the assembled-code replay. -/
theorem valid_sound {n : Nat} {a b : Nat → Nat → Felt} (h : valid n a b = true)
    (x y : Nat → Felt) (k : Nat) (hk : k < n) :
    row n b (fun r => row n a x r * row n a y r) k = cyclic n x y k := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  unfold cyclic
  rw [row]
  simp only [expand]
  rw [swap]
  apply congrTotal
  intro i hi
  rw [swap]
  apply congrTotal
  intro j hj
  rw [← totalMul]
  have lt := Nat.mod_lt (i+j) (show 0 < n by omega)
  rw [← h.2 k hk _ lt]
  congr 1
  apply congrTotal
  intro r hr
  rw [h.1 r (List.mem_range.mp hr) i (List.mem_range.mp hi) j (List.mem_range.mp hj)]


/-- Quadratic replay. Check one cyclic shift instead of every pair of
columns, and derive all inverse rows from the zeroth row. -/
def compact (n : Nat) (a b : Nat → Nat → Felt) : Bool :=
  let s := List.range n
  (s.all fun r => a r 0 == 1 && (s.all fun t =>
    a r ((t+1)%n) == a r t * a r 1 && b t r * a r t == b 0 r)) &&
  (s.all fun t =>
    total s (fun r => b 0 r * a r t) == (if t = 0 then 1 else 0 : Felt))

private theorem shiftLaw {n : Nat} (f : Nat → Felt) (base : f 0 = 1)
    (next : ∀ t < n, f ((t+1)%n) = f t * f 1) (i : Nat) (hi : i < n)
    (j : Nat) (hj : j < n) : f i * f j = f ((i+j)%n) := by
  induction j with
  | zero =>
    rw [Nat.add_zero, Nat.mod_eq_of_lt hi, base]
    grind
  | succ j ih =>
    have step := next j (by omega)
    rw [Nat.mod_eq_of_lt hj] at step
    have step' := next ((i+j)%n) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_add_mod] at step'
    rw [step, Nat.add_succ, step', ← ih (by omega)]
    grind

private theorem diffZero {n t k : Nat} (ht : t < n) (hk : k < n) :
    (t+n-k)%n = 0 ↔ t = k := by
  by_cases h : t < k
  · rw [Nat.mod_eq_of_lt (show t+n-k < n by omega)]
    omega
  · rw [show t+n-k = t-k+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The smaller certificate entails every obligation of the full matrix check. -/
theorem compact_valid {n : Nat} {a b : Nat → Nat → Felt} (h : compact n a b = true) :
    valid n a b = true := by
  simp only [compact, valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at h ⊢
  have law := fun r (hr : r < n) =>
    shiftLaw (n := n) (a r) (h.1 r hr).1 (fun t ht => ((h.1 r hr).2 t ht).1)
  refine ⟨law, ?_⟩
  intro k hk t ht
  have ht' := Nat.mod_lt (t+n-k) (show 0 < n by omega)
  have delta := h.2 _ ht'
  simp only [diffZero ht hk] at delta
  rw [← delta]
  apply congrTotal
  intro r hr
  have prod := law r (List.mem_range.mp hr) k hk _ ht'
  rw [Nat.add_mod_mod, show k + (t+n-k) = t+n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt ht] at prod
  rw [← prod, ← ((h.1 r (List.mem_range.mp hr)).2 k hk).2]
  grind

/-- Replaying the quadratic certificate suffices for every pair of inputs. -/
theorem compact_sound {n : Nat} {a b : Nat → Nat → Felt} (h : compact n a b = true)
    (x y : Nat → Felt) (k : Nat) (hk : k < n) :
    row n b (fun r => row n a x r * row n a y r) k = cyclic n x y k :=
  valid_sound (compact_valid h) x y k hk

end HairyCairoSpec.Opt.Convolution
