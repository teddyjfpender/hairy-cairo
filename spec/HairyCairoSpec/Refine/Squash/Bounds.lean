import HairyCairoSpec.Refine.Squash.Wrapper

/-! # Natural range-check addresses and comparison of field keys

A range-check window refers to the actual half-open interval of RC
cells consumed on this execution. Its length follows from the groups.
In the large-key path the two checked integers determine two arcs up
to permutation. Their total is below the Cairo prime. A reversed pair
of keys would make every pair of arcs at least that long.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary

/-- The usual 128-bit builtin condition on a specified interval. -/
def Checked (H : Heap) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → ∀ x, H i = some x → x.val < 2 ^ 128

variable {H : Heap} {rc a b nextRc : Felt} {u : Usage}

theorem Checked.sub {i j k l : Nat} (h : Checked H i l) (lo : i ≤ j) (hi : k ≤ l) :
    Checked H j k := fun p hp hq => h p (by omega) (by omega)

theorem plus_val {x : Felt} {n : Nat} (bound : x.val + n < PRIME) :
    (x + Felt.ofNat' n).val = x.val + n := by
  rw [Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (show n < PRIME by omega), Nat.mod_eq_of_lt bound]

theorem plus_one {x : Felt} (bound : x.val + 1 < PRIME) : (x+1).val = x.val+1 :=
  plus_val (n := 1) bound

theorem plus_two {x : Felt} (bound : x.val + 2 < PRIME) : (x+2).val = x.val+2 :=
  plus_val (n := 2) bound

theorem plus_three {x : Felt} (bound : x.val + 3 < PRIME) : (x+3).val = x.val+3 :=
  plus_val (n := 3) bound

theorem plus_five {x : Felt} (bound : x.val + 5 < PRIME) : (x+5).val = x.val+5 :=
  plus_val (n := 5) bound

theorem group_advance {s e k p : Felt} {r : Nat}
    (h : Group H s e k rc p nextRc r) (bound : rc.val+1+r < PRIME) :
    nextRc.val = rc.val + 1 + r := by
  obtain ⟨_, _, _, _, _, _, _, trail, _⟩ := h
  have step := plus_one (x := rc) (by omega)
  rw [trail_rc trail, plus_val (by rw [step]; omega), step]

theorem order_advance {flag : Felt} {route : Comparison}
    (h : Ordered H flag rc a b nextRc route) (bound : rc.val+5 < PRIME) :
    rc.val+2 ≤ nextRc.val ∧ nextRc.val ≤ rc.val+5 := by
  rcases h with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
  · rw [plus_two (by omega)]; omega
  rw [plus_five bound]; omega

theorem groups_advance {s e flag p k q : Felt}
    (h : Groups H s e flag rc p k nextRc q u) (bound : rc.val+u.space < PRIME) :
    rc.val + u.count ≤ nextRc.val ∧ nextRc.val ≤ rc.val + u.space ∧ u.count ≤ u.space := by
  induction h with
  | last g =>
    simp only [Usage.count, Usage.last] at *
    have eq := group_advance g (by omega)
    rw [plus_one (by omega)]
    omega
  | more g cmp _ ih =>
    simp only [Usage.count, Usage.push] at *
    have eq := group_advance g (by omega)
    have step := order_advance cmp (by omega)
    have := ih (by omega)
    omega

private theorem pair_sum {s t x y : Felt} (small : s.val + t.val < PRIME)
    (sum : s+t = x+y) (product : s*t = x*y) : x.val + y.val < PRIME := by
  have zero : (s-x)*(s-y) = 0 := by grind
  rcases CairoPrime.mul_zero zero with eq | eq
  · have a : s = x := by grind
    have b : t = y := by grind
    rwa [← a, ← b]
  have a : s = y := by grind
  have b : t = x := by grind
  rwa [← a, ← b, Nat.add_comm]

private theorem arc_bound {x y u v : Felt}
    (x' : x.val < 2^128) (y' : y.val < 2^128) (u' : u.val < 2^128) (v' : v.val < 2^128) :
    (x + y * 3544607988759775765608368578435044694).val +
      (u + v * 5316911983139663648412552867652567041).val < PRIME := by
  simp only [Felt.val_add, Felt.val_mul,
    show (3544607988759775765608368578435044694 : Felt).val =
      3544607988759775765608368578435044694 by decide,
    show (5316911983139663648412552867652567041 : Felt).val =
      5316911983139663648412552867652567041 by decide]
  have := PRIME_eq
  rw [Nat.mod_eq_of_lt (show y.val * 3544607988759775765608368578435044694 < PRIME by omega),
      Nat.mod_eq_of_lt (show v.val * 5316911983139663648412552867652567041 < PRIME by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem arcs_order {route : Comparison} (h : Arcs H rc a b route)
    (checked : Checked H (rc.val+1) (rc.val+5)) : a.val < b.val := by
  obtain ⟨x, y, u, v, hx, hy, hu, hv, ne, pair⟩ := h
  have small := arc_bound (checked _ (by omega) (by omega) _ hx)
    (checked _ (by omega) (by omega) _ hy) (checked _ (by omega) (by omega) _ hu)
    (checked _ (by omega) (by omega) _ hv)
  by_cases less : a.val < b.val
  · exact less
  have rev : b.val < a.val := Nat.lt_of_le_of_ne (by omega) (fun h => ne (Fin.ext h.symm))
  have diff : (b-a).val = PRIME - a.val + b.val := by
    rw [Felt.val_sub, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  have last : (-b-1).val = PRIME - b.val - 1 := by
    rw [show -b-1 = (-1 : Felt)-b by grind, Felt.val_sub, show (-1 : Felt).val = PRIME-1 by decide,
      show PRIME - b.val + (PRIME-1) = PRIME - b.val - 1 + PRIME by have := b.isLt; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rcases pair with ⟨_, (⟨s, t⟩ | ⟨s, t⟩)⟩ | ⟨_, s, t⟩
  · have := pair_sum (x := b-a) (y := -b-1) small (s.trans (by grind)) (t.trans (by grind))
    omega
  · have := pair_sum small s t
    omega
  have := pair_sum (x := a) (y := b-a) small (s.trans (by grind)) t
  omega

/-- Each small-key comparison can increase the key by at most 2^128.
The remaining allocation bound supplies more than enough budget. -/
def KeyBound (big key : Felt) (remaining : Nat) :=
  big = 0 → key.val + remaining * 2^128 < 2^200

theorem ordered {big : Felt} {route : Comparison} {r : Nat}
    (cmp : Ordered H big rc a b nextRc route) (room : rc.val+5 < PRIME)
    (valid : Checked H rc.val nextRc.val) (bound : KeyBound big a (r+1)) :
    a.val < b.val ∧ KeyBound big b r := by
  rcases cmp with ⟨small, _, rfl, gap, hgap, eq⟩ | ⟨bigKey, rfl, arcs⟩
  · have budget := bound small
    rw [plus_two (by omega)] at valid
    have hg := valid _ (by omega) (by omega) _ hgap
    rw [eq]
    unfold KeyBound
    have x : a.val + 1 < PRIME := by have := PRIME_eq; omega
    rw [Felt.val_add, plus_one x, Nat.mod_eq_of_lt (by have := PRIME_eq; omega)]
    omega
  rw [plus_five room] at valid
  exact ⟨arcs_order arcs (valid.sub (by omega) (by omega)), fun h => absurd h bigKey⟩

end HairyCairoSpec.Refine.Squash
