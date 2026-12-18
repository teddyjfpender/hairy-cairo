import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Circuit limbs and range obligations

A limb comparison token stores two little-endian arrays. In the original
verifier the last step returns the difference, even when zero. V2 instead
requires a nonzero difference. Keep these distinct in the arithmetic result.
-/

namespace HairyCairoSpec.Sierra.Circuit

/-- Little-endian value. The limbs themselves occupy field cells. -/
def word : Value → Nat
  | [] => 0
  | x :: xs => x.val + 2^96 * word xs

/-- All input cells have their declared limb width. -/
def Small (xs : Value) : Prop := ∀ x ∈ xs, x.val < 2^96

theorem word_bound {xs : Value} (h : Small xs) : word xs < (2^96)^xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have hxs := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [word, List.length_cons, Nat.pow_succ (2^96) xs.length]
    omega

theorem word_high (xs : Value) (x : Felt) :
    word (xs ++ [x]) = word xs + (2^96)^xs.length * x.val := by
  induction xs with
  | nil => simp [word]
  | cons a xs ih =>
    rw [List.cons_append, word, word, ih, List.length_cons, Nat.pow_succ (2^96) xs.length,
      Nat.left_distrib, ← Nat.add_assoc, Nat.mul_comm _ (2^96), Nat.mul_assoc]

theorem limb_le {x y : Felt} (hx : x.val < 2^96) (hy : y.val < 2^96)
    (d : (y-x).val < 2^96) : x.val ≤ y.val := by
  simp only [Felt.val_sub, PRIME_eq] at d
  omega

theorem limb_lt {x y : Felt} (hx : x.val < 2^96) (hy : y.val < 2^96)
    (d : (y-x).val < 2^96) (ne : y ≠ x) : x.val < y.val :=
  Nat.lt_of_le_of_ne (limb_le hx hy d) (fun he => ne (Fin.ext he.symm))

theorem high_lt {xs ys : Value} {x y : Felt} (hlen : xs.length = ys.length)
    (hx : Small xs) (hlt : x.val < y.val) :
    word (xs ++ [x]) < word (ys ++ [y]) := by
  rw [word_high, word_high, ← hlen]
  have h := Nat.mul_le_mul_left ((2^96)^xs.length) hlt
  rw [Nat.mul_succ] at h
  have low := word_bound hx
  omega

/-- Exactly the addressed range-check cell, before interpreting the builtin.
CASM adds an offset in the natural address space. -/
def Record96 (H : Heap) (r x : Felt) : Prop :=
  ∃ (p : Felt) (k : Nat), k < 2^15 ∧ r = p + Felt.ofInt k ∧ H (p.val+k) = some x

/-- Explicit external RangeCheck96 premise, separate from RangeCheck128. -/
def Contract96 (H : Heap) (r : Felt) : Prop :=
  ∀ x, Record96 H r x → x.val < 2^96

/-- Emit one RangeCheck96 record, returning the next address. -/
def verify : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ r x, vs = [[r], [x]]
    rel := fun b vs ws => b = 0 ∧ ∃ r x, vs = [[r], [x]] ∧
      ws = [[r + Felt.ofNat' 1]] ∧ Record96 H r x }

theorem verify_bound {H : Heap} {r x : Felt} {b : Nat} {ws : List Value}
    (h : (verify H).rel b [[r], [x]] ws) (contract : Contract96 H r) :
    x.val < 2^96 := by
  obtain ⟨_, p, y, eq, _, record⟩ := h
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact contract x record

/-- The final v1 verifier only returns an obligation on y − x. -/
def single : LibfuncSem where
  branches := 1
  pre vs := ∃ x y, vs = [[x,y]]
  rel b vs ws := b = 0 ∧ ∃ x y, vs = [[x,y]] ∧ ws = [[y-x]]

/-- Compare the top two limbs. If equal the shorter obligation contains
all remaining limbs. Otherwise the returned difference must be verified. -/
def peel (n : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ xs ys : Value, vs = [xs ++ ys] ∧ xs.length = n ∧ ys.length = n
  rel b vs ws := ∃ (xs ys : Value) (x y : Felt), vs = [(xs ++ [x]) ++ (ys ++ [y])] ∧
    xs.length + 1 = n ∧ ys.length + 1 = n ∧
    ((b = 0 ∧ x = y ∧ ws = [xs ++ ys]) ∨ (b = 1 ∧ x ≠ y ∧ ws = [[y-x]]))

/-- Follow the exact v1 branch results to a final range-check, allowing
intervening stores to move a token without changing its value. -/
inductive Checked (H : Heap) (r : Felt) : Nat → Value → Prop where
  /-- The one-limb step returned the checked difference. -/
  | last {v : Value} {d : Felt} {ws : List Value} :
    single.rel 0 [v] [[d]] → (verify H).rel 0 [[r],[d]] ws → Checked H r 1 v
  /-- Two unequal high limbs returned the checked difference. -/
  | done {n : Nat} {v : Value} {d : Felt} {ws : List Value} :
    (peel n).rel 1 [v] [[d]] → (verify H).rel 0 [[r],[d]] ws → Checked H r n v
  /-- Equal high limbs produced the shorter token checked next. -/
  | more {n : Nat} {v w : Value} :
    (peel (n+1)).rel 0 [v] [w] → Checked H r n w → Checked H r (n+1) v

theorem peel_split {xs ys : Value} {n b : Nat} {ws : List Value}
    (hx : xs.length = n) (h : (peel n).rel b [xs ++ ys] ws) :
    ∃ (as bs : Value) (x y : Felt), xs = as ++ [x] ∧ ys = bs ++ [y] ∧
      as.length + 1 = n ∧ bs.length + 1 = n ∧
      ((b = 0 ∧ x = y ∧ ws = [as ++ bs]) ∨ (b = 1 ∧ x ≠ y ∧ ws = [[y-x]])) := by
  obtain ⟨as, bs, x, y, eq, ha, hb, steps⟩ := h
  have e := List.append_inj (List.cons.inj eq).1 (by simp [hx, ha])
  exact ⟨as, bs, x, y, e.1, e.2, ha, hb, steps⟩

/-- The strongest v1 result includes equality in the final limb. -/
theorem Checked.le {H : Heap} {r : Felt} {xs ys : Value} {n : Nat}
    (contract : Contract96 H r) (h : Checked H r n (xs ++ ys))
    (a : xs.length = n) (b : ys.length = n) (hx : Small xs) (hy : Small ys) :
    word xs ≤ word ys := by
  generalize eq : xs ++ ys = v at h
  induction h generalizing xs ys with
  | last h final =>
    obtain ⟨_, x, y, e, hd⟩ := h
    have eq' : xs ++ ys = [x] ++ [y] := eq.trans (List.cons.inj e).1
    obtain ⟨rfl, rfl⟩ := List.append_inj eq' a
    cases hd
    simpa [word] using limb_le (hx x (by simp)) (hy y (by simp)) (verify_bound final contract)
  | done h final =>
    subst_vars
    obtain ⟨as, bs, x, y, rfl, rfl, ha, hb, z | ⟨_, ne, hd⟩⟩ := peel_split rfl h
    · cases z.1
    cases hd
    exact Nat.le_of_lt (high_lt (by omega) (fun v hv => hx v (by simp [hv]))
      (limb_lt (hx x (by simp)) (hy y (by simp)) (verify_bound final contract) (Ne.symm ne)))
  | more h _ ih =>
    rw [← eq] at h
    obtain ⟨as, bs, x, y, rfl, rfl, ha, hb, ⟨_, rfl, hw⟩ | z⟩ := peel_split a h
    · cases hw
      rw [word_high, word_high, show as.length = bs.length by omega]
      exact Nat.add_le_add_right (ih (by omega) (by omega) (fun v hv => hx v (by simp [hv]))
        (fun v hv => hy v (by simp [hv])) rfl) _
    · cases z.1

/-- A concrete boundary witness. Equal limbs produce a valid zero
obligation in v1, so no strict comparison follows from this token. -/
theorem single_equal (x : Felt) : single.rel 0 [[x,x]] [[0]] :=
  ⟨rfl, x, x, rfl, by rw [Fin.sub_self]⟩

/-- V2 descends over equal limbs, then must write a *nonzero* difference
at the supplied RangeCheck96 pointer. There is no all-equal case. -/
inductive Strict (H : Heap) (r : Felt) : Nat → Value → Prop where
  /-- The first unequal pair produced the limb recorded in the segment. -/
  | done {n : Nat} {v : Value} {d : Felt} :
    (peel n).rel 1 [v] [[d]] → Record96 H r d → Strict H r n v
  /-- Equal high limbs leave at least one further pair to try. -/
  | more {n : Nat} {v w : Value} :
    (peel (n+1)).rel 0 [v] [w] → Strict H r n w → Strict H r (n+1) v

/-- The v2 check discharges the entire comparison in one invocation. -/
def compareAll (n : Nat) : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ r v, vs = [[r],v] ∧ v.length = 2*n
    rel := fun b vs ws => b = 0 ∧ ∃ r v, vs = [[r],v] ∧
      ws = [[r + Felt.ofNat' 1]] ∧ Strict H r n v }

theorem Strict.lt {H : Heap} {r : Felt} {xs ys : Value} {n : Nat}
    (contract : Contract96 H r) (h : Strict H r n (xs ++ ys))
    (a : xs.length = n) (b : ys.length = n) (hx : Small xs) (hy : Small ys) :
    word xs < word ys := by
  generalize eq : xs ++ ys = v at h
  induction h generalizing xs ys with
  | done h final =>
    rw [← eq] at h
    obtain ⟨as, bs, x, y, rfl, rfl, ha, hb, z | ⟨_, ne, hd⟩⟩ := peel_split a h
    · cases z.1
    cases hd
    exact high_lt (by omega) (fun v hv => hx v (by simp [hv]))
      (limb_lt (hx x (by simp)) (hy y (by simp)) (contract _ final) (Ne.symm ne))
  | more h _ ih =>
    rw [← eq] at h
    obtain ⟨as, bs, x, y, rfl, rfl, ha, hb, ⟨_, rfl, hw⟩ | z⟩ := peel_split a h
    · cases hw
      rw [word_high, word_high, show as.length = bs.length by omega]
      exact Nat.add_lt_add_right (ih (by omega) (by omega) (fun v hv => hx v (by simp [hv]))
        (fun v hv => hy v (by simp [hv])) rfl) _
    · cases z.1

/-- Equality is rejected by v2 even without interpreting the builtin. -/
theorem Strict.no_equal {H : Heap} {r : Felt} {xs : Value} {n : Nat}
    (h : Strict H r n (xs ++ xs)) (a : xs.length = n) : False := by
  generalize eq : xs ++ xs = v at h
  induction h generalizing xs with
  | done h _ =>
    rw [← eq] at h
    obtain ⟨as, bs, x, y, rfl, he, ha, hb, z | ⟨_, ne, _⟩⟩ := peel_split a h
    · cases z.1
    exact ne (List.cons.inj (List.append_inj_right he (by omega))).1
  | more h _ ih =>
    rw [← eq] at h
    obtain ⟨as, bs, x, y, rfl, he, ha, hb, ⟨_, _, hw⟩ | z⟩ := peel_split a h
    · cases List.append_inj_left he (by omega)
      cases hw
      exact ih (by omega) rfl
    · cases z.1

/-- Regression at equal four-limb values. The very same valid RC96
segment and limbs satisfy the full v1 chain and exclude the v2 result. -/
theorem equal_boundary (a b c d : Felt) :
    ∃ H : Heap, Contract96 H 0 ∧
      Checked H 0 4 ([a,b,c,d] ++ [a,b,c,d]) ∧
      ¬ Strict H 0 4 ([a,b,c,d] ++ [a,b,c,d]) := by
  refine ⟨fun _ => some 0, ?_, ?_, fun h => h.no_equal rfl⟩
  · rintro x ⟨_, _, _, _, eq⟩
    cases eq
    decide
  · refine .more (w := [a,b,c,a,b,c])
      ⟨[a,b,c], [a,b,c], d, d, rfl, rfl, rfl, Or.inl ⟨rfl,rfl,rfl⟩⟩ ?_
    refine .more (w := [a,b,a,b])
      ⟨[a,b], [a,b], c, c, rfl, rfl, rfl, Or.inl ⟨rfl,rfl,rfl⟩⟩ ?_
    refine .more (w := [a,a]) ⟨[a], [a], b, b, rfl, rfl, rfl, Or.inl ⟨rfl,rfl,rfl⟩⟩ ?_
    exact .last (ws := [[0 + Felt.ofNat' 1]]) (single_equal a)
      ⟨rfl, 0, 0, rfl, rfl, 0, 0, by decide, by decide, rfl⟩

end HairyCairoSpec.Sierra.Circuit
