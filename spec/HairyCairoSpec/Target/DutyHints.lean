import HairyCairoSpec.Refine.Libfuncs.Divmod128
import HairyCairoSpec.Refine.Libfuncs.Index
import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Refine.Libfuncs.Signed
import HairyCairoSpec.Target.DutyForks

/-! # The local duty of the libfuncs with arithmetic hints

HONEST ONLY. For 128-bit division, square roots, address conversion and signed comparison, the prover
writes the hinted values. Each proof shows that they satisfy the equations and that every checked cell
is below `2^128`.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {m : Memory} {s : Registers} {c : Compiled} {ins : List RefExpr} {cur k : Nat} {rc : CellRef} {P : Felt}

/-! ## Tools -/

/-- A checked cell in the entry frame. -/
theorem holds_ptr {a : Advice} (w : a.Written m s.ap cur) (hp : rc.read m s = some P) (at_ : P.val + k = cur)
    {j n : Nat} {b : Bool} {x : Felt} {t : CellRef} (ht : t.read m s = some x) (hx : a.checks[j]? = some x)
    (hn : n = k + j := by rfl) : (atPtr t rc n b).Holds m s := by
  refine ⟨x, ht, ?_⟩
  have := read_check w hp at_ (d := 0) (o := (n : Nat)) (by omega) hx s.pc
  rw [CellRef.shift_zero] at this
  exact this

/-- The returned pointer in the entry frame. -/
theorem pointer_here (small : cur < 2 ^ 64) (hp : rc.read m s = some P) (at_ : P.val + k = cur) (n : Nat) :
    (advance rc k n).eval m s = some [Felt.ofNat' (cur + n)] := by
  have := pointer_out (d := 0) (n := n) (o := ((k + n : Nat) : Int)) small hp at_ (by omega) s.pc
  rw [CellRef.shift_zero] at this
  exact this

theorem next_here (small : cur < 2 ^ 64) (hp : rc.read m s = some P) (at_ : P.val + k = cur) :
    (rcNext rc k).eval m s = some [Felt.ofNat' (cur + 1)] := by
  have := pointer_out (d := 0) (n := 1) (o := ((k : Nat) : Int) + 1) small hp at_ (by omega) s.pc
  rw [CellRef.shift_zero] at this
  exact this

theorem add_swap (x y : Felt) : x + y = y + x := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_add, Nat.add_comm]

theorem val_nat {n : Nat} (h : n < 2 ^ 251) : (Felt.ofNat' n).val = n := by
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h two_pow_251_lt_PRIME)]

/-! ## Division at 128 bits -/

/-- As `divmodAdvice`, with the smaller factor shifted for the fourth check. -/
def splitDivAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [a], [b]] =>
    let q := Felt.ofNat' (a.val / b.val)
    let r := Felt.ofNat' (a.val % b.val)
    let d := b - (r + 1)
    let bias := Felt.ofInt (2 ^ 128 - ((2 ^ 64 : Nat) : Int))
    let (flag, v) := if b.val < 2 ^ 64 then (0, b + bias) else (1, q + bias)
    { stack := [r + 1, d, flag, v, b * q, q, r], checks := [q, r, d, v] }
  | _ => {}

private theorem bias_val : (Felt.ofInt (2 ^ 128 - ((2 ^ 64 : Nat) : Int))).val = 2 ^ 128 - 2 ^ 64 := by decide

private theorem biased {x : Felt} (h : x.val < 2 ^ 64) :
    (x + Felt.ofInt (2 ^ 128 - ((2 ^ 64 : Nat) : Int))).val < 2 ^ 128 := by
  rw [Felt.val_add, bias_val]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem splitDiv_serves (h : uint128DivmodImpl ins = some c) :
    Serves c uint128Divmod.pre ins splitDivAdvice NoClaim := by
  unfold uint128DivmodImpl splitDivImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  refine joined_serves h ?_ ?_
  · rintro _ ap ⟨p, x, y, rfl, hx, hy, pos⟩ _ _
    obtain ⟨bq, br, bd, -, -⟩ := divmod_facts hx hy pos
    have size : (7 : Nat) ≤ codeSize c.code ∧ c.rcBase ≠ none := by
      unfold Joined.build at h
      split at h <;> cases h
      refine ⟨?_, by simp⟩
      simp only [Joined.code, size_append, Fork.size, Joined.first, Joined.last]
      have h₁ := emit_size (splitDivBody (2 ^ 64) rc k a b).pre 0
      have h₂ := emit_size (splitDivBody (2 ^ 64) rc k a b).post
        ((splitDivBody (2 ^ 64) rc k a b).fork.finish (splitDivBody (2 ^ 64) rc k a b).d)
      have e₁ : (splitDivBody (2 ^ 64) rc k a b).pre.length = 5 := rfl
      have e₂ : (splitDivBody (2 ^ 64) rc k a b).post.length = 3 := rfl
      omega
    simp only [splitDivAdvice]
    split <;>
      refine Advice.fits_checks size.1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ size.2 rfl rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact bq
      · exact br
      · exact bd
      · exact biased ‹_›
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact bq
      · exact br
      · exact bd
      · refine biased ?_
        rw [val_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans hx (by decide)))]
        refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hx ?_)
        exact Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_not_lt ‹_›)
  · rintro m s _ cur ⟨hev, ⟨p, x, y, rfl, hx, hy, pos⟩, small, ptr, w⟩
    obtain ⟨-, -, -, restore, product⟩ := divmod_facts hx hy pos
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    by_cases lt : y.val < 2 ^ 64
    all_goals
      simp only [splitDivAdvice, lt, ite_true, ite_false] at w ⊢
      have c0 := w.tmp (k := 0) rfl
      have c1 := w.tmp (k := 1) rfl
      have c2 := w.tmp (k := 2) rfl
      have c3 := w.tmp (k := 3) rfl
      have c4 := w.tmp (k := 4) rfl
      have c5 := w.tmp (k := 5) rfl
      have c6 := w.tmp (k := 6) rfl
      refine ⟨⟨holds_ptr w hP at_ (j := 0) c5 rfl, holds_ptr w hP at_ (j := 1) c6 rfl, holds_plus c0 c6 rfl,
        holds_diff c1 rb c0, holds_ptr w hP at_ (j := 2) c1 rfl, trivial⟩, ?_,
        ⟨holds_ptr w hP at_ (j := 3) c3 rfl, holds_times c4 rb c5,
          holds_plus (ra.trans (congrArg some product.symm)) c4 c6, trivial⟩,
        outs_checks (n := 4) (Nat.le_of_ble_eq_true rfl) rfl (pointer_here small hP at_ 4)
          (refs_cons.mpr ⟨ref_deref c5, refs_cons.mpr ⟨ref_deref c6, rfl⟩⟩) rfl⟩
    · exact .inl ⟨c2, holds_plus c3 rb rfl, trivial⟩
    · exact .inr ⟨1, c2, by decide, holds_plus c3 c5 rfl, trivial⟩

/-! ## Square roots -/

/-- The integer root, by the root of a quarter. `n` bounds the number of base-4 digits. -/
def isqrt : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x =>
    let r := 2 * isqrt n (x / 4)
    if (r + 1) * (r + 1) ≤ x then r + 1 else r

theorem isqrt_floor : ∀ {n x : Nat}, x < 4 ^ n → FloorRoot x (isqrt n x)
  | 0, x, h => by
    obtain rfl : x = 0 := by simpa using h
    exact ⟨Nat.le_refl _, by decide⟩
  | n + 1, x, h => by
    obtain ⟨lo, hi⟩ := isqrt_floor (n := n) (x := x / 4) (by rw [Nat.pow_succ] at h; omega)
    unfold isqrt
    generalize isqrt n (x / 4) = r at lo hi
    have e₁ : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by simp only [Nat.add_mul, Nat.mul_add]; omega
    have e₂ : (2 * r) * (2 * r) = 4 * (r * r) := by rw [Nat.mul_mul_mul_comm]
    have e₃ : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, e₂]; omega
    have e₄ : (2 * r + 1 + 1) * (2 * r + 1 + 1) = 4 * (r * r) + 8 * r + 4 := by
      rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega]; simp only [Nat.add_mul, Nat.mul_add, e₂]; omega
    simp only
    split
    · exact ⟨‹_›, by rw [e₄]; omega⟩
    · exact ⟨by rw [e₂]; omega, by omega⟩

/-- The root, the residual, and their distances from the bounds. -/
def sqrtAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [a]] =>
    let r := Felt.ofNat' (isqrt 64 a.val)
    let f := r + Felt.ofInt (2 ^ 128 - 2 ^ 125)
    let d := a - r * r
    let e := r + r - d
    { stack := [f, r * r, d, r + r, e, r], checks := [r, f, d, e] }
  | _ => {}

private theorem sqrt_facts {x : Felt} (hx : x.val < 2 ^ 128) :
    let r := Felt.ofNat' (isqrt 64 x.val)
    r.val < 2 ^ 128 ∧ (r + Felt.ofInt (2 ^ 128 - 2 ^ 125)).val < 2 ^ 128 ∧ (x - r * r).val < 2 ^ 128 ∧
      (r + r - (x - r * r)).val < 2 ^ 128 := by
  obtain ⟨lo, hi⟩ := isqrt_floor (n := 64) (x := x.val) (Nat.lt_of_lt_of_le hx (by decide))
  generalize isqrt 64 x.val = r at lo hi
  have small : r < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun h => ?_
    have := Nat.mul_le_mul h h
    omega
  have rv : (Felt.ofNat' r).val = r := val_nat (Nat.lt_trans small (by decide))
  have e : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by simp only [Nat.add_mul, Nat.mul_add]; omega
  have bias : (Felt.ofInt (2 ^ 128 - 2 ^ 125)).val = 2 ^ 128 - 2 ^ 125 := by decide
  have sq : (Felt.ofNat' r * Felt.ofNat' r).val = r * r := by
    rw [Felt.val_mul, rv, Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]
  simp only [Felt.val_add, Felt.val_sub, rv, sq, bias, PRIME_eq]
  omega

theorem sqrt_serves (h : uintSqrtImpl ins = some c) : Serves c uintSqrt.pre ins sqrtAdvice NoClaim := by
  unfold uintSqrtImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, h⟩ := h
  refine linear_serves h ?_ ?_
  · rintro _ ap ⟨p, x, rfl, hx⟩ _ _
    obtain ⟨f₁, f₂, f₃, f₄⟩ := sqrt_facts hx
    refine Advice.fits_checks (linear_size h).1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_
      (by simp [(linear_size h).2]) rfl rfl
    simp only [sqrtAdvice, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact f₁
    · exact f₂
    · exact f₃
    · exact f₄
  · rintro m s _ cur hev ⟨p, x, rfl, hx⟩ small ptr w
    simp only [refs_cons, cell_of ha] at hev
    obtain ⟨-, ra, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have c0 := w.tmp (k := 0) rfl
    have c1 := w.tmp (k := 1) rfl
    have c2 := w.tmp (k := 2) rfl
    have c3 := w.tmp (k := 3) rfl
    have c4 := w.tmp (k := 4) rfl
    have c5 := w.tmp (k := 5) rfl
    refine ⟨Nat.le_of_ble_eq_true rfl, ⟨holds_plus c0 c5 rfl, holds_ptr w hP at_ (j := 0) c5 rfl,
      holds_ptr w hP at_ (j := 1) c0 rfl, holds_times c1 c5 c5, holds_diff c2 ra c1,
      holds_ptr w hP at_ (j := 2) c2 rfl, holds_plus c3 c5 c5, holds_diff c4 c3 c2,
      holds_ptr w hP at_ (j := 3) c4 rfl, trivial⟩, ?_⟩
    exact (outs_checks (rc := some (rc, k)) (vals := [[p], [x]]) (b := 0) (n := 4) (d := 6) (a := sqrtAdvice [[p], [x]] s.ap)
      (Nat.le_refl _) rfl (pointer_here small hP at_ 4) (refs_cons.mpr ⟨ref_deref c5, rfl⟩) rfl).2

/-! ## Membership in a wide interval -/

/-- The split `v = x * (limit / M) + y` with `x ≤ M` and `y < limit % M` exists for every `v < limit`
under this condition. -/
def Splits (limit : Nat) : Prop := limit / (2 ^ 128 - 1) ≤ limit % (2 ^ 128 - 1)

instance (limit : Nat) : Decidable (Splits limit) := inferInstanceAs (Decidable (_ ≤ _))

/-- The first part of the split. -/
def splitHigh (limit v : Nat) : Nat := min (v / (limit / (2 ^ 128 - 1))) (2 ^ 128 - 1)

theorem split_exists {limit v : Nat} (ok : Splits limit) (h : v < limit) :
    splitHigh limit v * (limit / (2 ^ 128 - 1)) ≤ v ∧
      v - splitHigh limit v * (limit / (2 ^ 128 - 1)) < limit % (2 ^ 128 - 1) := by
  unfold Splits at ok
  unfold splitHigh
  have whole := Nat.div_add_mod limit (2 ^ 128 - 1)
  generalize limit / (2 ^ 128 - 1) = q at *
  generalize limit % (2 ^ 128 - 1) = r at *
  generalize 2 ^ 128 - 1 = M at *
  rcases Nat.eq_zero_or_pos q with rfl | pos
  · simp at whole ⊢; omega
  have part := Nat.div_add_mod v q
  have small := Nat.mod_lt v pos
  rw [Nat.mul_comm] at part
  rcases Nat.le_total (v / q) M with le | le
  · rw [Nat.min_eq_left le]; omega
  · rw [Nat.min_eq_right le]
    have := Nat.mul_le_mul_right q le
    omega

/-- The four values of `splitOne`. -/
def splitCells (limit : Nat) (v : Felt) : Felt × Felt × Felt × Felt :=
  let scale := Felt.ofInt (limit / (2 ^ 128 - 1) : Nat)
  let x := Felt.ofNat' (splitHigh limit v.val)
  let y := v - x * scale
  (x, y, x * scale, y + Felt.ofInt (2 ^ 128 - (limit % (2 ^ 128 - 1) : Nat) : Int))

theorem splitCells_small {limit : Nat} {v : Felt} (ok : Splits limit) (h : v.val < limit) (hl : limit ≤ PRIME) :
    (splitCells limit v).1.val < 2 ^ 128 ∧ (splitCells limit v).2.1.val < 2 ^ 128 ∧
      (splitCells limit v).2.2.2.val < 2 ^ 128 := by
  obtain ⟨le, lt⟩ := split_exists ok h
  have high : splitHigh limit v.val ≤ 2 ^ 128 - 1 := Nat.min_le_right _ _
  have r := Nat.mod_lt limit (show 0 < 2 ^ 128 - 1 by decide)
  have xv : (Felt.ofNat' (splitHigh limit v.val)).val = splitHigh limit v.val :=
    val_nat (Nat.lt_of_le_of_lt high (by decide))
  have q : limit / (2 ^ 128 - 1) < PRIME := Nat.lt_of_le_of_lt (Nat.div_le_div_right hl) (by decide)
  have sv : (Felt.ofInt (limit / (2 ^ 128 - 1) : Nat)).val = limit / (2 ^ 128 - 1) := by
    rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt q]
  have small := v.isLt
  have pv : (Felt.ofNat' (splitHigh limit v.val) * Felt.ofInt (limit / (2 ^ 128 - 1) : Nat)).val =
      splitHigh limit v.val * (limit / (2 ^ 128 - 1)) := by
    rw [Felt.val_mul, xv, sv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le small)]
  have fv : (Felt.ofInt (2 ^ 128 - (limit % (2 ^ 128 - 1) : Nat) : Int)).val = 2 ^ 128 - limit % (2 ^ 128 - 1) := by
    have := PRIME_eq
    rw [val_const (by omega) (by omega)]; omega
  simp only [splitCells, xv, Felt.val_add, Felt.val_sub, pv, fv]
  simp only [PRIME_eq] at *
  omega

theorem splitOne_holds {a : Advice} (w : a.Written m s.ap cur) (hP : rc.read m s = some P) (at_ : P.val + k = cur)
    {limit : Nat} {v : Felt} {t : CellRef} {b : Bool} (ht : t.read m s = some v)
    (c0 : a.stack[0]? = some (splitCells limit v).1) (c1 : a.stack[1]? = some (splitCells limit v).2.1)
    (c2 : a.stack[2]? = some (splitCells limit v).2.2.1) (c3 : a.stack[3]? = some (splitCells limit v).2.2.2)
    (checks : a.checks = [(splitCells limit v).1, (splitCells limit v).2.1, (splitCells limit v).2.2.2]) :
    (splitOne rc k t limit b 0).Holds m s := by
  have c0 := w.tmp c0
  have c1 := w.tmp c1
  have c2 := w.tmp c2
  have c3 := w.tmp c3
  refine ⟨holds_times c2 c0 rfl, holds_plus (p := (splitCells limit v).2.2.1) (q := (splitCells limit v).2.1) ?_ c2 c1,
    holds_ptr w hP at_ (j := 0) c0 (by rw [checks]; rfl), holds_ptr w hP at_ (j := 1) c1 (by rw [checks]; rfl),
    holds_plus c3 c1 rfl, holds_ptr w hP at_ (j := 2) c3 (by rw [checks]; rfl), trivial⟩
  rw [ht, add_swap]
  exact congrArg some (sub_add_back v _).symm

/-- The split of the value, or of its distance above the interval. -/
def wideAdvice (len : Nat) (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [v]] =>
    if v.val < len then
      let t := splitCells len v
      { stack := [t.1, t.2.1, t.2.2.1, t.2.2.2, 1], checks := [t.1, t.2.1, t.2.2.2] }
    else
      let d := v - Felt.ofInt len
      let t := splitCells (PRIME - len) d
      { stack := [t.1, t.2.1, t.2.2.1, t.2.2.2, 0, d], checks := [t.1, t.2.1, t.2.2.2] }
  | _ => {}

/-- The size of a two-way fragment. -/
theorem choice_size {a : Choice} {T : Int} {o : Option (CellRef × Nat)} {uses : Nat} (h : a.build T o uses = some c) :
    4 + (a.start.length + a.ok.checks.length + a.fail.checks.length) ≤ codeSize c.code ∧ c.rcBase = o := by
  unfold Choice.build at h
  split at h <;> cases h
  refine ⟨?_, rfl⟩
  rw [a.size]
  have h₁ := emit_size a.start 0
  have h₂ := emit_size a.ok.checks a.d
  have h₃ := emit_size a.fail.checks a.d
  simp only [Choice.pre, Choice.bad, Choice.good]
  omega

theorem wide_serves {len : Nat} {T : Int} (hl : len < PRIME) (ok : Splits len ∧ Splits (PRIME - len))
    (h : wideIntervalImpl len T ins = some c) (s' f' : Nat) :
    Serves c (intoInterval 0 len s' f').pre ins (wideAdvice len) NoClaim := by
  unfold wideIntervalImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, h⟩ := h
  have lv : (Felt.ofInt (len : Int)).val = len := by
    rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt hl]
  have above {v : Felt} (ge : ¬ v.val < len) : (v - Felt.ofInt (len : Int)).val < PRIME - len := by
    have := v.isLt
    rw [Felt.val_sub, lv]
    simp only [PRIME_eq] at *
    omega
  refine choice_serves h ?_ ?_
  · rintro _ ap ⟨p, v, rfl⟩ _ _
    have size := (choice_size h).1
    have site : c.rcBase ≠ none := by simp [(choice_size h).2]
    simp only [wideAdvice]
    split
    · obtain ⟨f₁, f₂, f₃⟩ := splitCells_small ok.1 ‹_› (Nat.le_of_lt hl)
      refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ site rfl rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl) <;> assumption
    · obtain ⟨f₁, f₂, f₃⟩ := splitCells_small ok.2 (above ‹_›) (Nat.sub_le _ _)
      refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ site rfl rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl) <;> assumption
  · rintro m s _ cur ⟨hev, ⟨p, v, rfl⟩, small, ptr, w⟩
    simp only [refs_cons, cell_of ha] at hev
    obtain ⟨-, ra, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    refine ⟨trivial, ?_⟩
    by_cases lt : v.val < len
    · simp only [wideAdvice, lt, ite_true] at w ⊢
      refine ⟨1, w.tmp (k := 4) rfl, .inl ⟨by decide, splitOne_holds w hP at_ ra rfl rfl rfl rfl rfl, ?_⟩⟩
      exact outs_checks (n := 3) (Nat.le_of_ble_eq_true rfl) rfl (pointer_here small hP at_ 3)
        (refs_cons.mpr ⟨ref_deref ra, rfl⟩) rfl
    · simp only [wideAdvice, lt, ite_false] at w ⊢
      have c5 := w.tmp (k := 5) rfl
      refine ⟨0, w.tmp (k := 4) rfl, .inr ⟨rfl, ⟨holds_diff c5 ra rfl, splitOne_holds w hP at_ c5 rfl rfl rfl rfl rfl⟩, ?_⟩⟩
      exact outs_checks (n := 3) (Nat.le_of_ble_eq_true rfl) rfl (pointer_here small hP at_ 3) rfl rfl

/-! ## Signed integers -/

/-- The difference, or its value above `2^128`. -/
def intDiffAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [a], [b]] =>
    let d := a - b
    if asInt b ≤ asInt a then { stack := [1, d], checks := [d] }
    else { stack := [0, d, d + Felt.ofInt (2 ^ 128)], checks := [d + Felt.ofInt (2 ^ 128)] }
  | _ => {}

theorem intDiff_serves {L : Nat} {T : Int} (h : intDiffImpl L T ins = some c) :
    Serves c (intDiff L).pre ins intDiffAdvice NoClaim := by
  unfold intDiffImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hL
  refine choice_serves h ?_ ?_
  · rintro _ ap ⟨p, x, y, rfl, near⟩ _ _
    unfold Near at near
    have size := (choice_size h).1
    have site : c.rcBase ≠ none := by simp [(choice_size h).2]
    simp only [intDiffAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ site rfl rfl <;>
      simp only [List.mem_singleton, forall_eq]
    · rw [asInt_sub, PRIME_eq]; omega
    · rw [Felt.val_add, asInt_sub, val_two128, PRIME_eq]; omega
  · rintro m s _ cur ⟨hev, ⟨p, x, y, rfl, near⟩, small, ptr, w⟩
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    by_cases le : asInt y ≤ asInt x
    · simp only [intDiffAdvice, le, ite_true] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      refine ⟨⟨holds_diff c1 ra rb, trivial⟩, 1, w.tmp (k := 0) rfl, .inl ⟨by decide, ⟨holds_ptr w hP at_ (j := 0) c1 rfl, trivial⟩, ?_⟩⟩
      exact outs_checks (n := 1) (Nat.le_of_ble_eq_true rfl) rfl (next_here small hP at_)
        (refs_cons.mpr ⟨ref_deref c1, rfl⟩) rfl
    · simp only [intDiffAdvice, le, ite_false] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      have c2 := w.tmp (k := 2) rfl
      have out : ∃ v, RefExpr.eval m s [negativeDiff L] = some v := by
        unfold negativeDiff
        split
        · exact ⟨_, ref_deref c2⟩
        · simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, c1]
      obtain ⟨v, out⟩ := out
      refine ⟨⟨holds_diff c1 ra rb, trivial⟩, 0, w.tmp (k := 0) rfl, .inr ⟨rfl, ⟨holds_plus c2 c1 rfl, holds_ptr w hP at_ (j := 0) c2 rfl, trivial⟩, ?_⟩⟩
      exact outs_checks (n := 1) (Nat.le_of_ble_eq_true rfl) rfl (next_here small hP at_) (refs_cons.mpr ⟨out, rfl⟩) rfl

/-- One shifted check. -/
def shiftAdvice (flag : Felt) (shift : Int) (x : Felt) : Advice :=
  if shift = 0 then { stack := [flag], checks := [x] }
  else { stack := [flag, x + Felt.ofInt shift], checks := [x + Felt.ofInt shift] }

theorem shiftAdvice_small {flag x : Felt} {d : Int} (lo : 0 ≤ asInt x + d) (hi : asInt x + d < 2 ^ 128) :
    ∀ y ∈ (shiftAdvice flag d x).checks, y.val < 2 ^ 128 := by
  have lt := x.isLt
  have main : (x + Felt.ofInt d).val < 2 ^ 128 := by
    rw [Felt.val_add, Felt.val_ofInt]
    simp only [asInt, PRIME_eq] at lo hi lt ⊢
    split at lo <;> omega
  unfold shiftAdvice
  split
  · rename_i z
    subst z
    rw [show Felt.ofInt 0 = 0 by decide, Fin.add_zero] at main
    simpa using main
  · simpa using main

theorem shiftedCheck_holds {flag x : Felt} {d : Int} {t : CellRef} (w : (shiftAdvice flag d x).Written m s.ap cur)
    (hP : rc.read m s = some P) (at_ : P.val + k = cur) (ht : t.read m s = some x) :
    (tmp 0).read m s = some flag ∧ (shiftedCheck rc k t d).Holds m s ∧ (shiftAdvice flag d x).checks.length = 1 ∧
      (shiftAdvice flag d x).stack.length ≤ 1 + apIncs ((shiftedCheck rc k t d).emit 1) ∧
      (shiftAdvice flag d x).fresh = none := by
  unfold shiftAdvice shiftedCheck at *
  split at w
  · rename_i z
    simp only [z, ite_true]
    exact ⟨w.tmp rfl, ⟨holds_ptr w hP at_ (j := 0) ht rfl, trivial⟩, rfl, Nat.le_of_ble_eq_true rfl, trivial⟩
  · rename_i z
    simp only [z, ite_false]
    have c1 := w.tmp (k := 1) rfl
    exact ⟨w.tmp (k := 0) rfl, ⟨holds_plus c1 ht rfl, holds_ptr w hP at_ (j := 0) c1 rfl, trivial⟩, rfl, Nat.le_of_ble_eq_true rfl, trivial⟩

theorem shift_fits {flag x : Felt} {d : Int} {ap : Nat} (size : 2 ≤ codeSize c.code) (site : c.rcBase ≠ none)
    (lo : 0 ≤ asInt x + d) (hi : asInt x + d < 2 ^ 128) : (shiftAdvice flag d x).Fits c ap := by
  have small := shiftAdvice_small (flag := flag) lo hi
  unfold shiftAdvice at *
  split at small <;> rename_i z
  · simp only [z, ite_true]
    exact Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) small site rfl rfl
  · simp only [z, ite_false]
    exact Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) small site rfl rfl

private theorem asInt_lt (x : Felt) : asInt x < 2 ^ 128 := by
  have := x.isLt
  simp only [asInt, PRIME_eq] at *
  split <;> omega

/-- The distance from zero. -/
def signAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [x]] => if asInt x < 0 then shiftAdvice 1 (2 ^ 128 - 0) x else shiftAdvice 0 (-0) x
  | _ => {}

/-- **Only the boundary zero.** The Sierra premise is that the argument lies in `[-2^128, 2^128)`. For
another boundary the distance can exceed one range check, and then no prover completes. -/
theorem sign_serves {T : Int} (h : constrainIntImpl 0 T ins = some c) :
    Serves c (constrainInt 0).pre ins signAdvice NoClaim := by
  unfold constrainIntImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i lims
  refine choice_serves h ?_ ?_
  · rintro _ ap ⟨p, x, rfl, typed⟩ _ _
    unfold machineInteger at typed
    have hi := asInt_lt x
    have size : 2 ≤ codeSize c.code := by have := (choice_size h).1; omega
    have site : c.rcBase ≠ none := by simp [(choice_size h).2]
    simp only [signAdvice]
    split <;> exact shift_fits size site (by omega) (by omega)
  · rintro m s _ cur ⟨hev, ⟨p, x, rfl, typed⟩, small, ptr, w⟩
    simp only [refs_cons, cell_of ha] at hev
    obtain ⟨-, ra, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    refine ⟨trivial, ?_⟩
    by_cases lt : asInt x < 0 <;> simp only [signAdvice, lt, ite_true, ite_false] at w ⊢ <;>
      obtain ⟨flag, holds, count, len, fresh⟩ := shiftedCheck_holds w hP at_ ra
    · exact ⟨1, flag, .inl ⟨by decide, holds, outs_checks (n := 1) len count (next_here small hP at_)
        (refs_cons.mpr ⟨ref_deref ra, rfl⟩) fresh⟩⟩
    · exact ⟨0, flag, .inr ⟨rfl, holds, outs_checks (n := 1) len count (next_here small hP at_)
        (refs_cons.mpr ⟨ref_deref ra, rfl⟩) fresh⟩⟩

/-- The value, or its distance above `-2^128`. -/
def nonnegativeAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [x]] => if 0 ≤ asInt x then shiftAdvice 1 0 x else shiftAdvice 0 (2 ^ 128) x
  | _ => {}

theorem nonnegative_serves {T : Int} (h : downcastNonnegativeImpl T ins = some c) (limit : Int) :
    Serves c (downcastNonnegative limit).pre ins nonnegativeAdvice NoClaim := by
  unfold downcastNonnegativeImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, h⟩ := h
  refine choice_serves h ?_ ?_
  · rintro _ ap ⟨p, x, rfl, typed, -⟩ _ _
    unfold machineInteger at typed
    have hi := asInt_lt x
    have size : 2 ≤ codeSize c.code := by have := (choice_size h).1; omega
    have site : c.rcBase ≠ none := by simp [(choice_size h).2]
    simp only [nonnegativeAdvice]
    split <;> exact shift_fits size site (by omega) (by omega)
  · rintro m s _ cur ⟨hev, ⟨p, x, rfl, typed, -⟩, small, ptr, w⟩
    simp only [refs_cons, cell_of ha] at hev
    obtain ⟨-, ra, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    refine ⟨trivial, ?_⟩
    by_cases le : 0 ≤ asInt x <;> simp only [nonnegativeAdvice, le, ite_true, ite_false] at w ⊢ <;>
      obtain ⟨flag, holds, count, len, fresh⟩ := shiftedCheck_holds w hP at_ ra
    · exact ⟨1, flag, .inl ⟨by decide, holds, outs_checks (n := 1) len count (next_here small hP at_)
        (refs_cons.mpr ⟨ref_deref ra, rfl⟩) fresh⟩⟩
    · exact ⟨0, flag, .inr ⟨rfl, holds, outs_checks (n := 1) len count (next_here small hP at_) rfl fresh⟩⟩

end HairyCairoSpec.Target
