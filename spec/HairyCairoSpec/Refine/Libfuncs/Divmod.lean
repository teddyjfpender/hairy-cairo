import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Refine.LocalWitness
import HairyCairoSpec.Sierra.Libfuncs.Divmod

/-! # `u8/u16/u32/u64_safe_divmod`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/int/unsigned.rs` (`Divmod`) calls
`bounded::build_div_rem` with the `KnownSmallRhs` algorithm for every width up to 64 bits
(`rhs.upper * 2**128 ≤ prime`). With `range_check = [[rc] + k]`, `a`, `b` single cells and the
tempvars `r_plus_1 = [ap + 0]`, `b_minus_r_minus_1 = [ap + 1]`, `bq = [ap + 2]`, `q = [ap + 3]`,
`r = [ap + 4]`:

```
%{ (memory[ap + 3], memory[ap + 4]) = divmod(a, b) %}
[ap + 4] = [[rc] + k], ap++              // r < 2**128
[ap - 1] = [ap + 3] + 1, ap++            // r_plus_1 = r + 1
b = [ap - 1] + [ap - 2], ap++            // b_minus_r_minus_1 = b - r_plus_1
[ap - 2] = [[rc] + k + 1], ap++          // b - r - 1 < 2**128, so r < b
[ap - 1] = [[rc] + k + 2], ap++          // q < 2**128
[ap - 3] = b * [ap - 2]                  // bq = b * q
a = [ap - 3] + [ap - 1]                  // a = bq + r
```

Outputs: `[rc] + k + 3`, `q = [ap - 2]`, `r = [ap - 1]`. Since `b < 2**64` and `q, r < 2**128`,
`b * q + r < 2**193 < prime`, so `a = b * q + r` holds over the integers and, with `r < b`, `q` and
`r` are the integer quotient and remainder (`divmod_unique`). The hint is never trusted.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The largest inclusive factor limit whose product with 2^128
is below the Cairo prime. -/
def factorLimit : Nat := 2 ^ 123 + 17 * 2 ^ 64

/-- Quotient and remainder follow from the asserted equations once
the field product and addition are shown not to wrap. -/
theorem divmod_unique_exact {x y q r d : Felt} (room : y.val * q.val + r.val < PRIME)
    (hr : r.val < 2 ^ 128) (hd : d.val < 2 ^ 128)
    (hyd : y = d + (r + 1)) (hxe : x = y * q + r) :
    q.val = x.val / y.val ∧ r.val = x.val % y.val := by
  have hP := two_pow_251_lt_PRIME
  have h1 : (1 : Felt).val = 1 := by decide
  have hr1 : (r + 1).val = r.val + 1 := by rw [Felt.val_add_of_lt (by rw [h1]; omega), h1]
  have hyv : y.val = d.val + (r.val + 1) := by
    rw [hyd, Felt.val_add_of_lt (by rw [hr1]; omega), hr1]
  have hmul : (y * q).val = y.val * q.val := by
    rw [Felt.val_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hxv : x.val = y.val * q.val + r.val := by
    rw [hxe, Felt.val_add_of_lt (by rw [hmul]; omega), hmul]
  have hry : r.val < y.val := by omega
  have hy0 : 0 < y.val := by omega
  constructor
  · rw [hxv, Nat.add_comm, Nat.add_mul_div_left _ _ hy0, Nat.div_eq_of_lt hry, Nat.zero_add]
  · rw [hxv, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hry]

/-- A small divisor is enough. With a small quotient instead, the
typed divisor may reach exactly 2^128. In both cases the residual keeps
the product-plus-remainder strictly below the field modulus. -/
theorem divmod_unique_factors {x y q r d : Felt}
    (factor : y.val < factorLimit ∨ (q.val < factorLimit ∧ y.val ≤ 2 ^ 128))
    (hr : r.val < 2 ^ 128) (hd : d.val < 2 ^ 128) (hq : q.val < 2 ^ 128)
    (hyd : y = d + (r + 1)) (hxe : x = y * q + r) :
    q.val = x.val / y.val ∧ r.val = x.val % y.val := by
  have hyq : y.val * q.val ≤ (factorLimit - 1) * 2 ^ 128 := by
    rcases factor with hy | ⟨hq', hy⟩
    · exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) hy
  have room : (factorLimit - 1) * 2 ^ 128 + 2 ^ 128 < PRIME := by decide
  exact divmod_unique_exact (by omega) hr hd hyd hxe

theorem divmod_unique {x y q r d : Felt} {L : Nat} (hL : L ≤ factorLimit) (hy : y.val < L)
    (hr : r.val < 2 ^ 128) (hd : d.val < 2 ^ 128) (hq : q.val < 2 ^ 128)
    (hyd : y = d + (r + 1)) (hxe : x = y * q + r) :
    q.val = x.val / y.val ∧ r.val = x.val % y.val :=
  divmod_unique_factors (Or.inl (Nat.lt_of_lt_of_le hy hL)) hr hd hq hyd hxe

/-- The code, for `range_check = [[rc] + k]`, `a`, `b` at the entry. -/
def divmodCode (rc : CellRef) (k : Nat) (a b : CellRef) : List Instr :=
  [⟨.assertEq ⟨.ap, 4⟩ (.doubleDeref rc k), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 3⟩ (.imm 1)), true⟩,
   ⟨.assertEq (b.shift 2) (.binOp .add ⟨.ap, -1⟩ (.deref ⟨.ap, -2⟩)), true⟩,
   ⟨.assertEq ⟨.ap, -2⟩ (.doubleDeref (rc.shift 3) (k + 1)), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 4) (k + 2)), true⟩,
   ⟨.assertEq ⟨.ap, -3⟩ (.binOp .mul (b.shift 5) (.deref ⟨.ap, -2⟩)), false⟩,
   ⟨.assertEq (a.shift 5) (.binOp .add ⟨.ap, -3⟩ (.deref ⟨.ap, -1⟩)), false⟩]

/-- `uN_safe_divmod` for `N ≤ 64`, specialised. -/
def uintSafeDivmodImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := divmodCode rc k a b
    if code.all Instr.valid then
      some ⟨code, [⟨.fallthrough, 5, 7, [[.binOp .add (rc.shift 5) (.imm (k + 3))],
        [.deref ⟨.ap, -2⟩], [.deref ⟨.ap, -1⟩]]⟩], 3, some (rc, k)⟩
    else none
  | _ => none

theorem Felt.ofInt_add_three (k : Int) : Felt.ofInt (k + 3) = Felt.ofInt k + 3 := by
  have e : k + 3 = k + 1 + 1 + 1 := by omega
  rw [e, Felt.ofInt_succ, Felt.ofInt_succ, Felt.ofInt_succ, Felt.add_assoc', Felt.add_assoc']
  congr 1

theorem CellRef.shift_zero (c : CellRef) : c.shift 0 = c := by
  rcases c with ⟨r, o⟩; cases r <;> simp [CellRef.shift]

/-- Reading a range-check cell `[[c] + j]` through a pointer the reference reads. -/
theorem read_rc {mem : Memory} {s t : Registers} {c : CellRef} {d : Nat} {p v : Felt} {j : Nat}
    (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp) (hp : c.read mem s = some p)
    (h : ResOperand.eval mem t (.doubleDeref (c.shift d) j) = some v) : mem (p.val + j) = some v := by
  simp only [ResOperand.eval] at h
  rw [CellRef.read_shift hap hfp, hp] at h
  simp only [Option.bind_some] at h
  rw [addr_eq (by omega)] at h
  have e : ((p.val : Int) + (j : Int)).toNat = p.val + j := by omega
  rwa [e] at h

/-- A pc inside the eight words of the code. -/
theorem inR8 {pc b : Nat} (k : Nat) (h : pc = b + k) (hk : k < 8 := by decide) : InRange b 8 pc :=
  ⟨by omega, by omega⟩

/-- An `ap`-relative read, for `ap = s.ap + c`, as a read of `s.ap + n`. -/
theorem readAp {mem : Memory} {s t : Registers} {c : Nat} (o : Int) (n : Nat) (ha : t.ap = s.ap + c)
    (h : (c : Int) + o = n) : CellRef.read mem t ⟨.ap, o⟩ = mem (s.ap + n) := by
  rw [read_ap mem t o (by omega)]; congr 1; omega

theorem rangedDivmodImpl_sound {N L : Nat} (hL : L ≤ factorLimit) {ins : List RefExpr} {c : Compiled}
    (h : uintSafeDivmodImpl ins = some c) : c.Implements (rangedDivmod N L) ins := by
  unfold uintSafeDivmodImpl at h
  split at h
  case h_2 => cases h
  rename_i rrc ra rb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  cases h
  dsimp only at hvalid ⊢
  intro mem s u n vals hs hrun hout
  -- The inputs.
  obtain ⟨vrc, vs₁, hvrc, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
  obtain ⟨va, vs₂, hva, hvs₂, rfl⟩ := evalRefs_cons.mp hvs₁
  obtain ⟨vb, vs₃, hvb, hvs₃, rfl⟩ := evalRefs_cons.mp hvs₂
  cases hvs₃
  rw [RefExpr.eval_asDeref ha] at hva
  rw [RefExpr.eval_asDeref hb] at hvb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hva
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hvb
  obtain ⟨p, hp, rfl⟩ := RefExpr.eval_asBuffer hrc hvrc
  obtain ⟨_, _, _, hpre, hxlt, hylt, hy0⟩ := hs.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at hpre
  obtain ⟨-, rfl, rfl⟩ := hpre
  have hrcv := hs.rc rc k rfl p hp
  -- The code.
  have hsz : ∀ brs w r, Compiled.size ⟨divmodCode rc k a b, brs, w, r⟩ = 8 := fun _ _ _ => rfl
  simp only [hsz] at hrun hout ⊢
  have hl := hs.loaded
  simp only [divmodCode] at hvalid hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hvalid
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅, v₆⟩ := hvalid
  have sz₀ : Instr.size ⟨.assertEq ⟨.ap, 4⟩ (.doubleDeref rc k), true⟩ = 1 := rfl
  have sz₁ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 3⟩ (.imm 1)), true⟩ = 2 := rfl
  have sz₂ : Instr.size ⟨.assertEq (b.shift 2) (.binOp .add ⟨.ap, -1⟩ (.deref ⟨.ap, -2⟩)), true⟩
    = 1 := rfl
  have sz₃ : Instr.size ⟨.assertEq ⟨.ap, -2⟩ (.doubleDeref (rc.shift 3) (k + 1)), true⟩ = 1 := rfl
  have sz₄ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 4) (k + 2)), true⟩ = 1 := rfl
  have sz₅ : Instr.size ⟨.assertEq ⟨.ap, -3⟩ (.binOp .mul (b.shift 5) (.deref ⟨.ap, -2⟩)), false⟩
    = 1 := rfl
  obtain ⟨l₀, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₁, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₂, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₃, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₄, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₅, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₆, -⟩ := loaded_cons.mp hl
  rw [sz₀] at l₁ l₂ l₃ l₄ l₅ l₆
  rw [sz₁] at l₂ l₃ l₄ l₅ l₆
  rw [sz₂] at l₃ l₄ l₅ l₆
  rw [sz₃] at l₄ l₅ l₆
  rw [sz₄] at l₅ l₆
  rw [sz₅] at l₆
  -- Step 0: [ap + 4] = [[rc] + k], ap++.
  obtain ⟨t₁, n₁, rfl, ⟨⟨r, hr0, hrr⟩, pc₁, ap₁, fp₁⟩, hrun⟩ :=
    hrun.stepAt (inR8 0 rfl) hout v₀ l₀
  rw [readAp (s := s) (c := 0) 4 4 rfl (by decide)] at hr0
  have hr := read_rc (d := 0) rfl rfl hp (by rw [CellRef.shift_zero]; exact hrr)
  have hrlt : r.val < 2 ^ 128 := hrcv k (show k < k + 3 from Nat.lt_add_of_pos_right (by decide)) r hr
  rw [sz₀] at pc₁
  simp only [incApBy, ↓reduceIte] at ap₁
  have hA₁ : t₁.ap = s.ap + 1 := ap₁
  -- Step 1: [ap - 1] = [ap + 3] + 1, ap++.
  obtain ⟨t₂, n₂, rfl, ⟨⟨w, hw0, hw⟩, pc₂, ap₂, fp₂⟩, hrun⟩ :=
    hrun.stepAt (inR8 1 pc₁) hout v₁ (pc₁ ▸ l₁)
  rw [readAp (s := s) (-1) 0 hA₁ (by decide)] at hw0
  simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_some,
    Option.some.injEq, Operation.apply] at hw
  obtain ⟨r', hr', hw⟩ := hw
  rw [readAp (s := s) 3 4 hA₁ (by decide), hr0] at hr'
  cases hr'
  rw [sz₁] at pc₂
  simp only [incApBy, ↓reduceIte] at ap₂
  have hA₂ : t₂.ap = s.ap + 2 := by rw [ap₂, hA₁]
  have hP₂ : t₂.pc = s.pc + 3 := by rw [pc₂, pc₁]
  have hF₂ : t₂.fp = s.fp := by rw [fp₂, fp₁]
  -- Step 2: b = [ap - 1] + [ap - 2], ap++.
  obtain ⟨t₃, n₃, rfl, ⟨⟨y', hy', hyd⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
    hrun.stepAt (inR8 3 hP₂) hout v₂ (by rw [pc₂, pc₁]; exact l₂)
  rw [CellRef.read_shift (s := s) hA₂ hF₂, hy] at hy'
  cases hy'
  simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Operation.apply] at hyd
  obtain ⟨d, hd, hyd⟩ := hyd
  rw [readAp (s := s) (-1) 1 hA₂ (by decide)] at hd
  rw [readAp (s := s) (-2) 0 hA₂ (by decide), hw0] at hyd
  simp only [Option.map_some, Option.some.injEq] at hyd
  rw [sz₂] at pc₃
  simp only [incApBy, ↓reduceIte] at ap₃
  have hA₃ : t₃.ap = s.ap + 3 := by rw [ap₃, hA₂]
  have hP₃ : t₃.pc = s.pc + 4 := by rw [pc₃, hP₂]
  have hF₃ : t₃.fp = s.fp := by rw [fp₃, hF₂]
  -- Step 3: [ap - 2] = [[rc] + k + 1], ap++.
  obtain ⟨t₄, n₄, rfl, ⟨⟨d', hd', hdr⟩, pc₄, ap₄, fp₄⟩, hrun⟩ :=
    hrun.stepAt (inR8 4 hP₃) hout v₃ (by rw [pc₃, pc₂, pc₁]; exact l₃)
  rw [readAp (s := s) (-2) 1 hA₃ (by decide), hd] at hd'
  cases hd'
  have hdrc := read_rc hA₃ hF₃ hp hdr
  have hdlt : d.val < 2 ^ 128 := hrcv (k + 1) (show k + 1 < k + 3 from Nat.add_lt_add_left (by decide) k) d
    (by rw [← Nat.add_assoc]; exact hdrc)
  rw [sz₃] at pc₄
  simp only [incApBy, ↓reduceIte] at ap₄
  have hA₄ : t₄.ap = s.ap + 4 := by rw [ap₄, hA₃]
  have hP₄ : t₄.pc = s.pc + 5 := by rw [pc₄, hP₃]
  have hF₄ : t₄.fp = s.fp := by rw [fp₄, hF₃]
  -- Step 4: [ap - 1] = [[rc] + k + 2], ap++.
  obtain ⟨t₅, n₅, rfl, ⟨⟨q, hq0, hqr⟩, pc₅, ap₅, fp₅⟩, hrun⟩ :=
    hrun.stepAt (inR8 5 hP₄) hout v₄ (by rw [pc₄, pc₃, pc₂, pc₁]; exact l₄)
  rw [readAp (s := s) (-1) 3 hA₄ (by decide)] at hq0
  have hqrc := read_rc hA₄ hF₄ hp hqr
  have hqlt : q.val < 2 ^ 128 := hrcv (k + 2) (show k + 2 < k + 3 from Nat.add_lt_add_left (by decide) k) q
    (by rw [← Nat.add_assoc]; exact hqrc)
  rw [sz₄] at pc₅
  simp only [incApBy, ↓reduceIte] at ap₅
  have hA₅ : t₅.ap = s.ap + 5 := by rw [ap₅, hA₄]
  have hP₅ : t₅.pc = s.pc + 6 := by rw [pc₅, hP₄]
  have hF₅ : t₅.fp = s.fp := by rw [fp₅, hF₄]
  -- Step 5: [ap - 3] = b * [ap - 2].
  obtain ⟨t₆, n₆, rfl, ⟨⟨e, he0, he⟩, pc₆, ap₆, fp₆⟩, hrun⟩ :=
    hrun.stepAt (inR8 6 hP₅) hout v₅ (by rw [pc₅, pc₄, pc₃, pc₂, pc₁]; exact l₅)
  rw [readAp (s := s) (-3) 2 hA₅ (by decide)] at he0
  have hq2 : CellRef.read mem t₅ ⟨.ap, -2⟩ = some q := by
    rw [readAp (s := s) (-2) 3 hA₅ (by decide), hq0]
  have hy5 : (b.shift 5).read mem t₅ = some y := by
    rw [CellRef.read_shift (s := s) hA₅ hF₅, hy]
  simp only [ResOperand.eval, DerefOrImm.eval, hy5, hq2, Option.bind_some, Option.map_some,
    Option.some.injEq, Operation.apply] at he
  rw [sz₅] at pc₆
  have hA₆ : t₆.ap = s.ap + 5 := by rw [ap₆, hA₅]; rfl
  have hP₆ : t₆.pc = s.pc + 7 := by rw [pc₆, hP₅]
  have hF₆ : t₆.fp = s.fp := by rw [fp₆, hF₅]
  -- Step 6: a = [ap - 3] + [ap - 1].
  obtain ⟨t₇, n₇, rfl, ⟨⟨x', hx', hxe⟩, pc₇, ap₇, fp₇⟩, hrun⟩ :=
    hrun.stepAt (inR8 7 hP₆) hout v₆ (by rw [pc₆, pc₅, pc₄, pc₃, pc₂, pc₁]; exact l₆)
  rw [CellRef.read_shift (s := s) hA₆ hF₆, hx] at hx'
  cases hx'
  have he3 : CellRef.read mem t₆ ⟨.ap, -3⟩ = some e := by
    rw [readAp (s := s) (-3) 2 hA₆ (by decide), he0]
  have hr6 : CellRef.read mem t₆ ⟨.ap, -1⟩ = some r := by
    rw [readAp (s := s) (-1) 4 hA₆ (by decide), hr0]
  simp only [ResOperand.eval, DerefOrImm.eval, he3, hr6, Option.bind_some, Option.map_some,
    Option.some.injEq, Operation.apply] at hxe
  have hsz7 : Instr.size ⟨.assertEq (a.shift 5) (.binOp .add ⟨.ap, -3⟩ (.deref ⟨.ap, -1⟩)), false⟩
    = 1 := rfl
  rw [hsz7] at pc₇
  have hA₇ : t₇.ap = s.ap + 5 := by rw [ap₇, hA₆]; rfl
  have hP₇ : t₇.pc = s.pc + 8 := by rw [pc₇, hP₆]
  have hF₇ : t₇.fp = s.fp := by rw [fp₇, hF₆]
  -- The exit.
  have hex : ¬ InRange s.pc 8 t₇.pc := fun h => Nat.lt_irrefl _ (hP₇ ▸ h.2)
  obtain ⟨rfl, rfl⟩ := hrun.stop hex
  have hyd' : y = d + (r + 1) := by rw [← hyd, ← hw]; rfl
  have hxe' : x = y * q + r := by rw [← hxe, ← he]
  obtain ⟨hqv, hrv⟩ := divmod_unique hL hylt hrlt hdlt hqlt hyd' hxe'
  refine ⟨0, [[p + Felt.ofInt k + 3], [q], [r]], _, rfl, hP₇, hA₇, hF₇, rfl, ?_,
    rfl, p + Felt.ofInt k, x, y, q, r, rfl, rfl, hqv, hrv⟩
  have hread : (rc.shift 5).read mem u = some p := by
    rw [CellRef.read_shift (s := s) hA₇ hF₇, hp]
  have hq' : CellRef.read mem u ⟨.ap, -2⟩ = some q := by
    rw [readAp (s := s) (-2) 3 hA₇ (by decide), hq0]
  have hr' : CellRef.read mem u ⟨.ap, -1⟩ = some r := by
    rw [readAp (s := s) (-1) 4 hA₇ (by decide), hr0]
  simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hq', hr',
    Felt.ofInt_add_three, Felt.add_assoc']

theorem uintSafeDivmodImpl_sound {L : Nat} (hL : L ≤ 2 ^ 64) {ins : List RefExpr} {c : Compiled}
    (h : uintSafeDivmodImpl ins = some c) : c.Implements (uintSafeDivmod L) ins :=
  rangedDivmodImpl_sound (N := L) (L := L) (Nat.le_trans hL (by decide)) h

/-! ## Constructive execution for ordinary safe division -/

open LocalWitness

/-- The honest hints are the natural quotient, the remainder and the distance
from the next multiple. Their field equations have no wraparound. -/
theorem divmod_advice {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128)
    (pos : 0 < y.val) :
    ∃ q r d : Felt, q.val = x.val / y.val ∧ r.val = x.val % y.val ∧
      q.val < 2^128 ∧ r.val < 2^128 ∧ d.val < 2^128 ∧
      d + (r + 1) = y ∧ y * q + r = x := by
  let q := Felt.ofNat' (x.val / y.val)
  let r := Felt.ofNat' (x.val % y.val)
  let d := Felt.ofNat' (y.val - (r.val + 1))
  have lq := Nat.div_le_self x.val y.val
  have lr := Nat.mod_lt x.val pos
  have hq : q.val = x.val / y.val :=
    (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lq x.isLt))
  have hr : r.val = x.val % y.val :=
    (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_trans lr y.isLt))
  have hd : d.val = y.val - (r.val + 1) :=
    (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt))
  refine ⟨q, r, d, hq, hr, by omega, by omega, by omega, ?_, ?_⟩
  · apply Fin.ext
    rw [Felt.val_add, Felt.val_add, Nat.add_mod_mod, hd, show (1 : Felt).val = 1 by decide,
        Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt y.isLt]
  · apply Fin.ext
    rw [Felt.val_add, Felt.val_mul, Nat.mod_add_mod, hq, hr, Nat.div_add_mod,
        Nat.mod_eq_of_lt x.isLt]

private def divCode := divmodCode ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩
private def divImage (x y q r d : Felt) :=
  image divCode [x, y, r + 1, d, y * q, q, r] [r, d, q]

private theorem divTrace (x y q r d : Felt) (restore : d + (r + 1) = y)
    (product : y * q + r = x) :
    RunIn (divImage x y q r d) (InRange 0 8) 7 start ⟨8, 72, 64⟩ := by
  let mem := divImage x y q r d
  have remCheck : Step mem start ⟨1, 68, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[0]) (i := divCode[0].repr.1)
      (o := ⟨r, pointer, r, some r⟩) (dstA := 71) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have inc : Step mem ⟨1, 68, 64⟩ ⟨3, 69, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[1]) (i := divCode[1].repr.1)
      (o := ⟨r + 1, r, 1, some (r + 1)⟩) (dstA := 67) (op0A := 71) (op1A := 2)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have gap : Step mem ⟨3, 69, 64⟩ ⟨4, 70, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[3]) (i := divCode[2].repr.1)
      (o := ⟨y, d, r + 1, some (d + (r + 1))⟩) (dstA := 66) (op0A := 68) (op1A := 67)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some restore) rfl rfl rfl
    all_goals rfl
  have gapCheck : Step mem ⟨4, 70, 64⟩ ⟨5, 71, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[4]) (i := divCode[3].repr.1)
      (o := ⟨d, pointer, d, some d⟩) (dstA := 68) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have quotCheck : Step mem ⟨5, 71, 64⟩ ⟨6, 72, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[5]) (i := divCode[4].repr.1)
      (o := ⟨q, pointer, q, some q⟩) (dstA := 70) (op0A := 64) (op1A := 130)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have mul : Step mem ⟨6, 72, 64⟩ ⟨7, 72, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[6]) (i := divCode[5].repr.1)
      (o := ⟨y * q, y, q, some (y * q)⟩) (dstA := 69) (op0A := 66) (op1A := 70)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have sum : Step mem ⟨7, 72, 64⟩ ⟨8, 72, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[7]) (i := divCode[6].repr.1)
      (o := ⟨x, y * q, r, some (y * q + r)⟩) (dstA := 65) (op0A := 69) (op1A := 71)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some product) rfl rfl rfl
    all_goals rfl
  exact .step (by decide) remCheck (.step (by decide) inc (.step (by decide) gap
    (.step (by decide) gapCheck (.step (by decide) quotCheck (.step (by decide) mul
      (.step (by decide) sum (.done _)))))))

/-- An actual seven-step execution for every admissible u8, u16, u32 or u64
pair, with the three range cells in their emitted order. -/
theorem uintSafeDivmod_constructed {x y : Felt} (hx : x.val < 2^64) (hy : y.val < 2^64)
    (pos : 0 < y.val) : ∃ c, uintSafeDivmodImpl binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  obtain ⟨q, r, d, _, _, bq, br, bd, restore, product⟩ :=
    divmod_advice (x := x) (y := y) (by omega) (by omega) pos
  refine ⟨_, rfl, ?_⟩
  refine construct [x, y, r + 1, d, y * q, q, r] [r, d, q]
    (by change (wordsOf divCode).length ≤ 64; decide)
    (by intro b hb; simp only [List.mem_singleton] at hb; subst b; dsimp only [Compiled.size]; decide)
    rfl rfl (by simp [br, bd, bq]) ?_
  exact ⟨⟨8, 72, 64⟩, 7, divTrace x y q r d restore product, by dsimp only [Compiled.size]; decide⟩

end HairyCairoSpec.Refine
