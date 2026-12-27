import HairyCairoSpec.Refine.Construct
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.FromFelt

/-! # Exact high and low limbs of a felt252

The canonical representative may be as large as PRIME - 1. The high
limb can therefore equal (PRIME - 1) / 2^128 only if the low limb is zero.
The two arms of an internal conditional establish this disjunction, and
the guarded exit forces a nonzero high limb.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The largest possible high limb. -/
abbrev top128 : Nat := 10633823966279327296825105735305134080

theorem exact_limbs {x hi lo : Felt} (h : hi.val < 2 ^ 128) (l : lo.val < 2 ^ 128)
    (eq : x = hi * Felt.ofInt (2 ^ 128) + lo)
    (bound : (hi + Felt.ofInt (-(top128 : Int)) = 0 ∧
        (lo + Felt.ofInt (2 ^ 128 - 1)).val < 2 ^ 128) ∨
      (hi + Felt.ofInt (-(top128 : Int)) ≠ 0 ∧
        (hi + Felt.ofInt (2 ^ 128 - (top128 : Int))).val < 2 ^ 128)) :
    x.val = hi.val * 2 ^ 128 + lo.val := by
  have nobig : hi.val * 2 ^ 128 + lo.val < PRIME := by
    rcases bound with ⟨cap, low⟩ | ⟨-, small⟩
    · have hcap := congrArg Fin.val cap
      have lz := shifted_bound (limit := 1) (by decide) l low
      rw [Felt.val_add, show (Felt.ofInt (-(top128 : Int))).val = PRIME - top128 by decide,
        show (0 : Felt).val = 0 by rfl] at hcap
      simp only [top128, PRIME_eq] at hcap ⊢
      omega
    · have hb := shifted_bound (limit := top128) (by decide) h small
      simp only [top128, PRIME_eq] at hb ⊢
      omega
  rw [eq, Felt.val_add, Felt.val_mul, show (Felt.ofInt (2 ^ 128)).val = 2 ^ 128 by decide,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) nobig), Nat.mod_eq_of_lt nobig]

/-- Full split fragment including the high-limb test. -/
def split128 (rc : CellRef) (k : Nat) (a : CellRef) : Guarded :=
  let hi := tmp 4
  let lo := tmp 5
  { flag := tmp 0
    ok := ⟨[atPtr a rc k], [advance rc k 1, [.deref a]]⟩
    pre := [atPtr hi rc k true, atPtr lo rc (k+1) true,
      times (tmp 1) hi (.imm (2 ^ 128)), plus a (tmp 1) (.deref lo),
      plus (tmp 2) hi (.imm (-(top128 : Int)))]
    middle := .fork ⟨tmp 2, false, [plus (tmp 3) lo (.imm (2 ^ 128 - 1)) false],
      [plus (tmp 3) hi (.imm (2 ^ 128 - (top128 : Int))) false]⟩
    fail := ⟨[atPtr (tmp 3) rc (k+2)], [advance rc k 3, [.deref hi], [.deref lo]]⟩
    guard := hi }

/-- The u128s_from_felt252 implementation. The path that finds the input below `2^128` checks
and hands on one cell. The path that splits the input checks three. -/
def uint128sFromFeltImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    (split128 rc k a).build T (some (rc, k)) (.test (tmp 0) 3 1)
  | _ => none

theorem uint128sFromFeltImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : uint128sFromFeltImpl T ins = some c) : c.Implements uint128sFromFelt ins := by
  unfold uint128sFromFeltImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  apply Guarded.sound (sem := fun _ => uint128sFromFelt) h
  intro mem s vs e
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  constructor
  · intro flag checks
    rw [RcUses.eval_nonzero (cell := tmp 0) flag] at e
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 1], [x]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inl ⟨rfl, rfl, check_bound e hp checks.1 hx⟩⟩
    simp [split128, evalRefs, eval_advance _ _ hp]
    simp [RefExpr.eval, CellExpr.eval, hx]
  · intro flag pre fork post nz
    rw [RcUses.eval_zero (cell := tmp 0) flag] at e
    obtain ⟨hi, hi₀⟩ := read_tmp s 4 e.total
    obtain ⟨lo, lo₀⟩ := read_tmp s 5 e.total
    obtain ⟨rhi, rlo, mul, sum, add, -⟩ := pre
    have eq := Option.some.inj (hx.symm.trans (read_plus sum (read_times mul hi₀ rfl) lo₀))
    have nonzero : hi.val ≠ 0 := fun h => nz (hi₀.trans (congrArg some (Fin.ext h)))
    have hhi := check_bound e hp rhi hi₀
    have hlo := check_bound e hp rlo lo₀
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3], [hi], [lo]], ?_, p + Felt.ofInt k, x, rfl,
      Or.inr ⟨rfl, hi, lo, rfl, nonzero, hlo, exact_limbs hhi hlo eq ?_⟩⟩
    · simp [split128, evalRefs, eval_advance _ _ hp]
      simp [RefExpr.eval, CellExpr.eval, hi₀, lo₀]
    · have flag := read_plus add hi₀ rfl
      rcases fork with ⟨zero, checks⟩ | ⟨v, hv, vn, checks⟩
      · exact Or.inl ⟨Option.some.inj (flag.symm.trans zero),
          check_bound e hp post.1 (read_plus checks.1 lo₀ rfl)⟩
      · exact Or.inr ⟨(Option.some.inj (flag.symm.trans hv)).symm ▸ vn,
          check_bound e hp post.1 (read_plus checks.1 hi₀ rfl)⟩

/-! ## A terminating execution for every canonical field element -/

open LocalWitness

/-- Small inputs fall through. Larger inputs split into two limbs and
the top high limb takes the additional low-limb check before rejoining. -/
theorem uint128sFromFelt_constructed (x : Felt) :
    ∃ c, uint128sFromFeltImpl 1000 unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  have valid : ((split128 ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩).code 1000).all Instr.valid = true := by rfl
  by_cases small : x.val < 2^128
  · exact Guarded.construct [x, 0, 1] [x] valid rfl rfl (List.forall_mem_singleton.mpr small) rfl
      (.inl ⟨1, rfl, by decide, checked rfl rfl, trivial⟩)
  have hp : 2^128 < PRIME := by decide
  obtain ⟨hi, lo, large, low, eq⟩ : ∃ hi lo : Felt,
      0 < hi.val ∧ lo.val < 2^128 ∧ hi.val * 2^128 + lo.val = x.val := by
    refine ⟨Felt.ofNat' (x.val / 2^128), Felt.ofNat' (x.val % 2^128), ?_⟩
    have hq := Nat.lt_of_le_of_lt (Nat.div_le_self x.val (2^128)) x.isLt
    have hl := Nat.mod_lt x.val (by decide : 0 < 2^128)
    rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (Nat.lt_trans hl hp)]
    exact ⟨Nat.div_pos (Nat.le_of_not_lt small) (by decide), hl, by rw [Nat.mul_comm, Nat.div_add_mod]⟩
  have hx := x.isLt
  have big := two_pow_251_lt_PRIME
  have cap : hi.val ≤ top128 ∧ (hi.val = top128 → lo.val = 0) := by
    simp only [top128, PRIME_eq] at hx ⊢
    omega
  have hiBound := Nat.lt_of_le_of_lt cap.1 (by decide : top128 < 2^128)
  have nz : hi ≠ 0 := fun z => (Nat.ne_of_gt large) (congrArg Fin.val z)
  have reconstruct : hi * Felt.ofInt (2^128) + lo = x := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_mul, show (Felt.ofInt (2^128)).val = 2^128 from rfl,
      Nat.mod_eq_of_lt (by omega : hi.val * 2^128 < PRIME), eq, Nat.mod_eq_of_lt hx]
  generalize ht : hi + Felt.ofInt (-(top128 : Int)) = t
  have test : t = 0 ↔ hi.val = top128 := by
    rw [← ht, Fin.ext_iff, Felt.val_add,
      show (Felt.ofInt (-(top128 : Int))).val = PRIME - top128 by decide,
      show (0 : Felt).val = 0 from rfl]
    simp only [top128, PRIME_eq] at cap ⊢
    omega
  -- The third checked cell shows on either arm that the limbs stay below the prime.
  obtain ⟨u, hu, zeroArm, nonzeroArm⟩ : ∃ u : Felt, u.val < 2^128 ∧
      (t = 0 → lo + Felt.ofInt (2^128 - 1) = u) ∧
      (t ≠ 0 → hi + Felt.ofInt (2^128 - (top128 : Int)) = u) := by
    by_cases z : t = 0
    · refine ⟨_, ?_, fun _ => rfl, fun ne => (ne z).elim⟩
      have := cap.2 (test.mp z)
      have hl : (Felt.ofInt (2^128 - 1)).val = 2^128 - 1 := by decide
      rw [Felt.val_add_of_lt (by omega)]
      omega
    · refine ⟨_, ?_, fun eq => (z eq).elim, fun _ => rfl⟩
      have lt := Nat.lt_of_le_of_ne cap.1 (mt test.mpr z)
      have hh : (Felt.ofInt (2^128 - (top128 : Int))).val = 2^128 - top128 := by decide
      simp only [top128] at lt hh ⊢
      rw [Felt.val_add_of_lt (by omega)]
      omega
  -- The indicator is zero. Cells 71 and 72 contain the high and low limbs.
  refine Guarded.construct [x, 0, 0, hi * Felt.ofInt (2^128), t, u, hi, lo] [hi, lo, u] valid rfl rfl
    (by simp [hiBound, low, hu]) rfl (.inr ⟨rfl, ⟨checked rfl rfl, checked rfl rfl, ⟨_, rfl, rfl⟩,
      ⟨_, rfl, congrArg some reconstruct⟩, ⟨_, rfl, congrArg some ht⟩, trivial⟩,
      ?_, ⟨checked rfl rfl, trivial⟩, hi, rfl, nz⟩)
  by_cases z : t = 0
  · exact .inl ⟨congrArg some z, ⟨_, rfl, congrArg some (zeroArm z)⟩, trivial⟩
  · exact .inr ⟨t, rfl, z, ⟨_, rfl, congrArg some (nonzeroArm z)⟩, trivial⟩

end HairyCairoSpec.Refine
