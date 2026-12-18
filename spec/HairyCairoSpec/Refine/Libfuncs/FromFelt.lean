import HairyCairoSpec.Refine.Guarded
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

/-- The u128s_from_felt252 implementation. -/
def uint128sFromFeltImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    (split128 rc k a).build T (some (rc, k)) 3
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
  · intro checks
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 1], [x]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inl ⟨rfl, rfl, check_bound e hp checks.1 hx⟩⟩
    simp [split128, evalRefs, eval_advance _ _ hp]
    simp [RefExpr.eval, CellExpr.eval, hx]
  · intro pre fork post nz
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

end HairyCairoSpec.Refine
