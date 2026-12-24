import HairyCairoSpec.Sierra.Libfunc
import HairyCairoSpec.Sierra.Libfuncs.Signed

/-! # Division, wide multiplication and downcasts

Upstream: `cairo-lang-sierra-2.22.0/src/extensions/modules/felt252.rs` (`felt252_div`),
`int/unsigned.rs` (`uN_wide_mul`) and `casts.rs` (`downcast`).

* `felt252_div(a, b: NonZero<felt252>) -> (a / b)`. Stated as a relation: the result `r`
  satisfies `r * b = a`. CairoPrime.div_iff identifies that equation with the unique
  quotient computed by Felt.div? for every nonzero denominator.
* `uN_wide_mul(a, b) -> (a * b)` for `N ≤ 64`: the product as an integer (it fits in a cell).
* `downcast<From, To>` for ranges `[0, F)` and `[0, T)`: branch 0 with the value when it is
  below `T`, branch 1 (failure) otherwise; both consume one range-check cell. Only the form
  upstream lowers with a single upper-side check (`add_directional_downcast::<true>`) is
  specified. For a zero-based source the target may also include negatives.
-/

namespace HairyCairoSpec.Sierra

/-- `felt252_div`: `(a, b) -> (r)` with `r * b = a`, `b ≠ 0` by its type. -/
def felt252Div : LibfuncSem where
  branches := 1
  pre ins := ∃ a b, ins = [[a], [b]] ∧ b ≠ 0
  rel br ins outs := br = 0 ∧ ∃ a b r, ins = [[a], [b]] ∧ outs = [[r]] ∧ r * b = a

/-- `uN_wide_mul` with `limit = 2^N`: the integer product. -/
def uintWideMul (limit : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ a b, ins = [[a], [b]] ∧ a.val < limit ∧ b.val < limit
  rel br ins outs := br = 0 ∧ ∃ a b c, ins = [[a], [b]] ∧ outs = [[c]] ∧ c.val = a.val * b.val

theorem uintWideMul_det (limit : Nat) : (uintWideMul limit).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, x, y, c, rfl, rfl, hc⟩ ⟨rfl, x', y', c', h, rfl, hc'⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  have : c = c' := Fin.ext (by rw [hc, hc'])
  subst this; exact ⟨rfl, rfl⟩

/-- `downcast` from `[0, F)` to `[0, T)`. -/
def downcast (F T : Nat) : LibfuncSem where
  branches := 2
  pre ins := ∃ rc x, ins = [[rc], [x]] ∧ x.val < F
  rel br ins outs := ∃ rc x, ins = [[rc], [x]] ∧
    ((br = 0 ∧ x.val < T ∧ outs = [[rc + 1], [x]]) ∨ (br = 1 ∧ T ≤ x.val ∧ outs = [[rc + 1]]))

theorem downcast_det (F T : Nat) : (downcast F T).Deterministic := by
  rintro ins b b' outs outs' - ⟨rc, x, rfl, h⟩ ⟨rc', x', h', h''⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rcases h with ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, rfl⟩ <;>
    rcases h'' with ⟨rfl, h2, rfl⟩ | ⟨rfl, h2, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

/-- A nonnegative source cannot fail at a nonpositive lower bound.
The ordinary unsigned cast proves the full signed target test here. -/
theorem downcast_signed {F T : Nat} {lo : Int} {p x : Felt} {b : Nat} {ys : List Value}
    (src : x.val < F) (small : F ≤ 2 ^ 128) (lower : lo ≤ 0)
    (h : (downcast F T).rel b [[p], [x]] ys) :
    (b = 0 ∧ lo ≤ asInt x ∧ asInt x < T ∧ ys = [[p + 1], [x]]) ∨
    (b = 1 ∧ (T : Int) ≤ asInt x ∧ ys = [[p + 1]]) := by
  obtain ⟨_, _, eq, h⟩ := h
  cases eq
  have val : asInt x = x.val := ite_eq_left (by omega)
  rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · exact .inl ⟨rfl, by omega, by omega, rfl⟩
  · exact .inr ⟨rfl, by omega, rfl⟩

end HairyCairoSpec.Sierra
