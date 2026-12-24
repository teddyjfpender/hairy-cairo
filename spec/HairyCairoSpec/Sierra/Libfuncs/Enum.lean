import HairyCairoSpec.Sierra.Libfunc

/-! # Enum libfuncs

Upstream: `cairo-lang-sierra-2.22.0/src/extensions/modules/enm.rs` (signatures) and
`cairo-lang-sierra-to-casm-2.22.0/src/invocations/enm.rs` (representation). An enum value is
`selector :: inner`, where `inner` has the size of the largest variant and a variant's payload
is the *last* cells of `inner` (zero padding first). For enums with at most two variants the
selector of variant `i` is `i` (`get_variant_selector`). With `n > 2` variants the selector of
variant `k` is the relative jump `2 (n - k) - 1` into `enum_match`'s jump table (`longSelector`).

* `enum_init<E, i>`: `(payload) -> (enum)`.
* `enum_match<E>` (two variants): `(enum) -> {fallthrough: (payload₀), target: (payload₁)}`.
* `enum_match<E>` (`n > 2` variants): branch `k` takes variant `k`'s payload (`enumMatchN`).
-/

namespace HairyCairoSpec.Sierra

/-- `enum_init<E, i>` with `selector` and `padding` zero cells before the payload. -/
def enumInit (selector : Int) (padding : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ v, ins = [v]
  rel b ins outs := b = 0 ∧ ∃ v, ins = [v] ∧
    outs = [Felt.ofInt selector :: (List.replicate padding 0 ++ v)]

/-- `enum_match<E>` for a two-variant enum whose inner value has `innerLen` cells and whose
variants have `size₀` and `size₁` cells. -/
def enumMatch2 (innerLen size₀ size₁ : Nat) : LibfuncSem where
  branches := 2
  pre ins := ∃ sel inner, ins = [sel :: inner] ∧ inner.length = innerLen ∧ (sel = 0 ∨ sel = 1)
  rel b ins outs := ∃ sel inner, ins = [sel :: inner] ∧
    ((b = 0 ∧ sel = 0 ∧ outs = [inner.drop (innerLen - size₀)]) ∨
     (b = 1 ∧ sel = 1 ∧ outs = [inner.drop (innerLen - size₁)]))

/-- The selector of variant `k` of an enum with `n > 2` variants (`get_variant_selector`). -/
def longSelector (n k : Nat) : Int := 2 * ((n : Int) - k) - 1

/-- `enum_match<E>` for an enum with `sizes.length > 2` variants of these sizes, whose inner value
has `innerLen` cells: branch `k` is taken exactly on selector `longSelector n k` and outputs the
last `sizes[k]` cells of the inner value. -/
def enumMatchN (innerLen : Nat) (sizes : List Nat) : LibfuncSem where
  branches := sizes.length
  pre ins := ∃ sel inner, ins = [sel :: inner] ∧ inner.length = innerLen ∧
    ∃ k, k < sizes.length ∧ sel = Felt.ofInt (longSelector sizes.length k)
  rel b ins outs := ∃ sel inner, ins = [sel :: inner] ∧ b < sizes.length ∧
    sel = Felt.ofInt (longSelector sizes.length b) ∧
    outs = [inner.drop (innerLen - sizes.getD b 0)]

theorem enumInit_det (selector : Int) (padding : Nat) :
    (enumInit selector padding).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, v, rfl, rfl⟩ ⟨rfl, v', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h; subst h; exact ⟨rfl, rfl⟩

theorem enumMatch2_det (innerLen size₀ size₁ : Nat) :
    (enumMatch2 innerLen size₀ size₁).Deterministic := by
  rintro ins b b' outs outs' - ⟨sel, inner, rfl, h⟩ ⟨sel', inner', h', h''⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h'' with ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, rfl⟩ <;> simp_all [PRIME_eq]

theorem enumMatchN_det (innerLen : Nat) (sizes : List Nat) (hn : sizes.length < 2 ^ 32) :
    (enumMatchN innerLen sizes).Deterministic := by
  rintro ins b b' outs outs' - ⟨sel, inner, rfl, hb, hs, rfl⟩ ⟨sel', inner', h', hb', hs', rfl⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hv := congrArg Fin.val (hs.symm.trans hs')
  unfold longSelector at hv
  rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega),
    Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at hv
  have : b = b' := by omega
  subst this; exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
