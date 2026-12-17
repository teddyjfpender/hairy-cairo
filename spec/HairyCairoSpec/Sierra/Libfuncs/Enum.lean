import HairyCairoSpec.Sierra.Libfunc

/-! # Enum libfuncs

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/enm.rs` (signatures) and
`cairo-lang-sierra-to-casm-2.19.6/src/invocations/enm.rs` (representation). An enum value is
`selector :: inner`, where `inner` has the size of the largest variant and a variant's payload
is the *last* cells of `inner` (zero padding first). For enums with at most two variants the
selector of variant `i` is `i` (`get_variant_selector`); M1 covers exactly that case.

* `enum_init<E, i>`: `(payload) -> (enum)`.
* `enum_match<E>` (two variants): `(enum) -> {fallthrough: (payload₀), target: (payload₁)}`.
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

end HairyCairoSpec.Sierra
