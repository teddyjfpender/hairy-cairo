import HairyCairoSpec.Refine.Follow
import HairyCairoSpec.Sierra.Libfuncs.Enum

/-! # Enums with at most two variants

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/enm.rs` (`build_enum_init`,
`build_enum_match_short`). `enum_init` emits no code: the output reference is the selector
immediate, zero padding and the payload. `enum_match` on two variants is one
`jmp rel T if [selector] != 0`; each branch gets the last cells of the inner value.
With `n > 2` variants `enum_match` is `build_enum_match_long`: `jmp rel [selector]` and then a
jump table of `n - 1` entries `jmp rel T` for branches `n - 1, …, 1`; the selector of variant `k`
(`longSelector`) lands on branch `k`'s entry, or for `k = 0` just past the table.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- `mapM` commutes with `drop`. -/
theorem mapM_drop {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {vs : List β} (k : Nat), l.mapM f = some vs →
      (l.drop k).mapM f = some (vs.drop k)
  | [], vs, k, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | a :: l, vs, k, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, rfl⟩ := h
    cases k with
    | zero => simp [List.mapM_cons, hw, hws]
    | succ k => simpa using mapM_drop k hws

/-- `mapM` over an append. -/
theorem mapM_append' {α β : Type} {f : α → Option β} :
    ∀ {l₁ l₂ : List α} {v₁ v₂ : List β}, l₁.mapM f = some v₁ → l₂.mapM f = some v₂ →
      (l₁ ++ l₂).mapM f = some (v₁ ++ v₂)
  | [], _, v₁, _, h₁, h₂ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h₁; subst h₁; simpa using h₂
  | a :: l, _, v₁, _, h₁, h₂ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁
    obtain ⟨w, hw, ws, hws, rfl⟩ := h₁
    simp [List.mapM_cons, hw, mapM_append' hws h₂]

/-- The padding cells evaluate to zeros. -/
theorem mapM_zeros (mem : Memory) (s : Registers) (n : Nat) :
    (List.replicate n (CellExpr.imm 0)).mapM (CellExpr.eval mem s) = some (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.mapM_cons, ih, CellExpr.eval]
    rfl

/-- `enum_init`: no code; the output is `selector :: zeros ++ payload`. -/
def enumInitImpl (selector : Int) (padding : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => some ⟨[], [⟨.fallthrough, 0, 0,
      [.imm selector :: (List.replicate padding (.imm 0) ++ r)]⟩], 0, none⟩
  | _ => none

theorem enumInitImpl_sound {selector : Int} {padding : Nat} {ins : List RefExpr} {c : Compiled}
    (h : enumInitImpl selector padding ins = some c) :
    c.Implements (enumInit selector padding) ins := by
  unfold enumInitImpl at h
  split at h
  · rename_i r
    cases h
    apply implements_of_noCode
    intro mem s vals hvals _
    obtain ⟨v, vs', hv, hvs', rfl⟩ := evalRefs_cons.mp hvals
    cases hvs'
    simp only [List.reverse_nil]
    refine ⟨[Felt.ofInt selector :: (List.replicate padding 0 ++ v)], ?_, rfl, v, rfl, rfl⟩
    have happ := mapM_append' (mapM_zeros mem s padding) hv
    simp only [evalRefs, List.mapM_cons, List.mapM_nil, RefExpr.eval, CellExpr.eval, happ]
    rfl
  · cases h

/-- The selector and the fields of an unboxed enum. -/
theorem inputEnum {mem : Memory} {s : Registers} {cell : CellRef} {inner : RefExpr} {vs : List Value}
    (h : evalRefs mem s [.deref cell :: inner] = some vs) :
    ∃ x iv, cell.read mem s = some x ∧ inner.eval mem s = some iv ∧ vs = [x :: iv] := by
  obtain ⟨v, _, hv, rest, rfl⟩ := evalRefs_cons.mp h
  cases rest
  simp only [RefExpr.eval, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hv
  obtain ⟨x, hx, iv, hiv, rfl⟩ := hv
  exact ⟨x, iv, hx, hiv, rfl⟩

/-- `enum_match` on a two-variant enum: `jmp rel T if [selector] != 0`. -/
def enumMatch2Impl (innerLen size₀ size₁ : Nat) (T : Int) (ins : List RefExpr) :
    Option Compiled :=
  match ins with
  | [.deref c :: inner] =>
    let i : Instr := ⟨.jnz (.imm T) c, false⟩
    if i.valid ∧ inner.length = innerLen then
      some ⟨[i], [⟨.fallthrough, 0, 1, [inner.drop (innerLen - size₀)]⟩,
        ⟨.jump 0 T, 0, 1, [inner.drop (innerLen - size₁)]⟩], 0, none⟩
    else none
  | _ => none

theorem enumMatch2Impl_sound {innerLen size₀ size₁ : Nat} {T : Int} {ins : List RefExpr}
    {c : Compiled} (h : enumMatch2Impl innerLen size₀ size₁ T ins = some c) :
    c.Implements (enumMatch2 innerLen size₀ size₁) ins := by
  unfold enumMatch2Impl at h
  split at h
  case h_2 => cases h
  rename_i cell inner
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hcond
  obtain ⟨hvalid, -⟩ := hcond
  cases h
  refine Follow.implements (sem := fun _ => _) (by simpa using hvalid) fun mem s vs e => ?_
  obtain ⟨x, iv, hx, hiv, rfl⟩ := inputEnum e.inputs
  obtain ⟨_, _, hpre, -, hsel⟩ := e.typed
  cases hpre
  have hdrop : ∀ k, evalRefs mem s [inner.drop k] = some [iv.drop k] := fun k => by
    simp [evalRefs, RefExpr.eval, mapM_drop k hiv]
  refine .testLeave ?_ ?_ <;> rw [CellRef.back_zero, hx]
  · rintro ⟨⟩
    exact .fall (Compiled.leaves_unmoved 0 rfl rfl ⟨_, hdrop _, 0, iv, rfl, .inl ⟨rfl, rfl, rfl⟩⟩)
  · rintro _ ⟨⟩ hx0
    exact Compiled.leaves_unmoved 1 rfl rfl
      ⟨_, hdrop _, x, iv, rfl, .inr ⟨rfl, hsel.resolve_left hx0, rfl⟩⟩

/-- A jump-table entry: `jmp rel T`. -/
def tableJump (T : Int) : Instr := ⟨.jump (.imm T) true, false⟩

theorem tableJump_valid (T : Int) : (tableJump T).valid = true := rfl

theorem tableJump_size (T : Int) : (tableJump T).size = 2 := rfl

theorem codeSize_table (tbl : List Int) : codeSize (tbl.map tableJump) = 2 * tbl.length := by
  induction tbl with
  | nil => rfl
  | cons T tbl ih =>
    simp only [List.map_cons, codeSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, tableJump_size]; omega

/-- A jump by the selector of variant `k` over a table that starts right behind it. -/
theorem Follow.table {mem : Memory} {s : Registers} {post : Exit → Nat → Nat → Prop} {cell : CellRef}
    {tbl : List Int} {count k pc d n : Nat} (len : tbl.length + 1 = count) (hk : k < count)
    (small : pc + 2 * count < 2 ^ 32)
    (sel : (cell.back d).read mem s = some (Felt.ofInt (longSelector count k)))
    (zero : k = 0 → post .fallthrough d (n + 1))
    (other : k ≠ 0 →
      post (.jump (pc + 2 * (count - k) - 1) (tbl.getD (count - 1 - k) 0)) d (n + 2)) :
    Follow mem s post pc d n (⟨.jump (.deref cell) true, false⟩ :: tbl.map tableJump) := by
  have over : codeSize ((tbl.take (count - 1 - k)).map tableJump) = 2 * (count - 1 - k) := by
    rw [codeSize_table, List.length_take, Nat.min_eq_left (by omega)]
  refine .jump ((tbl.take (count - 1 - k)).map tableJump)
    (dest := (tbl.drop (count - 1 - k)).map tableJump)
    (by rw [← List.map_append, List.take_append_drop]) sel ?_ ?_ ?_
  · rw [over]
    change _ = (1 : Int) + _
    unfold longSelector
    omega
  · rw [over]
    change pc + 1 + _ < _
    omega
  · by_cases z : k = 0
    · rw [List.drop_eq_nil_of_le (by omega)]
      exact .fall (zero z)
    · have i : count - 1 - k < tbl.length := by omega
      have done := other z
      rw [List.drop_eq_getElem_cons i, over]
      rw [show tbl.getD (count - 1 - k) 0 = tbl[count - 1 - k] by simp [List.getD, i],
        show pc + 2 * (count - k) - 1 = pc + 1 + 2 * (count - 1 - k) by omega] at done
      exact .leave done

/-- Branch `k` of a long `enum_match`: `k = 0` falls through past the table, `k > 0` leaves by
table entry `n - 1 - k`, at offset `2 (n - k) - 1`. -/
def longBranch (innerLen : Nat) (sizes : List Nat) (tbl : List Int) (inner : RefExpr) (k : Nat) :
    BranchImpl :=
  if k = 0 then ⟨.fallthrough, 0, 1, [inner.drop (innerLen - sizes.getD 0 0)]⟩
  else ⟨.jump (2 * (sizes.length - k) - 1) (tbl.getD (sizes.length - 1 - k) 0), 0, 2,
    [inner.drop (innerLen - sizes.getD k 0)]⟩

/-- `enum_match` on an enum with `n = sizes.length > 2` variants; `tbl` holds the table's jump
offsets in code order (branch `n - 1` first). -/
def enumMatchNImpl (innerLen : Nat) (sizes : List Nat) (tbl : List Int) (ins : List RefExpr) :
    Option Compiled :=
  match ins with
  | [.deref c :: inner] =>
    let i : Instr := ⟨.jump (.deref c) true, false⟩
    if i.valid ∧ inner.length = innerLen ∧ tbl.length + 1 = sizes.length ∧ 2 < sizes.length ∧
        sizes.length < 2 ^ 30 then
      some ⟨i :: tbl.map tableJump,
        (List.range sizes.length).map (longBranch innerLen sizes tbl inner), 0, none⟩
    else none
  | _ => none

theorem enumMatchNImpl_sound {innerLen : Nat} {sizes : List Nat} {tbl : List Int}
    {ins : List RefExpr} {c : Compiled} (h : enumMatchNImpl innerLen sizes tbl ins = some c) :
    c.Implements (enumMatchN innerLen sizes) ins := by
  unfold enumMatchNImpl at h
  split at h
  case h_2 => cases h
  rename_i cell inner
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hcond
  obtain ⟨hvalid, -, htl, hn2, hnb⟩ := hcond
  cases h
  refine Follow.implements (sem := fun _ => _) ?_ fun mem s vs e => ?_
  · simp only [List.all_cons, hvalid, Bool.true_and, List.all_map]
    exact List.all_eq_true.mpr fun T _ => tableJump_valid T
  obtain ⟨x, iv, hx, hiv, rfl⟩ := inputEnum e.inputs
  obtain ⟨_, _, hpre, -, k, hk, hsel⟩ := e.typed
  cases hpre
  have row : ((List.range sizes.length).map (longBranch innerLen sizes tbl inner))[k]? =
      some (longBranch innerLen sizes tbl inner k) := by simp [hk]
  have result : Result mem s (enumMatchN innerLen sizes) k [x :: iv]
      [inner.drop (innerLen - sizes.getD k 0)] :=
    ⟨[iv.drop _], by simp [evalRefs, RefExpr.eval, mapM_drop _ hiv], x, iv, rfl, hk, hsel, rfl⟩
  refine Follow.table htl hk (by omega) (by rw [CellRef.back_zero, hx, hsel]) (fun z => ?_) (fun z => ?_)
  · subst z
    exact Compiled.leaves_unmoved 0 row rfl result
  · refine Compiled.leaves_unmoved (steps := 2) k (row.trans ?_) rfl result
    simp only [longBranch, z, ↓reduceIte, Nat.zero_add]

end HairyCairoSpec.Refine
