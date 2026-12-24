import HairyCairoSpec.Refine.Exec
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
  intro mem s u n vals hs hrun hout
  have hsz : Instr.size ⟨.jnz (.imm T) cell, false⟩ = 2 := rfl
  have hsz' : ∀ brs, Compiled.size ⟨[⟨.jnz (.imm T) cell, false⟩], brs, 0, none⟩ = 2 := by
    intro _; simp [Compiled.size, codeSize, hsz]
  simp only [hsz'] at hrun hout ⊢
  have hin : InRange s.pc 2 s.pc := by simp [InRange]
  have hl := (loaded_cons.mp hs.loaded).1
  obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout hvalid hl
  obtain ⟨x, hx, hz, hnz, hap, hfp⟩ := hsem
  have hap' : t.ap = s.ap := by simpa [incApBy] using hap
  obtain ⟨v, vs', hv, hvs', rfl⟩ := evalRefs_cons.mp hs.inputs
  cases hvs'
  simp only [RefExpr.eval, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hv
  obtain ⟨x', hx', iv, hiv, rfl⟩ := hv
  simp only [CellExpr.eval, hx, Option.some.injEq] at hx'
  subst hx'
  obtain ⟨sel, inner', hpre, -, hsel⟩ := hs.typed
  simp only [List.reverse_nil, List.cons.injEq, and_true] at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  have hdrop : ∀ k, evalRefs mem t [inner.drop k] = some [iv.drop k] := by
    intro k
    rw [evalRefs_congr hap' hfp]
    simp [evalRefs, RefExpr.eval, mapM_drop k hiv]
  by_cases hx0 : x = 0
  · have hpc := hz hx0
    have hex : ¬ InRange s.pc 2 t.pc := by simp [InRange, hpc, hsz]
    obtain ⟨rfl, rfl⟩ := hrest.stop hex
    exact ⟨0, _, _, rfl, by simp only [Exit.pc]; rw [hpc, hsz, hsz'], by simp [hap'], hfp, rfl, hdrop _, x, iv,
      rfl, Or.inl ⟨rfl, hx0, rfl⟩⟩
  · obtain ⟨jv, hjv, hpc⟩ := hnz hx0
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv; subst hjv
    have hex := hs.exitsOutside ⟨.jump 0 T, 0, 1, [inner.drop (innerLen - size₁)]⟩ (by simp)
    simp only [hsz'] at hex
    have htpc : t.pc = Exit.pc s.pc 2 (.jump 0 T) := by rw [hpc]; simp [Exit.pc]
    obtain ⟨rfl, rfl⟩ := hrest.stop (htpc ▸ hex)
    have hx1 : x = 1 := hsel.resolve_left hx0
    exact ⟨1, _, _, rfl, htpc, by simp [hap'], hfp, rfl, hdrop _, x, iv, rfl,
      Or.inr ⟨rfl, hx1, rfl⟩⟩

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

/-- Entry `i` of a loaded jump table is loaded `2 i` words in. -/
theorem loaded_table {mem : Memory} :
    ∀ {pc : Nat} {tbl : List Int} {i : Nat} (hi : i < tbl.length),
      Loaded mem pc (wordsOf (tbl.map tableJump)) → Loaded mem (pc + 2 * i) (tableJump tbl[i]).words
  | pc, T :: tbl, 0, _, h => by simpa using (loaded_cons.mp h).1
  | pc, T :: tbl, i + 1, hi, h => by
    have h' := (loaded_cons.mp h).2
    rw [tableJump_size] at h'
    have := loaded_table (pc := pc + 2) (tbl := tbl) (i := i) (by simpa using hi) h'
    simpa [show pc + 2 + 2 * i = pc + 2 * (i + 1) by omega] using this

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
  intro mem s u m vals hs hrun hout
  have hsz0 : Instr.size ⟨.jump (.deref cell) true, false⟩ = 1 := rfl
  have hsize : Compiled.size ⟨⟨.jump (.deref cell) true, false⟩ :: tbl.map tableJump,
      (List.range sizes.length).map (longBranch innerLen sizes tbl inner), 0, none⟩ =
      2 * sizes.length - 1 := by
    simp only [Compiled.size, codeSize, List.map_cons, List.sum_cons]
    have := codeSize_table tbl
    simp only [codeSize] at this
    rw [this, hsz0]; omega
  simp only [hsize] at hrun hout ⊢
  have hin : InRange s.pc (2 * sizes.length - 1) s.pc := by simp only [InRange]; omega
  have hl := loaded_cons.mp hs.loaded
  obtain ⟨t, m', rfl, hsem, hrest⟩ := hrun.stepAt hin hout hvalid hl.1
  obtain ⟨v, hv, hpc, hap, hfp⟩ := hsem
  have hap' : t.ap = s.ap := by simpa [incApBy] using hap
  obtain ⟨w, ws, hw, hws, rfl⟩ := evalRefs_cons.mp hs.inputs
  cases hws
  simp only [RefExpr.eval, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hw
  obtain ⟨x, hx, iv, hiv, rfl⟩ := hw
  simp only [CellExpr.eval] at hx
  simp only [DerefOrImm.eval, hx, Option.some.injEq] at hv
  subst hv
  obtain ⟨sel, inner', hpre, -, k, hk, hsel⟩ := hs.typed
  simp only [List.reverse_nil, List.cons.injEq, and_true] at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  have hpcb : s.pc < 2 ^ 65 := by have := hs.pcBound; omega
  have hjump : t.pc = s.pc + (2 * (sizes.length - k) - 1) := by
    rw [hpc]; simp only [jumpTarget, ite_true]
    rw [hsel, relJump_small hpcb (by unfold longSelector; omega) (by unfold longSelector; omega)]
    unfold longSelector; omega
  have hdrop : ∀ j, evalRefs mem t [inner.drop j] = some [iv.drop j] := by
    intro j
    rw [evalRefs_congr hap' hfp]
    simp [evalRefs, RefExpr.eval, mapM_drop j hiv]
  have hbr : ∀ j, j < sizes.length →
      ((List.range sizes.length).map (longBranch innerLen sizes tbl inner))[j]? =
        some (longBranch innerLen sizes tbl inner j) := by
    intro j hj; simp [hj]
  by_cases hk0 : k = 0
  · subst hk0
    have hex : ¬ InRange s.pc (2 * sizes.length - 1) t.pc := by simp only [InRange]; omega
    obtain ⟨rfl, rfl⟩ := hrest.stop hex
    refine ⟨0, _, _, hbr 0 (by omega), ?_, by simp [longBranch, hap'], by simp [hfp],
      by simp [longBranch]; rfl, ?_, x, iv, rfl, by omega, hsel, rfl⟩
    · simp only [longBranch, ↓reduceIte, Exit.pc]; omega
    · simp only [longBranch, ↓reduceIte]; exact hdrop _
  · -- The selector lands on table entry `n - 1 - k`.
    have hi : sizes.length - 1 - k < tbl.length := by omega
    have hin2 : InRange s.pc (2 * sizes.length - 1) t.pc := by simp only [InRange]; omega
    have hl2 := loaded_table hi hl.2
    rw [hsz0, show s.pc + 1 + 2 * (sizes.length - 1 - k) = t.pc by omega] at hl2
    obtain ⟨t2, m2, rfl, hsem2, hrest2⟩ := hrest.stepAt hin2 hout (tableJump_valid _) hl2
    obtain ⟨v2, hv2, hpc2, hap2, hfp2⟩ := hsem2
    simp only [DerefOrImm.eval, Option.some.injEq] at hv2
    subst hv2
    have hap2' : t2.ap = s.ap := by simpa [incApBy, tableJump, hap'] using hap2
    have hfp2' : t2.fp = s.fp := by simpa [tableJump, hfp] using hfp2
    have hget : tbl.getD (sizes.length - 1 - k) 0 = tbl[sizes.length - 1 - k] := by
      simp [List.getD, hi]
    have htpc : t2.pc = Exit.pc s.pc (2 * sizes.length - 1) (longBranch innerLen sizes tbl inner k).exit := by
      rw [hpc2]; simp only [jumpTarget, ite_true]; rw [hjump]
      simp only [longBranch, hk0, ↓reduceIte, Exit.pc, hget]
    have hex := hs.exitsOutside (longBranch innerLen sizes tbl inner k)
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    simp only [hsize] at hex
    obtain ⟨rfl, rfl⟩ := hrest2.stop (htpc ▸ hex)
    refine ⟨k, _, _, hbr k hk, by rw [hsize]; exact htpc, by simp [longBranch, hk0, hap2'],
      by simp [hfp2'], by simp [longBranch, hk0]; rfl, ?_, x, iv, rfl, hk, hsel, rfl⟩
    simp only [longBranch, hk0, ↓reduceIte]
    rw [evalRefs_congr hap2' hfp2']
    simp [evalRefs, RefExpr.eval, mapM_drop _ hiv]

end HairyCairoSpec.Refine
