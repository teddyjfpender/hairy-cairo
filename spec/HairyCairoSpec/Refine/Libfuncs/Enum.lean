import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Sierra.Libfuncs.Enum

/-! # Enums with at most two variants

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/enm.rs` (`build_enum_init`,
`build_enum_match_short`). `enum_init` emits no code: the output reference is the selector
immediate, zero padding and the payload. `enum_match` on two variants is one
`jmp rel T if [selector] != 0`; each branch gets the last cells of the inner value.
Enums with more than two variants use a jump table and are not covered.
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

end HairyCairoSpec.Refine
