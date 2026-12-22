import HairyCairoSpec.Refine.Libfuncs.EnumV2
import HairyCairoSpec.Target.DutyChecks

/-! # The local duty of a binary dispatch

HONEST ONLY. The code of `enum_match_v2` with three or more variants reads a hinted flag at each fork and
checks the selector at the leaf. The prover writes the flags of the path to the leaf of its selector.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.EnumTree (Tree Row generate Layout)

/-- Whether a variant has a leaf. -/
def leafOf (k : Nat) : Tree → Bool
  | .leaf j => j == k
  | .fork _ up low => leafOf k up || leafOf k low

/-- The flags on the way to a leaf. A nonzero flag goes to the lower variants. -/
def pathTo (k : Nat) : Tree → List Felt
  | .leaf _ => []
  | .fork _ up low => if leafOf k low then 1 :: pathTo k low else 0 :: pathTo k up

theorem leafOf_generate {k : Nat} : ∀ {count lo : Nat}, lo ≤ k → k < lo + count →
    leafOf k (generate lo count) = true := by
  intro count
  induction count using Nat.strongRecOn with
  | _ count ih =>
    intro lo le lt
    unfold generate
    split
    · simp only [leafOf, beq_iff_eq]; omega
    · simp only [leafOf, Bool.or_eq_true]
      by_cases low : k < lo + count / 2
      · exact .inr (ih _ (by omega) le low)
      · exact .inl (ih _ (by omega) (by omega) (by omega))

theorem pathTo_length (k : Nat) : ∀ t : Tree, (pathTo k t).length ≤ t.size
  | .leaf j => by simp [pathTo]
  | .fork _ up low => by
    have := pathTo_length k up
    have := pathTo_length k low
    simp only [pathTo, Tree.size]
    split <;> simp only [List.length_cons] <;> omega

variable {m : Memory} {s : Registers} {c : Compiled} {ins : List RefExpr}

/-- The honest flags lead to the leaf, and its assertion holds. -/
theorem tree_walk {K : Nat → Nat → Prop} {k n total : Nat} {words : Array Int} {sel : Felt}
    (is : sel = Felt.ofInt (longSelector n k)) : ∀ {t : Tree} {pc d : Nat} {tag : CellRef} {rest : List Instr},
      leafOf k t = true → (∀ q, tag.read m ⟨q, s.ap + d, s.fp⟩ = some sel) →
      (∀ i f, (pathTo k t)[i]? = some f → m (s.ap + d + i) = some f) → pc + t.size + codeSize rest = total →
      t.size < 2 ^ 32 →
      (∀ r ∈ t.rows pc d, (r.k = 0 → r.pc + 2 = total) ∧
        (r.k = k → d + (pathTo k t).length = r.depth → K ((r.target words).pc s.pc total) r.depth)) →
      Walk m s K (t.code n words pc tag ++ rest) 0 pc d := by
  intro t
  induction t with
  | leaf j =>
    intro pc d tag rest has read _ size _ exits
    simp only [leafOf, beq_iff_eq] at has
    subst has
    obtain ⟨last, go⟩ := exits ⟨j, pc, d⟩ (by simp [Tree.rows])
    have go := go rfl rfl
    simp only [Tree.code, List.cons_append]
    refine ⟨⟨sel, read _, congrArg some is.symm⟩, ?_⟩
    simp only [Tree.size] at size
    split
    · rename_i z
      have := last z
      simp only [z, ite_true] at size
      simp only at this
      cases rest with
      | cons i is => have := i.size_pos; rw [codeSize_cons] at size; omega
      | nil =>
        simp only [Row.target, z, ite_true, Exit.pc] at go
        rw [← this] at go
        exact go
    · rename_i z
      simp only [Row.target, z, ite_false, Exit.pc] at go
      exact .inl go
  | fork j up low upper lower =>
    intro pc d tag rest has read flags size small exits
    simp only [Tree.size] at size small
    have moved : ∀ q, (tag.shift 1).read m ⟨q, s.ap + (d + 1), s.fp⟩ = some sel := fun q =>
      (CellRef.read_shift (s := ⟨q, s.ap + d, s.fp⟩) (t := ⟨q, s.ap + (d + 1), s.fp⟩) (by simp only; omega) rfl _).trans (read q)
    simp only [Tree.rows, List.mem_append] at exits
    simp only [leafOf, Bool.or_eq_true] at has
    simp only [Tree.code, List.cons_append, List.append_assoc]
    by_cases l : leafOf k low = true
    · simp only [pathTo, l, ite_true] at flags exits
      refine ⟨1, by rw [read_tmp]; exact flags 0 _ rfl, fun z => absurd z (by decide), fun _ => .inr ⟨⟨by omega, by omega⟩, ?_⟩⟩
      refine Walk.skip (by rw [Tree.code_size]; omega) ?_
      rw [Tree.code_size, show ((2 + up.size : Nat) : Int).toNat - 2 - up.size = 0 by omega]
      refine lower (d := d + 1) l moved (fun i f h => ?_) (by omega) (by omega) fun r hr => ?_
      · rw [show s.ap + (d + 1) + i = s.ap + d + (i + 1) by omega]; exact flags (i + 1) f h
      · obtain ⟨last, go⟩ := exits r (.inl hr)
        exact ⟨last, fun e h => go e (by simp only [List.length_cons]; omega)⟩
    · simp only [pathTo, l, Bool.false_eq_true, ite_false] at flags exits
      refine ⟨0, by rw [read_tmp]; exact flags 0 _ rfl, fun _ => ?_, fun z => absurd rfl z⟩
      refine upper (d := d + 1) (has.resolve_right l) moved (fun i f h => ?_) (by rw [size_append, Tree.code_size]; omega) (by omega)
        fun r hr => ?_
      · rw [show s.ap + (d + 1) + i = s.ap + d + (i + 1) by omega]; exact flags (i + 1) f h
      · obtain ⟨last, go⟩ := exits r (.inr hr)
        exact ⟨last, fun e h => go e (by simp only [List.length_cons]; omega)⟩

/-- The flags for the selector in the first cell. -/
def treeAdvice (n : Nat) (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [sel :: _] =>
    match (List.range n).find? fun k => sel == Felt.ofInt (longSelector n k) with
    | some k => { stack := pathTo k (generate 0 n) }
    | none => {}
  | _ => {}

theorem enumTree_serves {sizes : List Nat} {words : Array Int} (h : enumTreeImpl false sizes words ins = some c) :
    Serves c (enumMatchN (sizes.foldl max 0) sizes).pre ins (treeAdvice sizes.length) NoClaim := by
  unfold enumTreeImpl at h
  split at h
  case h_2 => contradiction
  case h_3 => cases h
  rename_i tag inner _
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i ok
  cases h
  obtain ⟨-, valid⟩ := ok
  have size := (EnumTree.direct sizes words tag inner).compile_size
  have found : ∀ sel iv, (∃ k, k < sizes.length ∧ sel = Felt.ofInt (longSelector sizes.length k)) →
      ∃ k, k < sizes.length ∧ sel = Felt.ofInt (longSelector sizes.length k) ∧
        ∀ ap, treeAdvice sizes.length [sel :: iv] ap = { stack := pathTo k (generate 0 sizes.length) } := by
    rintro sel iv ⟨k, lt, eq⟩
    cases hf : (List.range sizes.length).find? fun k => sel == Felt.ofInt (longSelector sizes.length k) with
    | none => simpa [eq] using List.find?_eq_none.mp hf k (List.mem_range.mpr lt)
    | some j => exact ⟨j, List.mem_range.mp (List.mem_of_find?_eq_some hf), by simpa using List.find?_some hf,
        fun _ => by simp only [treeAdvice, hf]⟩
  constructor
  · rintro _ ap ⟨sel, iv, rfl, -, ex⟩ _ _
    obtain ⟨k, -, -, eq⟩ := found sel iv ex
    rw [eq]
    refine Advice.fits_stack ?_ ap
    rw [size]
    exact Nat.le_trans (pathTo_length k _) (Nat.le_add_left _ _)
  · rintro m s _ cur hev ⟨sel, iv, rfl, -, ex⟩ _ _ _ _ w
    obtain ⟨k, lt, is, eq⟩ := found sel iv ex
    rw [eq] at w ⊢
    obtain ⟨read, rest⟩ : tag.read m s = some sel ∧ inner.mapM (CellExpr.eval m s) = some iv := by
      simp only [refs_cons, RefExpr.eval, List.mapM_cons, CellExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, List.cons.injEq] at hev
      obtain ⟨⟨_, h₁, _, h₂, rfl, rfl⟩, -⟩ := hev
      exact ⟨h₁, h₂⟩
    simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
    obtain ⟨⟨⟨small, -⟩, -⟩, rows⟩ := valid
    rw [size] at small
    have main := tree_walk (m := m) (s := s) (n := sizes.length) (words := words) (total := (EnumTree.direct sizes words tag inner).compile.size)
      (K := Leaves (EnumTree.direct sizes words tag inner).compile m s { stack := pathTo k (generate 0 sizes.length) } cur
        (NoClaim [sel :: iv])) is (t := generate 0 sizes.length) (pc := 0) (d := 0) (tag := tag) (rest := [])
      (leafOf_generate (Nat.zero_le _) (by omega)) (fun _ => read) (fun i f h => w.stack i f h)
      (by rw [size]; exact congrArg (0 + ·) rfl) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small) fun r hr => ?_
    · rw [List.append_nil] at main
      exact main
    · obtain ⟨-, index, last⟩ := rows r hr
      refine ⟨last, fun e len => ⟨r.k, (EnumTree.direct sizes words tag inner).branch r,
        [iv.drop (sizes.foldl max 0 - sizes.getD r.k 0)], ?_, rfl, rfl, ?_, ?_,
        by simp [Layout.compile], by simp, trivial⟩⟩
      · simpa [Layout.compile] using congrArg (Option.map (EnumTree.direct sizes words tag inner).branch) index
      · rw [← len]; exact Nat.le_add_left _ _
      · refine (evalRefs_shift (s := s) (t := ⟨_, s.ap + r.depth, s.fp⟩) rfl rfl _).trans ?_
        simp [EnumTree.direct, evalRefs, RefExpr.eval, mapM_drop _ rest]

end HairyCairoSpec.Target
