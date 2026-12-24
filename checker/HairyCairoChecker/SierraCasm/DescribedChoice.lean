import HairyCairoChecker.SierraCasm.DescribedShapes

/-! # The goals speak about the implementations that the checker uses

`Chosen` repeats the choice of `Sierra.implFor` without a program. This file proves that
it leaves nothing out: whatever the checker chooses for a declaration is `Chosen` at the
sizes and values of that declaration, so a proved goal covers it.
-/

namespace HairyCairoChecker.V1.Described

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- The sizes that a goal is stated at: of the variants or members of the type that the
operation takes apart, and otherwise of the type arguments. -/
def argSizes (p : Sierra) (d : Decl) : Family → List Nat
  | .enumInit | .enumMatch | .boxedEnum | .indexEnum =>
    ((d.args.head? >>= typeArg) >>= p.enumVariants).getD []
  | .enumMatchV2 => ((p.matchV2Sizes d).map (·.2)).getD []
  | .structDeconstruct _ => (do
    let sd ← p.types.lookup (← d.args.head? >>= typeArg)
    (sd.args.drop 1).mapM fun a => typeArg a >>= p.typeSize).getD []
  | _ => d.args.filterMap fun a => typeArg a >>= p.typeSize

/-- The integer arguments. An enum constructor has its index after the type. -/
def argValues (d : Decl) : Family → List Int
  | .enumInit => ((d.args[1]? >>= valueArg).map ([·])).getD []
  | _ => d.args.filterMap valueArg

/-- Families that have no goal, or whose goal is open because the meaning depends on the
ranges of the type arguments. -/
def ranged : Family → Bool
  | .constAsImmediate | .downcast | .trim _ | .boundedDiv | .constrainInt => true
  | _ => false

theorem filterMap_of {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → xs.filterMap f = ys
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, zs, hz, rfl⟩ := h
    rw [List.filterMap_cons_some hy, filterMap_of hz]

theorem mapM_single {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (h : xs.mapM f = some [y]) : ∃ x, xs = [x] ∧ f x = some y := by
  match xs, h with
  | [], h => cases h
  | [x], h =>
    refine ⟨x, rfl, ?_⟩
    simpa [List.mapM_cons, Option.bind_eq_some_iff] using h
  | _ :: _ :: _, h =>
    have := filterMap_of h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, _, ⟨_, _, _, _, rfl⟩, h⟩ := h
    simp at h

theorem passed {c : Prop} [Decidable c] {u : Unit}
    (h : (if c then some () else failure) = some u) : c := by
  split at h
  · assumption
  · cases h

theorem head_size {p : Sierra} {d : Decl} {ty n : Nat} (h : (d.args.head? >>= typeArg) = some ty)
    (hn : p.typeSize ty = some n) :
    ∃ rest, (d.args.filterMap fun a => typeArg a >>= p.typeSize) = n :: rest := by
  obtain ⟨a, ha, ht⟩ := Option.bind_eq_some_iff.mp h
  match h : d.args, ha with
  | b :: rest, ha =>
    cases ha
    exact ⟨_, List.filterMap_cons_some (by rw [ht]; exact hn)⟩

theorem small_sizes {p : Sierra} {d : Decl} {r : Bool × List Nat} (h : p.matchV2Sizes d = some r) :
    r.2.length < 2 ^ 30 := by
  unfold Sierra.matchV2Sizes at h
  simp only [Option.bind_eq_bind, guard] at h
  repeat' first
    | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
    | split at h
  all_goals try contradiction
  all_goals
    cases h
    exact passed (by assumption)

/-- Whatever the checker chooses is covered by the goal at the declaration's own sizes and
values. The two exceptions are the off-chain product verifier and a match on a box. -/
theorem covered {p : Sierra} {d : Decl} {ctx : ImplCtx} {i : Impl} {f : Family}
    (h : p.implFor d ctx = some i) (hf : families.lookup d.generic = some f) (nr : ranged f = false)
    (plain : i ≠ .compactMul) (unboxed : ∀ sizes t, i ≠ .enumV2 true sizes t) :
    Chosen d.generic f (argSizes p d f) (argValues d f) i := by
  unfold Sierra.implFor at h
  simp only [hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  cases f <;> simp only [ranged, Bool.true_eq_false] at nr
  all_goals try (cases h; first | exact rfl | exact ⟨_, rfl⟩)
  all_goals simp only [Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff, guard,
    Option.pure_def] at h
  case feltConst | traceFlag | cheatcodeSelector =>
    obtain ⟨vs, hv, h⟩ := h
    split at h <;> try contradiction
    simp only [argValues, filterMap_of hv]
    first
    | (cases h; rfl)
    | (obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp h; cases e; rfl)
  case enumInit =>
    obtain ⟨ty, hty, v, hv, sizes, hs, _, small, size, at', h⟩ := h
    have ty' : (d.args.head? >>= typeArg) = some ty := Option.bind_eq_some_iff.mpr hty
    have v' : (d.args[1]? >>= valueArg) = some v := Option.bind_eq_some_iff.mpr hv
    have ok := passed small
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [argSizes, argValues, ty', v', Option.bind_eq_bind, Option.bind_some, hs,
      Option.getD_some, Option.map_some]
    exact ⟨size, ok.1, ok.2, at', (Option.some.inj h).symm⟩
  case enumMatch =>
    obtain ⟨ty, hty, sizes, hs, h⟩ := h
    have ty' : (d.args.head? >>= typeArg) = some ty := Option.bind_eq_some_iff.mpr hty
    simp only [argSizes, ty', Option.bind_eq_bind, Option.bind_some, hs, Option.getD_some]
    split at h
    · obtain ⟨_, named, h⟩ := Option.bind_eq_some_iff.mp h
      have ok := passed named
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨ok.1, (Option.some.inj h).symm⟩
    · exact (Option.some.inj h).symm
    · exact (Option.some.inj h).symm
    · obtain ⟨_, small, h⟩ := Option.bind_eq_some_iff.mp h
      have ok := passed small
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      match sizes, ok with
      | a :: b :: c :: rest, ok => exact ⟨ok.2, _, (Option.some.inj h).symm⟩
  case enumMatchV2 =>
    obtain ⟨⟨boxed, sizes⟩, hs, h⟩ := h
    cases h
    cases boxed with
    | true => exact absurd rfl (unboxed _ _)
    | false =>
      simp only [argSizes, hs, Option.map_some, Option.getD_some]
      exact ⟨small_sizes hs, _, rfl⟩
  case structDeconstruct boxed =>
    obtain ⟨ty, hty, sd, hsd, _, _, sizes, hs, h⟩ := h
    have ty' : (d.args.head? >>= typeArg) = some ty := Option.bind_eq_some_iff.mpr hty
    simp only [argSizes, ty', Option.bind_eq_bind, Option.bind_some, hsd, hs, Option.getD_some]
    cases h
    cases boxed <;> rfl
  case allocLocal =>
    obtain ⟨ty, hty, n, hn, h⟩ := h
    obtain ⟨rest, e⟩ := head_size (Option.bind_eq_some_iff.mpr hty) hn
    cases h
    simp only [argSizes, e]
    exact ⟨_, rfl⟩
  case redepositGas | withdrawGas | unspentGas =>
    obtain ⟨k, _, h⟩ := h
    split at h <;> cases h
    · exact ⟨k, .inl rfl⟩
    · exact ⟨k, .inr ⟨_, _, rfl⟩⟩
  case elemSize f =>
    obtain ⟨ty, hty, n, hn, rfl⟩ := h
    obtain ⟨rest, e⟩ := head_size (Option.bind_eq_some_iff.mpr hty) hn
    simp only [argSizes, e]
    rfl
  case qmConst =>
    obtain ⟨vs, hv, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
    have ok := passed ok
    cases h
    simp only [argValues, filterMap_of hv]
    refine ⟨fun v hv => ?_, rfl⟩
    simpa using List.all_eq_true.mp ok v hv
  case feltOpConst op =>
    obtain ⟨vs, hv, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
    have ok := passed ok
    cases h
    simp only [argValues, filterMap_of hv]
    refine ⟨fun e => ?_, rfl⟩
    simpa [e] using ok
  case verifyU32 =>
    obtain ⟨vs, hv, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
    have ok := passed ok
    cases h
    simp only [argValues, filterMap_of hv]
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨ok.1, ok.2, rfl⟩
  case noArgs j =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; exact absurd rfl plain
    · cases h; rfl
  case indexEnum =>
    obtain ⟨ts, ht, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨sizes, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
    have ok := passed ok
    cases h
    obtain ⟨_, args, one⟩ := mapM_single ht
    simp only [argSizes, args, List.head?_cons, Option.bind_eq_bind, Option.bind_some, one, hs,
      Option.getD_some]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at ok
    exact ⟨List.length_pos_iff.mpr ok.1.1, ok.1.2, ok.2, rfl⟩
  case signedOverflow | getBuiltinCosts =>
    obtain ⟨_, _, h⟩ := h
    cases h
    exact ⟨_, rfl⟩
  case withdrawGasAll =>
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    exact ⟨_, _, rfl⟩
  case localBox =>
    obtain ⟨ty, hty, n, hn, _, pos, h⟩ := h
    obtain ⟨rest, e⟩ := head_size (Option.bind_eq_some_iff.mpr hty) hn
    have pos := passed pos
    cases h
    simp only [argSizes, e]
    exact ⟨pos, _, rfl⟩
  case staticBox =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
    cases h
    exact ⟨_, _, _, rfl⟩
  case boxedEnum =>
    obtain ⟨ty, hty, sizes, hs, _, ok, h⟩ := h
    have ty' : (d.args.head? >>= typeArg) = some ty := Option.bind_eq_some_iff.mpr hty
    have ok := passed ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h
    simp only [argSizes, ty', Option.bind_eq_bind, Option.bind_some, hs, Option.getD_some]
    exact ⟨ok.1, ok.2, _, rfl⟩
  case limbCount strict =>
    obtain ⟨vs, hv, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
    have ok := passed ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h
    simp only [argValues, filterMap_of hv]
    exact ⟨ok.1, ok.2, rfl⟩
  case circuit =>
    obtain ⟨_, _, _, _, l, _, h⟩ := h
    split at h <;> try contradiction
    all_goals rename_i name _ _
    all_goals rw [name]
    · cases h; exact ⟨_, rfl⟩
    · cases h; exact rfl
    · cases h; exact ⟨_, rfl⟩
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact ⟨_, _, rfl⟩
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact ⟨_, rfl⟩
  case positiveSize f =>
    obtain ⟨ts, ht, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
    have ok := passed ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h
    obtain ⟨a, args, one⟩ := mapM_single ht
    simp only [argSizes, args, List.filterMap_cons, Option.bind_eq_bind, one, Option.bind_some, hn,
      List.filterMap_nil]
    exact ⟨ok.1, ok.2, rfl⟩
  case unitElem i =>
    obtain ⟨ty, hty, _, ok, h⟩ := h
    have ok := passed ok
    obtain ⟨rest, e⟩ := head_size (Option.bind_eq_some_iff.mpr hty) (beq_iff_eq.mp ok)
    cases h
    simp only [argSizes, e]
    exact ⟨rfl, rfl⟩

/-- A proved goal speaks about the implementation that the checker uses at a declaration. -/
theorem Meets.implemented {p : Sierra} {d : Decl} {ctx : ImplCtx} {i : Impl} {f : Family}
    {g : Grade} {s : Signature} (goal : Meets g d.generic (argSizes p d f) (argValues d f) s)
    (h : p.implFor d ctx = some i) (hf : families.lookup d.generic = some f) (nr : ranged f = false)
    (plain : i ≠ .compactMul) (unboxed : ∀ sizes t, i ≠ .enumV2 true sizes t) :
    (s.at g).Holds i.sem :=
  goal i ⟨f, hf, covered h hf nr plain unboxed⟩

end HairyCairoChecker.V1.Described
