import HairyCairoSpec.SourceSierra.Symbolic
import HairyCairoSpec.SourceSierra.Operation
import HairyCairoSpec.Cairo.Cells

/-!
# Every value of a type, in finitely many shapes

An entry can be called with any typed arguments. A shape fixes the tags and leaves every number to a
variable with the range of its type. `shapes_cover` says that the list is complete, so a check of
each shape is a check of every call. `SV.cells` gives the cells of a shape in the reading of
`Ty.cells`. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Cairo

/-! ## Cells -/

namespace SV

mutual
/-- `Ty.cells` on terms. -/
def cells : Ty → SV → List Term
  | .felt, .felt t => [t]
  | .int _, .int _ z => [z]
  | .nonzero t, v => cells t v
  | .tup ts, .tup vs => cellsAll ts vs
  | .enm ts, .enm k v =>
      let payload := cellsAt ts k v
      .num (variantTag ts.length k : Nat) ::
        (List.replicate (Ty.widthMax ts - payload.length) (.num 0) ++ payload)
  | _, _ => []
/-- `Ty.cellsAll` on terms. -/
def cellsAll : List Ty → List SV → List Term
  | t :: ts, v :: vs => cells t v ++ cellsAll ts vs
  | _, _ => []
/-- `Ty.cellsAt` on terms. -/
def cellsAt : List Ty → Nat → SV → List Term
  | t :: _, 0, v => cells t v
  | _ :: ts, k + 1, v => cellsAt ts k v
  | [], _, _ => []
end

theorem words_append {w : World} {a b : List Term} : words w (a ++ b) = words w a ++ words w b :=
  List.map_append

mutual
theorem cells_den {w : World} : ∀ (t : Ty) (v : SV), words w (cells t v) = t.cells (v.den w)
  | .felt, .felt _ | .int _, .int _ _ => by
    simp only [cells, den, Ty.cells, words, List.map_cons, List.map_nil]
  | .nonzero t, v => by simp only [cells, Ty.cells, cells_den t v]
  | .tup ts, .tup vs => by simp only [cells, den, Ty.cells, cellsAll_den ts vs]
  | .enm ts, .enm k v => by
    have e := cellsAt_den (w := w) ts k v
    have l : (cellsAt ts k v).length = (Ty.cellsAt ts k (v.den w)).length := by
      rw [← e]; simp only [words, List.length_map]
    have z : Felt.ofInt (Term.eval w (.num 0)) = 0 := rfl
    simp only [cells, den, Ty.cells, ← l]
    rw [← e]
    simp only [words, List.map_cons, List.map_append, List.map_replicate, z]
    simp only [Term.eval, Felt.ofInt_natCast]
  | .felt, .int .. | .felt, .tup _ | .felt, .enm .. | .felt, .arr _
  | .int _, .felt _ | .int _, .tup _ | .int _, .enm .. | .int _, .arr _
  | .tup _, .felt _ | .tup _, .int .. | .tup _, .enm .. | .tup _, .arr _
  | .enm _, .felt _ | .enm _, .int .. | .enm _, .tup _ | .enm _, .arr _
  | .arr _, .felt _ | .arr _, .int .. | .arr _, .tup _ | .arr _, .enm .. | .arr _, .arr _ => by
    simp only [cells, den, Ty.cells, words, List.map_nil]
theorem cellsAll_den {w : World} : ∀ (ts : List Ty) (vs : List SV),
    words w (cellsAll ts vs) = Ty.cellsAll ts (dens w vs)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | t :: ts, v :: vs => by
    simp only [cellsAll, dens, Ty.cellsAll, words_append, cells_den t v, cellsAll_den ts vs]
theorem cellsAt_den {w : World} : ∀ (ts : List Ty) (k : Nat) (v : SV),
    words w (cellsAt ts k v) = Ty.cellsAt ts k (v.den w)
  | [], _, _ => rfl
  | t :: _, 0, v => cells_den t v
  | _ :: ts, k + 1, v => cellsAt_den ts k v
end

end SV

/-! ## Shapes -/

/-- Values with the ranges of their variables. -/
structure Shape where
  /-- The number of variables. -/
  ints : Nat
  /-- The ranges. -/
  facts : List Fact
  /-- The values. -/
  vals : List SV

/-- The range of an integer type. -/
def rangeOf (t : IntTy) (z : Term) : List Fact :=
  [.nonneg (.sub z (.num t.lo)), .nonneg (.sub (.num t.hi) z)]

/-- What `NonZero` says of the values. -/
def notZeroFacts : List SV → List Fact
  | [.felt t] | [.int _ t] => [.differ t]
  | [.tup [.int s a, .int t b]] =>
    if s.signed || t.signed then [] else [.nonneg (.sub (.add a b) (.num 1))]
  | _ => []

mutual
/-- The shapes of one value, with variables from `n` on. An array has none. -/
def shapes : Ty → Nat → List Shape
  | .felt, n => [⟨n + 1, [], [.felt (.var n)]⟩]
  | .int t, n => [⟨n + 1, rangeOf t (.var n), [.int t (.var n)]⟩]
  | .nonzero t, n => (shapes t n).map fun s => { s with facts := notZeroFacts s.vals ++ s.facts }
  | .tup ts, n => (shapesAll ts n).map fun s => { s with vals := [.tup s.vals] }
  | .enm ts, n => shapesAt ts 0 n
  | .arr _, _ => []
/-- The shapes of several values. -/
def shapesAll : List Ty → Nat → List Shape
  | [], n => [⟨n, [], []⟩]
  | t :: ts, n => (shapes t n).flatMap fun s => (shapesAll ts s.ints).map fun r =>
      ⟨r.ints, s.facts ++ r.facts, s.vals ++ r.vals⟩
/-- The shapes of the variants, numbered from `k` on. -/
def shapesAt : List Ty → Nat → Nat → List Shape
  | [], _, _ => []
  | t :: ts, k, n => ((shapes t n).map fun s => { s with vals := s.vals.map (.enm k) }) ++
      shapesAt ts (k + 1) n
end

/-- The shape has these values, for some values of its variables from `n` on. -/
def Shape.Covers (n : Nat) (w : World) (vs : List Val) (s : Shape) : Prop :=
  n ≤ s.ints ∧ SV.withins s.ints s.vals = true ∧ (s.facts.all fun f => f.term.below s.ints) = true ∧
    ∃ w' : World, (∀ i < n, w i = w' i) ∧ Holds w' s.facts ∧ SV.dens w' s.vals = vs

/-- The world with one new value. -/
def World.put (w : World) (n : Nat) (z : Int) : World := fun i => if i = n then z else w i

theorem World.put_new (w : World) (n : Nat) (z : Int) : World.put w n z n = z := by
  simp only [put, ite_true]

theorem World.put_old (w : World) (n : Nat) (z : Int) : ∀ i < n, w i = World.put w n z i :=
  fun i h => by simp only [put, show i ≠ n by omega, ite_false]

theorem range_holds {w : World} {t : IntTy} {z : Term} (h : t.has (z.eval w) = true) :
    Holds w (rangeOf t z) := by
  have := IntTy.has_iff.mp h
  intro f m
  simp only [rangeOf, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> simp only [Fact.holds, Term.eval] <;> omega

theorem residue_nonzero {t : IntTy} {z : Int} (h : t.has z = true) (no : z ≠ 0) :
    Felt.ofInt z ≠ 0 := fun e =>
  no (Felt.ofInt_inj h (IntTy.has_iff.mpr ⟨t.lo_le_zero, t.zero_le_hi⟩) (e.trans rfl))

/-- An integer of a typed value is in the range of its type. -/
theorem Ty.has_member : ∀ {t : Ty} {s : IntTy} {z : Int}, t.has (.int s z) = true → s.has z = true
  | .int _, _, _, h => by
    simp only [Ty.has, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1 ▸ h.2
  | .nonzero t, _, _, h => Ty.has_member (t := t) (Ty.has_nonzero.mp h).1
  | .felt, _, _, h | .tup _, _, _, h | .enm _, _, _, h | .arr _, _, _, h => by simp [Ty.has] at h

/-- The same for a struct of two integers. -/
theorem Ty.has_members : ∀ {t : Ty} {s r : IntTy} {x y : Int},
    t.has (.tup [.int s x, .int r y]) = true → s.has x = true ∧ r.has y = true
  | .tup [_, _], _, _, _, _, h => by
    simp only [Ty.has, Ty.hasAll, Bool.and_eq_true] at h
    exact ⟨Ty.has_member h.1, Ty.has_member h.2.1⟩
  | .tup [], _, _, _, _, h | .tup [_], _, _, _, _, h | .tup (_ :: _ :: _ :: _), _, _, _, _, h => by
    simp [Ty.has, Ty.hasAll] at h
  | .nonzero t, _, _, _, _, h => Ty.has_members (t := t) (Ty.has_nonzero.mp h).1
  | .felt, _, _, _, _, h | .int _, _, _, _, _, h | .enm _, _, _, _, _, h | .arr _, _, _, _, _, h => by
    simp [Ty.has] at h

theorem notZeroFacts_below {n : Nat} {vs : List SV} (h : SV.withins n vs = true) :
    ((notZeroFacts vs).all fun f => f.term.below n) = true := by
  unfold notZeroFacts; split
  · simpa [SV.withins, SV.within, Fact.term] using h
  · simpa [SV.withins, SV.within, Fact.term] using h
  · split
    · rfl
    · simpa [SV.withins, SV.within, Fact.term, Term.below] using h
  · rfl

theorem notZeroFacts_holds {w : World} {t : Ty} {vs : List SV} {v : Val} (same : SV.dens w vs = [v])
    (h : t.has v = true) (no : v.zero = false) : Holds w (notZeroFacts vs) := by
  unfold notZeroFacts; split
  · next t =>
    cases same
    exact fun f m => by cases List.mem_singleton.mp m; simpa [SV.den, Val.zero, Fact.holds] using no
  · next t =>
    cases same
    exact fun f m => by
      cases List.mem_singleton.mp m
      exact residue_nonzero (Ty.has_member h) (by simpa [SV.den, Val.zero] using no)
  · split
    · exact nofun
    · next s a r b plain =>
      cases same
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at plain
      obtain ⟨x, y⟩ := Ty.has_members h
      have x := (IntTy.has_iff.mp x).1
      have y := (IntTy.has_iff.mp y).1
      simp only [IntTy.lo, plain.1, plain.2, Bool.false_eq_true, ite_false] at x y
      simp only [SV.den, SV.dens, Val.zero, Val.zeros, Bool.and_true, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at no
      intro f m
      cases List.mem_singleton.mp m
      simp only [Fact.holds, Term.eval]; omega
  · exact nofun

mutual
theorem SV.within_mono {n m : Nat} (le : n ≤ m) : ∀ {v : SV}, v.within n = true → v.within m = true
  | .felt _, h | .int _ _, h => Term.below_mono le h
  | .tup _, h | .arr _, h => SV.withins_mono le h
  | .enm _ v, h => SV.within_mono (v := v) le h
theorem SV.withins_mono {n m : Nat} (le : n ≤ m) : ∀ {vs : List SV}, SV.withins n vs = true →
    SV.withins m vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [withins, Bool.and_eq_true] at h ⊢
    exact ⟨SV.within_mono le h.1, SV.withins_mono le h.2⟩
end

theorem SV.withins_append {n : Nat} : ∀ {as bs : List SV}, SV.withins n as = true →
    SV.withins n bs = true → SV.withins n (as ++ bs) = true
  | [], _, _, h => h
  | a :: as, bs, h, g => by
    simp only [List.cons_append, withins, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, SV.withins_append h.2 g⟩

mutual
/-- **Every value of a type without arrays has one of the shapes.** -/
theorem shapes_cover : ∀ (t : Ty) (n : Nat) (w : World) (v : Val), t.flat = true → t.has v = true →
    ∃ s ∈ shapes t n, s.Covers n w [v]
  | .felt, n, w, v, _, h => by
    obtain ⟨x, rfl⟩ := Ty.has_felt h
    refine ⟨_, .head _, Nat.le_succ n, ?_, rfl, World.put w n x.val, World.put_old _ _ _, nofun, ?_⟩
    · simp [SV.withins, SV.within, Term.below]
    · simp only [SV.dens, SV.den, Term.eval, World.put_new, ofInt_val]
  | .int t, n, w, v, _, h => by
    obtain ⟨z, rfl, hz⟩ := Ty.has_int h
    refine ⟨_, .head _, Nat.le_succ n, ?_, ?_, World.put w n z, World.put_old _ _ _,
      range_holds (by simpa only [Term.eval, World.put_new] using hz), ?_⟩
    · simp [SV.withins, SV.within, Term.below]
    · simp [rangeOf, Fact.term, Term.below]
    · simp only [SV.dens, SV.den, Term.eval, World.put_new]
  | .nonzero t, n, w, v, f, h => by
    obtain ⟨h, no⟩ := Ty.has_nonzero.mp h
    obtain ⟨s, m, le, a, b, w', old, holds, e⟩ := shapes_cover t n w v (by simpa [Ty.flat] using f) h
    refine ⟨{ s with facts := notZeroFacts s.vals ++ s.facts },
      by simp only [shapes]; exact List.mem_map.mpr ⟨s, m, rfl⟩, le, a, ?_, w', old, ?_, e⟩
    · simp only [List.all_append, Bool.and_eq_true]
      exact ⟨notZeroFacts_below a, b⟩
    · exact fun x m => (List.mem_append.mp m).elim (notZeroFacts_holds e h no x) (holds x)
  | .tup ts, n, w, v, f, h => by
    cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
    obtain ⟨s, m, le, a, b, w', old, holds, e⟩ := shapesAll_cover ts n w _ (by simpa [Ty.flat]
      using f) h
    refine ⟨{ s with vals := [.tup s.vals] }, by simp only [shapes]; exact List.mem_map.mpr ⟨s, m,
      rfl⟩,
      le, ?_, b, w', old, holds, ?_⟩
    · simpa only [SV.withins, SV.within, Bool.and_true] using a
    · show [Val.tup (SV.dens w' s.vals)] = _
      rw [e]
  | .enm ts, n, w, v, f, h => by
    cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
    simp only [Ty.flat, Bool.and_eq_true] at f
    simpa only [shapes, Nat.zero_add] using shapesAt_cover ts 0 n w _ _ f.2 h
  | .arr _, _, _, _, f, _ => by simp [Ty.flat] at f
/-- `shapes_cover` for several values. -/
theorem shapesAll_cover : ∀ (ts : List Ty) (n : Nat) (w : World) (vs : List Val),
    Ty.allFlat ts = true → Ty.hasAll ts vs = true → ∃ s ∈ shapesAll ts n, s.Covers n w vs
  | [], n, w, [], _, _ => ⟨⟨n, [], []⟩, by simp only [shapesAll]; exact .head _,
      Nat.le_refl _, rfl, rfl, w, fun _ _ => rfl, nofun, rfl⟩
  | [], _, _, _ :: _, _, h | _ :: _, _, _, [], _, h => by simp [Ty.hasAll] at h
  | t :: ts, n, w, v :: vs, f, h => by
    simp only [Ty.allFlat, Ty.hasAll, Bool.and_eq_true] at f h
    obtain ⟨s, m, le, a, b, w₁, old, holds, e⟩ := shapes_cover t n w v f.1 h.1
    obtain ⟨r, m', le', a', b', w₂, old', holds', e'⟩ := shapesAll_cover ts s.ints w₁ vs f.2 h.2
    refine ⟨⟨r.ints, s.facts ++ r.facts, s.vals ++ r.vals⟩, by
      simp only [shapesAll]
      exact List.mem_flatMap.mpr ⟨s, m, List.mem_map.mpr ⟨r, m', rfl⟩⟩, Nat.le_trans le le', ?_,
        ?_, w₂,
      fun i lt => (old i lt).trans (old' i (by omega)), ?_, ?_⟩
    · exact SV.withins_append (SV.withins_mono le' a) a'
    · simp only [List.all_append, Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr fun f m => Term.below_mono le' (List.all_eq_true.mp b f m), b'⟩
    · intro x m
      rcases List.mem_append.mp m with m | m
      · exact Fact.holds_congr old' (List.all_eq_true.mp b x m) (holds x m)
      · exact holds' x m
    · have q := SV.dens_congr old' a
      simp only [SV.dens_eq, List.map_append] at q e e' ⊢
      rw [e', ← q, e]; rfl
/-- `shapes_cover` for a payload. -/
theorem shapesAt_cover : ∀ (ts : List Ty) (k n : Nat) (w : World) (j : Nat) (v : Val),
    Ty.allFlat ts = true → Ty.hasAt ts j v = true →
      ∃ s ∈ shapesAt ts k n, s.Covers n w [.enm (k + j) v]
  | [], _, _, _, _, _, _, h => by simp [Ty.hasAt] at h
  | t :: ts, k, n, w, 0, v, f, h => by
    simp only [Ty.allFlat, Bool.and_eq_true] at f
    obtain ⟨s, m, le, a, b, w', old, holds, e⟩ :=
      shapes_cover t n w v f.1 (by simpa only [Ty.hasAt] using h)
    refine ⟨{ s with vals := s.vals.map (.enm k) }, by
      simp only [shapesAt]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨s, m, rfl⟩), le, ?_, b, w', old, holds, ?_⟩
    all_goals
      obtain ⟨x, xs⟩ : ∃ x, s.vals = [x] := by
        rw [SV.dens_eq] at e
        match s.vals, e with
        | [x], _ => exact ⟨x, rfl⟩
      simp only [xs] at a e ⊢
    · exact a
    · simp only [SV.dens, List.cons.injEq, and_true] at e
      simp only [List.map_cons, List.map_nil, SV.dens, SV.den, e, Nat.add_zero]
  | _ :: ts, k, n, w, j + 1, v, f, h => by
    simp only [Ty.allFlat, Bool.and_eq_true] at f
    obtain ⟨s, m, c⟩ := shapesAt_cover ts (k + 1) n w j v f.2 (by simpa only [Ty.hasAt] using h)
    exact ⟨s, by simp only [shapesAt]; exact List.mem_append_right _ m,
      by rwa [show k + 1 + j = k + (j + 1) by omega] at c⟩
end

/-! ## One value of each type -/

mutual
/-- Some value, used to show that an entry can be called. -/
def sample : Ty → Option Val
  | .felt => some (.felt 0)
  | .int t => some (.int t 0)
  | .nonzero t => match t with
    | .felt => some (.felt 1)
    | .int t => some (.int t 1)
    | .tup [.int s, .int t] => some (.tup [.int s 1, .int t 0])
    | _ => none
  | .tup ts => (samples ts).map .tup
  | .enm ts => sampleAt ts 0
  | .arr _ => some (.arr [])
/-- `sample` for each type. -/
def samples : List Ty → Option (List Val)
  | [] => some []
  | t :: ts => do some ((← sample t) :: (← samples ts))
/-- The first variant with a value. -/
def sampleAt : List Ty → Nat → Option Val
  | [], _ => none
  | t :: ts, k => match sample t with
    | some v => some (.enm k v)
    | none => sampleAt ts (k + 1)
end

end HairyCairoSpec.SourceSierra
