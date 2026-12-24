import HairyCairoChecker.SourceSierra.Complete

/-!
# Cut points that prove each other

A loop or a recursive function calls its own cut point. `Alt.fits` checks that an ending found by
an exploration is an instance of an ending that was assumed. `closed_right` is the induction: if
each cut point of a group was explored with the whole group as its table, and each ending found
fits an assumed one, then all of them are right. The induction is over the length of the Sierra
run, so no measure is needed. The invariants in the group are untrusted.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra
open HairyCairoSpec.Sierra (RunContext)

/-! ## Equal endings -/

mutual
/-- The operands are shown to be equal. -/
def agreeOpd (fs : List Fact) : SOpd → SOpd → Bool
  | .val a, .val b => SV.agree fs a b
  | .place p, .place q => decide (p = q)
  | .tup as, .tup bs => agreeOpds fs as bs
  | _, _ => false
/-- `agreeOpd` for each operand. -/
def agreeOpds (fs : List Fact) : List SOpd → List SOpd → Bool
  | [], [] => true
  | a :: as, b :: bs => agreeOpd fs a b && agreeOpds fs as bs
  | _, _ => false
end

mutual
theorem agreeOpd_sound {w : World} {fs : List Fact} (h : Holds w fs) : ∀ {a b : SOpd},
    agreeOpd fs a b = true → a.den w = b.den w
  | .val a, .val b, e => by
    simp only [agreeOpd] at e; simp only [SOpd.den, SV.agree_sound h e]
  | .place _, .place _, e => by
    simp only [agreeOpd, decide_eq_true_eq] at e; rw [e]
  | .tup as, .tup bs, e => by
    simp only [agreeOpd] at e; simp only [SOpd.den, agreeOpds_sound h e]
  | .val _, .place _, e | .val _, .tup _, e | .place _, .val _, e | .place _, .tup _, e
  | .tup _, .val _, e | .tup _, .place _, e => by simp [agreeOpd] at e
theorem agreeOpds_sound {w : World} {fs : List Fact} (h : Holds w fs) : ∀ {as bs : List SOpd},
    agreeOpds fs as bs = true → SOpd.dens w as = SOpd.dens w bs
  | [], [], _ => rfl
  | a :: as, b :: bs, e => by
    simp only [agreeOpds, Bool.and_eq_true] at e
    simp only [SOpd.dens, agreeOpd_sound h e.1, agreeOpds_sound h e.2]
  | [], _ :: _, e | _ :: _, [], e => by simp [agreeOpds] at e
end

/-- The endings are shown to be equal. -/
def agreeEnd (fs : List Fact) (a b : SEnd) : Bool :=
  match a.focus, b.focus with
  | .give x, .give y => agreeOpd fs x y && SV.agrees fs a.env b.env
  | .brk x, .brk y | .ret x, .ret y => SV.agree fs x y && SV.agrees fs a.env b.env
  | .cont, .cont => SV.agrees fs a.env b.env
  | .stop c, .stop d => sameCells fs c d
  | .out, .out => true
  | _, _ => false

theorem agreeEnd_sound {w : World} {fs : List Fact} (h : Holds w fs) {a b : SEnd}
    (e : agreeEnd fs a b = true) (v : Nat) : a.den w v = b.den w v := by
  obtain ⟨f, env⟩ := a
  obtain ⟨g, env'⟩ := b
  cases f <;> cases g <;> simp only [agreeEnd, Bool.and_eq_true, Bool.false_eq_true] at e <;>
    simp only [SEnd.den]
  case give => rw [agreeOpd_sound h e.1, SV.agrees_sound h e.2]
  case brk | ret => rw [SV.agree_sound h e.1, SV.agrees_sound h e.2]
  case cont => rw [SV.agrees_sound h e]
  case stop => rw [show words w _ = words w _ from sameCells_sound h e]

/-! ## Instances of an ending -/

/-- The variables of an assumed ending, seen from the one that was found. The first `n` are the
arguments of the cut point. -/
def seenBy (n : Nat) (vals : List Term) : Nat → Term :=
  fun i => if i < n then .var i else vals.getD (i - n) (.num 0)

/-- The account of the assumed ending follows from the one that was found. -/
def Alt.pays (a c : Alt) : Bool :=
  match c.purse with
  | none => true
  | some (i, rise) => a.purse.any fun x => x.1 == i && decide (x.2 ≤ rise)

theorem Alt.pays_owes {price : Nat} {a c : Alt} {vs : List Refine.Value} {r : Cairo.Res Cairo.Opd}
    {v least : Nat} {most : Int} (ok : a.pays c = true) (h : a.Owes price vs r v least most) :
    c.Owes price vs r v least most := by
  intro i rise e
  simp only [Alt.pays, e, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨j, less⟩, found, rfl, le⟩ := ok
  exact (h _ _ found).weaken le

/-- **The found ending `a` is an instance of the assumed ending `c`**, with these values of the new
variables of `c`. -/
def Alt.fits (n : Nat) (a c : Alt) (vals : List Term) : Bool :=
  let g := seenBy n vals
  a.outs.length == c.outs.length && a.pays c &&
  sameValues a.facts a.outs (c.outs.map fun x => x.map (Term.subst g)) &&
    agreeEnd a.facts a.ending (c.ending.subst g) &&
    (c.facts.all fun f => shows a.facts (f.subst g)) &&
    c.heap.all fun h => a.heap.any fun k => vanishes a.facts (.sub k.start (h.start.subst g)) &&
      sameCells a.facts k.cells (h.cells.map (Term.subst g))

variable {full : Prop} {H : RunContext}

theorem Alt.fits_of {price least n : Nat} {most : Int} {a c : Alt} {vals : List Term}
    (ok : a.fits n c vals = true) {w : World} {vs : List Refine.Value} {r : Cairo.Res Cairo.Opd}
    (h : a.Of price full H n w least most vs r) : c.Of price full H n w least most vs r := by
  obtain ⟨w', v, old, ⟨facts, heap⟩, rfl, rfl, owes⟩ := h
  simp only [Alt.fits, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, pays⟩, outs⟩, ending⟩, more⟩, stored⟩ := ok
  refine ⟨fun i => (seenBy n vals i).eval w', v, fun i lt => ?_, ⟨fun f m => ?_, fun h m => ?_⟩,
    ?_, ?_, Alt.pays_owes pays owes⟩
  · simp only [seenBy, lt, ite_true, Term.eval]; exact old i lt
  · exact Fact.holds_subst.mp (shows_sound facts (List.all_eq_true.mp more f m))
  · obtain ⟨k, km, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp stored h m)
    simp only [Bool.and_eq_true] at e
    have start := ofInt_eq_iff.mpr (vanishes_sound facts e.1)
    have cells := sameCells_sound facts e.2
    rw [Term.eval_subst] at start
    simp only [cellsDen, words_subst] at cells
    intro f i t at_
    have at_ : (words (fun i => (seenBy n vals i).eval w') h.cells)[i]? =
        some (Felt.ofInt (t.eval fun i => (seenBy n vals i).eval w')) := by
      rw [words, List.getElem?_map, at_]; rfl
    rw [← cells, words, List.getElem?_map, Option.map_eq_some_iff] at at_
    obtain ⟨u, hu, e⟩ := at_
    rw [← start, ← e]
    exact heap k km f i u hu
  · rw [sameValues_sound facts outs, List.map_map]
    exact List.map_congr_left fun x _ => words_subst x
  · rw [agreeEnd_sound facts ending v, SEnd.den_subst]

/-! ## Groups -/

variable {cx : Context}

/-- The endings of the cut point are complete, for all runs in all contexts. -/
def Point.Right (cx : Context) (c : Point) : Prop :=
  ∀ (full : Prop) (H : RunContext) (n : Nat),
    (c.goal cx.P cx.price full H).Upto (recorded full cx.p cx.md) H n

/-- An exploration with this table finds only endings that the cut point has. -/
def Point.Closed (cx : Context) (T : List Point) (c : Point) : Prop :=
  ∃ gs n as, explore gs cx T n c.start = .ok as ∧
    ∀ a ∈ as, ∃ b ∈ c.alts, ∃ vals, a.fits c.ints b vals = true

/-- **A closed group is right.** The endings of the group are assumed only for shorter runs. -/
theorem closed_right {A T : List Point} (known : ∀ c ∈ T, c.Right cx)
    (all : ∀ c ∈ A, c.Closed cx (A ++ T)) : ∀ c ∈ A, c.Right cx := by
  intro c m full H n
  induction n using Nat.strongRecOn generalizing c with
  | _ n ih =>
    obtain ⟨gs, k, as, e, fit⟩ := all c m
    intro w inv V tr j le vs run
    obtain ⟨r, ⟨a, am, h⟩, sh⟩ := explore_sound (full := full) (H := H) (N := n) (fun d dm i lt =>
      (List.mem_append.mp dm).elim (fun q => ih i lt d q) fun q => known d q full H i)
      e w inv V tr j le vs run
    obtain ⟨b, bm, vals, ok⟩ := fit a am
    exact ⟨r, ⟨b, bm, Alt.fits_of ok h⟩, sh⟩

end HairyCairoChecker.V1.SourceSierra
