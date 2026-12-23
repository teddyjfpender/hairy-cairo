import HairyCairoChecker.Math.Relation
import HairyCairoSpec.Refine.Squash.Arena

/-! # Squashing a felt252 dictionary

`felt252_dict_squash<T>` has loops, so its number of steps and its stack
growth depend on the accesses. Its registry proof is `Compiled.Dynamic` with
the account `Squash.account`, and not `ImplementsH`. The meaning below states
that contract for every operand reference: a completed run satisfies the
squash protocol of the run's own memory, and the protocol's usage record
gives exactly its steps and its stack growth.

`Meaning.reading` is the result on maps: under the runner's `Conditions`
(real addresses, a registered arena and a valid range-check interval) the
output lists every key once, in increasing order, with its last value. Those
conditions stay external; the checker reports `external_squash`,
`external_arena` and `range_check` at the same statement.

The protocol is not a function of its inputs: the output address is an
allocation, and the number of repeated accesses of each key and the
comparison route are read off the run. `Guide` names those choices. The
evaluator checks every equation of the protocol for a given guide, and
`total` proves that it accepts some guide wherever an outcome exists.
-/

namespace HairyCairoChecker.Math.DictSquash

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm HairyCairoSpec.Sierra.Dictionary
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/dict-squash/v1"

/-! ## Evaluation along a guide -/

private def cell (H : Heap) (a : Nat) : Option {x // H a = some x} :=
  if h : (H a).isSome then some ⟨(H a).get h, (Option.some_get h).symm⟩ else none

private theorem cell_eq {H : Heap} {a : Nat} {x : Felt} (h : H a = some x) :
    cell H a = some ⟨x, h⟩ := by
  unfold cell
  rw [dite_eq_left_of_eq_true (eq_true (by rw [h]; rfl))]
  simp only [h, Option.get_some]

private def check (P : Prop) [Decidable P] : Option (PLift P) :=
  if h : P then some ⟨h⟩ else none

private theorem check_eq {P : Prop} [Decidable P] (h : P) : check P = some ⟨h⟩ := by
  unfold check
  rw [dite_eq_left_of_eq_true (eq_true h)]

private instance (H : Heap) (p k a b : Felt) : Decidable (Record H p k a b) := by
  unfold Record; infer_instance

private def trail (H : Heap) (key : Felt) : (p x rc : Felt) → (r : Nat) →
    Option {t : Felt × Felt × Felt // Trail H key p x rc t.1 t.2.1 t.2.2 r}
  | p, x, rc, 0 => some ⟨(p, x, rc), .done⟩
  | p, x, rc, r + 1 =>
    (cell H rc.val).bind fun gap =>
    (cell H ((p + (gap.val + 1) * 3).val + 2)).bind fun y =>
    (check (Record H (p + (gap.val + 1) * 3) key x y.val)).bind fun ok =>
    (trail H key (p + (gap.val + 1) * 3) y.val (rc + 1) r).map fun t =>
      ⟨t.val, .next gap.property ok.down t.property⟩

private theorem trail_total {H : Heap} {key p x rc last z stop : Felt} {r : Nat}
    (h : Trail H key p x rc last z stop r) :
    ∃ t, trail H key p x rc r = some t ∧ t.val = (last, z, stop) := by
  induction h with
  | done => exact ⟨_, rfl, rfl⟩
  | next gap record _ ih =>
    obtain ⟨t, eq, val⟩ := ih
    refine ⟨⟨t.val, .next gap record t.property⟩, ?_, val⟩
    rw [trail, cell_eq gap, Option.bind_some, cell_eq record.2.2, Option.bind_some, check_eq record,
      Option.bind_some, eq, Option.map_some]

/-- One group. The result is its key and the position of its slack cell. -/
private def group (H : Heap) (start edge rc out : Felt) (r : Nat) :
    Option {k : Felt × Felt // Group H start edge k.1 rc out k.2 r} :=
  (cell H rc.val).bind fun idx =>
  (cell H (start + idx.val * 3).val).bind fun key =>
  (cell H ((start + idx.val * 3).val + 2)).bind fun first =>
  (check (Record H (start + idx.val * 3) key.val 0 first.val)).bind fun ok =>
  (trail H key.val (start + idx.val * 3) first.val (rc + 1) r).bind fun t =>
  (cell H t.val.2.2.val).bind fun slack =>
  (check (edge = slack.val + t.val.1)).bind fun fits =>
  (check (Record H out key.val 0 t.val.2.1)).map fun done =>
    ⟨(key.val, t.val.2.2), _, _, _, _, _, idx.property, ok.down, t.property, slack.property,
      fits.down, done.down⟩

private theorem group_total {H : Heap} {start edge key rc out slackRc : Felt} {r : Nat}
    (h : Group H start edge key rc out slackRc r) :
    ∃ k, group H start edge rc out r = some k ∧ k.val = (key, slackRc) := by
  have whole := h
  obtain ⟨idx, first, last, final, slack, hidx, record, chain, hslack, fits, done⟩ := h
  obtain ⟨t, eq, val⟩ := trail_total chain
  obtain ⟨⟨a, b, c⟩, steps⟩ := t
  cases val
  refine ⟨⟨(key, slackRc), whole⟩, ?_, rfl⟩
  simp only [group, cell_eq hidx, Option.bind_some, cell_eq record.1, cell_eq record.2.2, check_eq record,
    eq, cell_eq hslack, check_eq fits, check_eq done, Option.map_some]

private def ordered (H : Heap) (big rc a b next : Felt) (route : Comparison) :
    Option (PLift (Ordered H big rc a b next route)) :=
  if zero : big = 0 then
    (check (route = .small ∧ next = rc + 2)).bind fun ok =>
    (cell H (rc.val + 1)).bind fun gap =>
    (check (b = gap.val + (a + 1))).map fun eq =>
      ⟨.inl ⟨zero, ok.down.1, ok.down.2, _, gap.property, eq.down⟩⟩
  else
    (check (next = rc + 5)).bind fun ok =>
    (cell H (rc.val + 1)).bind fun x =>
    (cell H (rc.val + 2)).bind fun y =>
    (cell H (rc.val + 3)).bind fun u =>
    (cell H (rc.val + 4)).bind fun v =>
    let s := x.val + y.val * 3544607988759775765608368578435044694
    let t := u.val + v.val * 5316911983139663648412552867652567041
    (check (a ≠ b ∧ ((route = .long ∧
      ((s+t = -a-1 ∧ s*t = (a-b)*(b+1)) ∨ (s+t = a+(-b-1) ∧ s*t = a*(-b-1)))) ∨
      (route = .short ∧ s+t = b ∧ s*t = a*(b-a))))).map fun eq =>
      ⟨.inr ⟨zero, ok.down, _, _, _, _, x.property, y.property, u.property, v.property, eq.down⟩⟩

private theorem ordered_total {H : Heap} {big rc a b next : Felt} {route : Comparison}
    (h : Ordered H big rc a b next route) : ordered H big rc a b next route = some ⟨h⟩ := by
  have whole := h
  unfold ordered
  rcases h with ⟨zero, small, eq, gap, hgap, sum⟩ | ⟨large, eq, x, y, u, v, hx, hy, hu, hv, arcs⟩
  · rw [dite_eq_left_of_eq_true (eq_true zero)]
    simp only [check_eq (And.intro small eq), Option.bind_some, cell_eq hgap, check_eq sum, Option.map_some]
  · rw [dite_eq_right_of_eq_false (eq_false large)]
    simp only [check_eq eq, Option.bind_some, cell_eq hx, cell_eq hy, cell_eq hu, cell_eq hv]
    rw [check_eq arcs, Option.map_some]

/-- All groups after `rc`: the first key, the final range-check and output
pointers and the usage. -/
private def groups (H : Heap) (start edge big : Felt) : (rc out : Felt) → List (Nat × Comparison) →
    (r : Nat) → Option {w : Felt × Felt × Felt × Usage //
      Groups H start edge big rc out w.1 w.2.1 w.2.2.1 w.2.2.2}
  | rc, out, [], r => (group H start edge rc out r).map fun g => ⟨(_, _, _, _), .last g.property⟩
  | rc, out, (r, route) :: plan, last =>
    (group H start edge rc out r).bind fun g =>
    let next := if big = 0 then g.val.2 + 2 else g.val.2 + 5
    (groups H start edge big next (out + 3) plan last).bind fun w =>
    (ordered H big g.val.2 g.val.1 w.val.1 next route).map fun ok =>
      ⟨(_, _, _, _), .more g.property ok.down w.property⟩

private theorem groups_total {H : Heap} {start edge big rc out key endRc stop : Felt} {u : Usage}
    (h : Groups H start edge big rc out key endRc stop u) :
    ∃ plan r w, groups H start edge big rc out plan r = some w ∧ w.val = (key, endRc, stop, u) := by
  induction h with
  | @last rc out key slackRc r g =>
    obtain ⟨⟨⟨a, b⟩, p⟩, eq, val⟩ := group_total g
    cases val
    exact ⟨[], r, _, by rw [groups, eq, Option.map_some], rfl⟩
  | @more rc out key slackRc r key' nextRc route endRc stop used g order _ ih =>
    obtain ⟨⟨⟨a, b⟩, p⟩, eq, val⟩ := group_total g
    cases val
    obtain ⟨plan, last, ⟨⟨k, e, s, v⟩, q⟩, found, val⟩ := ih
    cases val
    have next : nextRc = if big = 0 then slackRc + 2 else slackRc + 5 := by
      rcases order with ⟨zero, _, eq, _⟩ | ⟨large, eq, _⟩
      · rw [eq, ite_eq_left zero]
      · rw [eq, ite_eq_right large]
    subst next
    refine ⟨(r, route) :: plan, last, ⟨(key, endRc, stop, .push r route used), .more g order q⟩, ?_, rfl⟩
    simp only [groups, eq, Option.bind_some, found, ordered_total order, Option.map_some]
    rfl

/-- The choices of a run: the output segment, the big-key flag and, unless
the dictionary is empty, the repeated accesses of each key with the route to
the next one and the repeated accesses of the last key. -/
structure Guide where
  /-- Output segment. -/
  out : Felt
  /-- Nonzero when the keys need the long comparison. -/
  big : Felt
  /-- Groups before the last one, and the last one. -/
  plan : Option (List (Nat × Comparison) × Nat)

/-- The usage of a nonempty dictionary, with the entry of the group loop. -/
private def entered (big : Felt) (v : Usage) : Usage :=
  { v with steps := v.steps + (if big = 0 then 17 else 15), space := v.space + 15 }

private def core (H : Heap) (rc start last : Felt) (g : Guide) :
    Option {w : Felt × Felt × Usage // Core H rc start last w.1 g.out w.2.1 w.2.2} :=
  match g.plan with
  | none => (check (start = last)).map fun eq => ⟨(rc, g.out, ⟨0, 0, 7, 7⟩), .inl ⟨eq.down, rfl, rfl, rfl⟩⟩
  | some (plan, r) =>
    (check (start ≠ last)).bind fun ne =>
    if zero : g.big = 0 then
      (cell H rc.val).bind fun first =>
      (groups H start (last - 1) g.big (rc + 1) g.out plan r).bind fun w =>
      (check (w.val.1 = first.val ∧ last = Felt.ofNat' w.val.2.2.2.count * 3 + start)).map fun ok =>
        ⟨(w.val.2.1, w.val.2.2.1, entered g.big w.val.2.2.2), .inr ⟨ne.down, g.big, w.val.1, _, w.val.2.2.2,
          .inl ⟨zero, first.property.trans (congrArg some ok.down.1.symm), rfl⟩, w.property, ok.down.2, rfl⟩⟩
    else
      (groups H start (last - 1) g.big rc g.out plan r).bind fun w =>
      (check (last = Felt.ofNat' w.val.2.2.2.count * 3 + start)).map fun ok =>
        ⟨(w.val.2.1, w.val.2.2.1, entered g.big w.val.2.2.2), .inr ⟨ne.down, g.big, w.val.1, _, w.val.2.2.2,
          .inr ⟨zero, rfl⟩, w.property, ok.down, rfl⟩⟩

private theorem core_total {H : Heap} {rc start last endRc out stop : Felt} {u : Usage}
    (h : Core H rc start last endRc out stop u) :
    ∃ g : Guide, g.out = out ∧ ∃ w, core H rc start last g = some w ∧ w.val = (endRc, stop, u) := by
  have whole := h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨ne, big, first, next, v, init, run, sum, rfl⟩
  · refine ⟨⟨out, 0, none⟩, rfl, ⟨(endRc, out, ⟨0, 0, 7, 7⟩), whole⟩, ?_, rfl⟩
    simp only [core]
    rw [check_eq rfl, Option.map_some]
  · obtain ⟨plan, r, ⟨⟨k, e, s, t⟩, q⟩, found, val⟩ := groups_total run
    cases val
    refine ⟨⟨out, big, some (plan, r)⟩, rfl, ⟨(endRc, stop, entered big v), whole⟩, ?_, rfl⟩
    rcases init with ⟨zero, hfirst, rfl⟩ | ⟨large, rfl⟩
    · simp only [core, check_eq ne, Option.bind_some]
      rw [dite_eq_left_of_eq_true (eq_true zero)]
      simp only [cell_eq hfirst, Option.bind_some, found]
      rw [check_eq ⟨rfl, sum⟩, Option.map_some]
    · simp only [core, check_eq ne, Option.bind_some]
      rw [dite_eq_right_of_eq_false (eq_false large)]
      simp only [Option.bind_some, found]
      rw [check_eq sum, Option.map_some]

/-- The registered start of the dictionary that ends at `last`. -/
private def finalize (H : Heap) (rc arena last : Felt) :
    Option {start : Felt // Finalize H rc arena last start} :=
  (check (3 ≤ arena.val)).bind fun low =>
  (cell H (arena.val - 3)).bind fun info =>
  (cell H (arena.val - 2)).bind fun count =>
  (cell H (arena.val - 1)).bind fun closed =>
  (cell H rc.val).bind fun idx =>
  (cell H (rc.val + 1)).bind fun gap =>
  (cell H (info.val + idx.val * 3).val).bind fun start =>
  (check (H arena.val = some info.val ∧ H (arena.val + 1) = some count.val ∧
      H (arena.val + 2) = some (closed.val + 1) ∧ count.val = gap.val + idx.val + 1 ∧
      H ((info.val + idx.val * 3).val + 1) = some last ∧
      H ((info.val + idx.val * 3).val + 2) = some closed.val)).map fun ok =>
    ⟨start.val, _, _, _, _, _, low.down, info.property, count.property, closed.property, ok.down.1,
      ok.down.2.1, ok.down.2.2.1, idx.property, gap.property, ok.down.2.2.2.1, start.property,
      ok.down.2.2.2.2.1, ok.down.2.2.2.2.2⟩

private theorem finalize_total {H : Heap} {rc arena last start : Felt}
    (h : Finalize H rc arena last start) : finalize H rc arena last = some ⟨start, h⟩ := by
  have whole := h
  obtain ⟨info, count, closed, idx, gap, low, hi, hn, hc, io, no, co, hidx, hgap, sum, first, stop, order⟩ := h
  simp only [finalize, check_eq low, Option.bind_some, cell_eq hi, cell_eq hn, cell_eq hc, cell_eq hidx,
    cell_eq hgap, cell_eq first]
  rw [check_eq ⟨io, no, co, sum, stop, order⟩, Option.map_some]

/-- Check the whole protocol along a guide. -/
def answer (H : Heap) (g : Guide) : (xs : List Value) → Option (Executable.Witness (dictSquash H) xs)
  | [[r], [c], [a], [d]] =>
    (finalize H r a d).bind fun start =>
    (core H (r + 2) start.val d g).bind fun w =>
    (check (w.val.2.2.space + 30 < 2 ^ 64)).map fun small =>
      ⟨0, [[w.val.1], [c + Felt.ofNat' w.val.2.2.repeated * 4050], [a + 3], [g.out, w.val.2.1]],
        ⟨r, c, a, d, rfl⟩, ⟨rfl, r, c, a, d, _, _, _, _, _, _, rfl, rfl, small.down, start.val, w.val.2.2,
          start.property, w.property, rfl, rfl, rfl⟩⟩
  | _ => none

private theorem total {H : Heap} {xs ys : List Value} {b : Nat} (rel : (dictSquash H).rel b xs ys) :
    ∃ g w, answer H g xs = some w ∧ w.branch = b ∧ w.outputs = ys := by
  have whole := rel
  obtain ⟨rfl, r, c, a, d, r', g', a', p, q, u, rfl, rfl, small, start, v, final, run, rfl, rfl, rfl⟩ := rel
  obtain ⟨g, rfl, ⟨⟨e, s, t⟩, o⟩, found, val⟩ := core_total run
  cases val
  refine ⟨g, ⟨0, _, ⟨r, c, a, d, rfl⟩, whole⟩, ?_, rfl, rfl⟩
  simp only [answer, finalize_total final, Option.bind_some, found]
  rw [check_eq small, Option.map_some]

/-! ## The rule -/

/-- Generic name of the operation. -/
def name := "felt252_dict_squash"

/-- One value type of one cell, resolved by the registry, and its builder. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (_ : Unit) : Prop :=
  (d.generic, d.args.length) = (name, 1) ∧ p.implFor d ctx = some .dictSquash

instance (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : Unit) :
    Decidable (Declared p d ctx l) := by
  unfold Declared
  infer_instance

/-- What a covered row means. -/
structure Meaning (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Prop where
  /-- The generic name with its number of arguments. -/
  nominal : (d.generic, d.args.length) = (name, 1)
  /-- The registry selects exactly this implementation. -/
  selected : p.implFor d ctx = some .dictSquash
  /-- Every built fragment refines the protocol, with the steps and the stack
  growth of its usage record. -/
  refines : ∀ T ins c, Impl.dictSquash.build T ins = some c → c.Dynamic Squash.account dictSquash.atRun ins
  /-- The protocol has an outcome. -/
  inhabited : ∃ H xs b ys, (dictSquash H).pre xs ∧ (dictSquash H).rel b xs ys
  /-- The evaluator reproduces every outcome from some guide. -/
  total : ∀ H xs b ys, (dictSquash H).rel b xs ys →
    ∃ g w, answer H g xs = some w ∧ w.branch = b ∧ w.outputs = ys
  /-- The result on maps, under the runner's conditions. -/
  reading : ∀ H rc gas arena last start endRc endGas endArena out stop,
    (dictSquash H).rel 0 [[rc], [gas], [arena], [last]] [[endRc], [endGas], [endArena], [out, stop]] →
    Squash.Conditions H rc gas arena last start endRc out →
    ∃ u, Squash.Correct H start last out stop u ∧ endGas.val = gas.val + u.repeated * 4050 ∧
      endArena.val = arena.val + 3

theorem refines {T : Int} {ins : List RefExpr} {c : Compiled}
    (built : Impl.dictSquash.build T ins = some c) : c.Dynamic Squash.account dictSquash.atRun ins :=
  (Impl.build_sound built).2

/-! ## Standalone executions -/

/-- A complete execution of the built fragment in its own memory. The
protocol's usage explains its steps and its stack growth. -/
def Realized (xs : List Value) : Prop :=
  ∃ T rs c mem s t n, Impl.dictSquash.build T rs = some c ∧ c.Setting (dictSquash mem) rs mem s xs ∧
    RunS mem (fun r => InRange s.pc c.size r.pc ∧ r.ap < 2 ^ 64) n s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∃ b ys br k, c.branches[b]? = some br ∧ t.pc = br.exit.pc s.pc c.size ∧ t.ap = s.ap + k ∧ t.fp = s.fp ∧
      evalRefs mem t br.outs = some ys ∧ (dictSquash mem).rel b xs ys ∧ Squash.account mem xs b ys n k

private def refs : List RefExpr := [Direct.slot 0, Direct.slot 1, Direct.slot 2, Direct.slot 3]

private theorem realized {c : Compiled} {cells : List (Nat × Felt)} {t : Registers} {n : Nat}
    {xs : List Value} (built : Impl.dictSquash.build 1000 refs = some c)
    (setting : c.Setting (dictSquash (Direct.image c.code cells)) refs (Direct.image c.code cells) ⟨1, 200, 194⟩ xs)
    (small : 1 + c.size < 2 ^ 64)
    (run : RunS (Direct.image c.code cells) (fun r => InRange 1 c.size r.pc ∧ r.ap < 2 ^ 64) n ⟨1, 200, 194⟩ t)
    (exit : ¬ InRange 1 c.size t.pc) : Realized xs :=
  ⟨1000, refs, c, _, _, t, n, built, setting, run, exit,
    refines built 0 _ _ _ _ _ setting small (by decide) run exit⟩

local macro "squash_frame " cs:term:max " to " t:term:max " steps " n:term:max " typed " ty:term:max : tactic =>
  `(tactic| (
  refine realized (cells := $cs) (t := $t) (n := $n) rfl
    ⟨by unfold Loaded; decide +kernel, by decide, by decide, by decide +kernel, rfl, $ty,
      Direct.checkedCells_sound (by decide +kernel), fun _ => rfl⟩ (by decide +kernel) ?_ (by decide +kernel)
  derive_family (Direct.codeOf .dictSquash refs)))

set_option maxRecDepth 8192 in
/-- An empty dictionary in the only arena slot. -/
theorem witness_empty : Realized [[700], [1000], [723], [760]] := by
  squash_frame [
      (194, 700), (195, 1000), (196, 723), (197, 760), (200, 700), (201, 1000), (202, 723), (203, 760),
      (204, 194), (205, 7), (208, 740), (209, 1), (214, 740), (215, 1), (216, 702), (217, 760),
      (218, 760), (219, 206), (220, 34), (224, 800), (225, 702), (226, 800), (227, 800), (232, 702),
      (233, 1000), (234, 726), (235, 800), (236, 800), (720, 740), (721, 1), (723, 740), (724, 1),
      (725, 1), (740, 760), (741, 760)]
    to ⟨185, 237, 194⟩ steps 43 typed ⟨700, 1000, 723, 760, rfl⟩

set_option maxRecDepth 8192 in
/-- Two accesses of the key 5, first from 0 to 1 and then from 1 to 2. The
output is the single record `(5, 0, 2)` and one repeated access is refunded. -/
theorem witness_repeated : Realized [[700], [1000], [723], [766]] := by
  squash_frame [
      (194, 700), (195, 1000), (196, 723), (197, 766), (200, 700), (201, 1000), (202, 723), (203, 766),
      (204, 194), (205, 7), (207, 6), (208, 740), (209, 1), (214, 740), (215, 1), (216, 702),
      (217, 760), (218, 766), (219, 206), (220, 34), (221, 6), (222, 5), (224, 800), (225, 2),
      (226, 703), (227, 760), (228, 765), (229, 5), (230, 2), (231, 800), (233, 221), (234, 75),
      (241, 760), (242, 1), (243, 704), (245, 1), (246, 3), (248, 763), (249, 2), (250, 705), (251, 2),
      (252, 2), (253, 706), (254, 803), (255, 800), (256, 3), (257, 3), (258, 1), (259, 4050),
      (260, 706), (261, 5050), (262, 726), (263, 800), (264, 803), (702, 5), (705, 2), (720, 740),
      (721, 1), (723, 740), (724, 1), (725, 1), (740, 760), (741, 766), (760, 5), (762, 1), (763, 5),
      (764, 1), (765, 2), (800, 5), (802, 2)]
    to ⟨185, 265, 194⟩ steps 82 typed ⟨700, 1000, 723, 766, rfl⟩

theorem agree {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : Unit}
    (h : Declared p d ctx l) : Meaning p d ctx where
  nominal := h.1
  selected := h.2
  refines _ _ _ := refines
  inhabited :=
    let ⟨_, _, _, mem, _, _, _, _, setting, _, _, b, ys, _, _, _, _, _, _, _, rel, _⟩ := witness_empty
    ⟨mem, _, b, ys, setting.typed, rel⟩
  total _ _ _ _ := total
  reading _ _ _ _ _ _ _ _ _ _ _ rel ok :=
    let ⟨u, _, _, _, arena, gas, correct⟩ := Squash.dict_squash_correct rel ok
    ⟨u, correct, gas, arena⟩

/-- The layout family. -/
def family : Layout.Family where
  key := "dictSquash"
  names := [name]
  version := fun _ => version
  L := Unit
  deq := inferInstance
  specialize := fun p d ctx => match p.implFor d ctx with
    | some .dictSquash => some ()
    | _ => none
  Declared := Declared
  decidable := fun _ _ _ _ => inferInstance
  Meaning := fun p d ctx _ => Meaning p d ctx
  agree := agree

end HairyCairoChecker.Math.DictSquash
