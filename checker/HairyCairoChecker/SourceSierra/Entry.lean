import HairyCairoChecker.SourceSierra.ClaimMetered
import HairyCairoChecker.SourceSierra.Solve

/-!
# One entry

`checkShape` checks every call of an entry whose arguments have one shape: it places the arguments
in the Sierra signature, explores both sides, and compares each ending. `checkEntry` does so for all
shapes, and `entry_sound` concludes for every typed call.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra
open HairyCairoSpec.Sierra (RunContext)
open HairyCairoChecker.V1.Target (isRc isGas gasLeft widths unwrap)

/-! ## Placing the arguments -/

/-- The Sierra arguments: the range-check base and the gas counter where the signature wants them,
and the user's arguments in order. -/
def fill {α : Type} (p : V1.Sierra) (rc gas : α) : List Nat → List α → Option (List α)
  | [], [] => some []
  | [], _ :: _ => none
  | t :: ts, us => if isRc p t then (fill p rc gas ts us).map (rc :: ·)
    else if isGas p t then (fill p rc gas ts us).map (gas :: ·) else match us with
    | u :: us => (fill p rc gas ts us).map (u :: ·)
    | [] => none

variable {p : V1.Sierra}

theorem fill_map {α β : Type} (g : α → β) {rc gas : α} : ∀ {ts : List Nat} {us as : List α},
    fill p rc gas ts us = some as → fill p (g rc) (g gas) ts (us.map g) = some (as.map g)
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | t :: ts, us, as, h => by
    unfold fill at h ⊢
    split at h
    · next q =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [q, ite_true, fill_map g hx, Option.map_some, List.map_cons]
    · next q =>
      split at h
      · next r =>
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [q, r, Bool.false_eq_true, ite_false, ite_true, fill_map g hx, Option.map_some,
          List.map_cons]
      · next r =>
        cases us with
        | nil => cases h
        | cons u us =>
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [q, r, List.map_cons, fill_map g hx, Option.map_some]
          rfl

theorem fill_user {α : Type} {rc gas : α} : ∀ {ts : List Nat} {us as : List α},
    fill p rc gas ts us = some as →
      (ts.zip as).filterMap (fun x => if isRc p x.1 || isGas p x.1 then none else some x.2) = us
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | t :: ts, us, as, h => by
    unfold fill at h
    split at h
    · next q =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.zip_cons_cons, List.filterMap_cons, q, Bool.true_or, ite_true, fill_user hx]
    · next q =>
      split at h
      · next r =>
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.zip_cons_cons, List.filterMap_cons, r, Bool.or_true, ite_true, fill_user hx]
      · next r =>
        cases us with
        | nil => cases h
        | cons u us =>
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [List.zip_cons_cons, List.filterMap_cons, q, r, Bool.or_self,
            Bool.false_eq_true, ite_false, fill_user hx]

/-- The two values that the platform supplies are in their places. -/
theorem fill_implicit {α : Type} {rc gas : α} : ∀ {ts : List Nat} {us as : List α},
    fill p rc gas ts us = some as → ∀ (k t : Nat), ts[k]? = some t →
      (isRc p t = true → as[k]? = some rc) ∧
      (isRc p t = false → isGas p t = true → as[k]? = some gas)
  | [], _, _, _, _, _, h => by cases h
  | t :: ts, us, as, h, k, u, e => by
    unfold fill at h
    split at h
    · next q =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero => cases e; exact ⟨fun _ => rfl, fun no => by rw [q] at no; cases no⟩
      | succ k => exact fill_implicit hx k u e
    · next q =>
      split at h
      · next r =>
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        cases k with
        | zero => cases e; exact ⟨fun yes => absurd yes q, fun _ _ => rfl⟩
        | succ k => exact fill_implicit hx k u e
      · next r =>
        cases us with
        | nil => cases h
        | cons y us =>
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
          cases k with
          | zero => cases e; exact ⟨fun yes => absurd yes q, fun _ yes => absurd yes r⟩
          | succ k => exact fill_implicit hx k u e

/-! ## Sierra types of the arguments -/

/-- The cell is shown to be in the domain. -/
def cellOk (fs : List Fact) : Refine.TypedFlow.Cell → Term → Bool
  | .field, _ | .rc, _ => true
  | .word b, t => canonical fs t && atLeast fs (.sub (.num ((2 ^ b : Nat) - 1)) t)
  | .gas, t => canonical fs t && atLeast fs (.sub (.num ((2 ^ 64 : Nat) - 1)) t)
  | .divisor b _, t => canonical fs t && atLeast fs (.sub (.num ((2 ^ b : Nat) - 1)) t) &&
      apart fs t
  | .signed b, t => decide (b ≤ 128) &&
      atLeast fs (.sub t (.num (-Refine.TypedFlow.signedBound b))) &&
      atLeast fs (.sub (.num (Refine.TypedFlow.signedBound b - 1)) t)
  | .nonzero, t => apart fs t
  | .zero, t => vanishes fs t
  | .bit, t => vanishes fs t || vanishes fs (.sub t (.num 1))
  | _, _ => false

theorem cellOk_sound {w : World} {fs : List Fact} (h : Holds w fs)
    {c : Refine.TypedFlow.Cell} {t : Term}
    (ok : cellOk fs c t = true) : c.ok (Felt.ofInt (t.eval w)) := by
  cases c <;> simp only [cellOk, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at ok <;> simp only [Refine.TypedFlow.Cell.ok]
  case word b =>
    have a := (canonical_sound h ok.1).2
    have b := atLeast_sound h ok.2
    simp only [Term.eval] at b
    omega
  case gas =>
    have a := (canonical_sound h ok.1).2
    have b := atLeast_sound h ok.2
    simp only [Term.eval] at b
    omega
  case divisor b _ =>
    have a := (canonical_sound h ok.1.1).2
    have b := atLeast_sound h ok.1.2
    simp only [Term.eval] at b
    refine ⟨Nat.pos_of_ne_zero fun z => apart_sound h ok.2 (Fin.ext z), by omega⟩
  case signed b =>
    have a := atLeast_sound h ok.1.2
    have c := atLeast_sound h ok.2
    simp only [Term.eval] at a c
    rw [Refine.TypedFlow.signed_roundtrip ok.1.1 (by omega) (by omega)]
    omega
  case nonzero => exact apart_sound h ok
  case zero => exact vanishes_sound h ok
  case bit =>
    refine ok.imp (vanishes_sound h) fun e => ?_
    exact (ofInt_eq_iff.mpr (vanishes_sound h e)).trans rfl

/-- `cellOk` for the cells of a value. -/
def cellsOk (fs : List Fact) : List Refine.TypedFlow.Cell → Cells → Bool
  | [], [] => true
  | c :: cs, t :: ts => cellOk fs c t && cellsOk fs cs ts
  | _, _ => false

theorem cellsOk_sound {w : World} {fs : List Fact} (h : Holds w fs) :
    ∀ {cs : List Refine.TypedFlow.Cell} {ts : Cells}, cellsOk fs cs ts = true →
      Refine.TypedFlow.Good cs (cellsDen w ts)
  | [], [], _ => .nil
  | [], _ :: _, e | _ :: _, [], e => by cases e
  | _ :: _, _ :: _, e => by
    simp only [cellsOk, Bool.and_eq_true] at e
    exact .cons (cellOk_sound h e.1) (cellsOk_sound h e.2)

/-- `VariantOK` on terms: the tag and the payload fit one of the three variants. -/
def variantOk (fs : List Fact) (s x y : Term) : Bool :=
  (vanishes fs (.sub s (.num 5)) && vanishes fs x) || vanishes fs (.sub s (.num 3)) ||
    (vanishes fs (.sub s (.num 1)) && vanishes fs x && vanishes fs y)

theorem variantOk_sound {w : World} {fs : List Fact} (h : Holds w fs) {s x y : Term}
    (ok : variantOk fs s x y = true) : Refine.TypedFlow.VariantOK (Felt.ofInt (s.eval w))
      (Felt.ofInt (x.eval w)) (Felt.ofInt (y.eval w)) := by
  have tag : ∀ {k : Int}, vanishes fs (.sub s (.num k)) = true →
      Felt.ofInt (s.eval w) = Felt.ofInt k := fun e => ofInt_eq_iff.mpr (vanishes_sound h e)
  simp only [variantOk, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with (⟨a, b⟩ | a) | ⟨⟨a, b⟩, c⟩
  · exact .inl ⟨tag a, vanishes_sound h b⟩
  · exact .inr (.inl (tag a))
  · exact .inr (.inr ⟨tag a, vanishes_sound h b, vanishes_sound h c⟩)

/-- The arguments are shown to have the declared types. Of the types with a relation between their
cells only the enum and the divisor with two limbs are accepted. -/
def argsOk (fs : List Fact) : List Refine.TypedFlow.Ty → List Cells → Bool
  | [], [] => true
  | .mk _ cs :: ts, v :: vs => cellsOk fs cs v && argsOk fs ts vs
  | .variant id bits :: ts, [s, x, y] :: vs =>
    cellsOk fs (Refine.TypedFlow.Ty.variant id bits).cells [s, x, y] && variantOk fs s x y &&
      argsOk fs ts vs
  | .divisor256 id :: ts, [x, y] :: vs =>
    cellsOk fs (Refine.TypedFlow.Ty.divisor256 id).cells [x, y] && canonical fs x && canonical fs y &&
      atLeast fs (.sub (.add x y) (.num 1)) && argsOk fs ts vs
  | _, _ => false

theorem argsOk_sound {w : World} {fs : List Fact} (h : Holds w fs) :
    ∀ {ts : List Refine.TypedFlow.Ty} {vs : List Cells}, argsOk fs ts vs = true →
      Refine.TypedFlow.Typed ts (vs.map (cellsDen w))
  | [], [], _ => .nil
  | [], _ :: _, e => by cases e
  | t :: _, [], e => by cases t <;> cases e
  | t :: _, v :: _, e => by
    cases t with
    | mk tag cs =>
      simp only [argsOk, Bool.and_eq_true] at e
      exact .cons (cellsOk_sound h e.1) (argsOk_sound h e.2)
    | variant id bits =>
      match v, e with
      | [], e | [_], e | [_, _], e | _ :: _ :: _ :: _ :: _, e => cases e
      | [s, x, y], e =>
        simp only [argsOk, Bool.and_eq_true] at e
        exact .cons ⟨cellsOk_sound h e.1.1, variantOk_sound h e.1.2⟩ (argsOk_sound h e.2)
    | divisor256 id =>
      match v, e with
      | [], e | [_], e | _ :: _ :: _ :: _, e => cases e
      | [x, y], e =>
        simp only [argsOk, Bool.and_eq_true] at e
        have a := (canonical_sound h e.1.1.1.2).2
        have b := (canonical_sound h e.1.1.2).2
        have c := atLeast_sound h e.1.2
        simp only [Term.eval] at c
        refine .cons ⟨cellsOk_sound h e.1.1.1.1, ?_⟩ (argsOk_sound h e.2)
        simp only [Refine.TypedFlow.part, HairyCairoSpec.Sierra.wideValue, cellsDen, words, List.map_cons, List.map_nil,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        omega
    | _ => cases e

/-! ## Comparing one ending -/

/-- `selector` on terms. -/
def selectorTerm (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) (outs : List Cells) : Term :=
  match f.rets.getLast?, outs.getLast? with
  | some t, some v => if (valueSize p mode f t).isSome then v.headD (.num 0) else .num 0
  | _, _ => .num 0

/-- `results` on terms. -/
def returnedCells (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) (outs : List Cells) : Cells :=
  (f.rets.zip outs).flatMap fun x =>
    if isRc p x.1 || isGas p x.1 then [] else match valueSize p mode f x.1 with
      | some n => x.2.drop (x.2.length - n)
      | none => x.2

theorem selectorTerm_den (w : World) (mode : Semantic.Mode) (f : SFunc) (outs : List Cells) :
    selector p mode f (outs.map (cellsDen w)) =
      Felt.ofInt ((selectorTerm p mode f outs).eval w) := by
  unfold selector selectorTerm
  rw [List.getLast?_map]
  cases f.rets.getLast? <;> cases outs.getLast? <;> simp only [Option.map_none, Option.map_some]
  case some.some t v =>
    split
    · cases v <;> rfl
    · rfl
  all_goals rfl

theorem returnedCells_den (w : World) (mode : Semantic.Mode) (f : SFunc) (outs : List Cells) :
    results p mode f (outs.map (cellsDen w)) = cellsDen w (returnedCells p mode f outs) := by
  unfold results returnedCells
  generalize f.rets = rets
  induction rets generalizing outs with
  | nil => rfl
  | cons t ts ih => cases outs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih, cellsDen,
        SV.words_append]
      congr 1
      split
      · rfl
      · unfold unwrap
        cases valueSize p mode f t <;> simp only [words, List.length_map, List.map_drop]

/-- The heap holds the words of the panic, and the last two cells point at them. -/
def showsWords (fs : List Fact) (heap : List Stored) (cells : Cells) (d : List Term) : Bool :=
  match cells.reverse with
  | b :: a :: _ => decide (d.length < 2 ^ 64) && vanishes fs (.sub b (.add a (.num (d.length : Nat)))) &&
      heap.any fun h => vanishes fs (.sub a h.start) && sameCells fs h.cells d
  | _ => false

theorem showsWords_sound {full : Prop} {H : RunContext} {w : World} {fs : List Fact}
    {heap : List Stored} (k : Known full H w fs heap) {cells : Cells} {d : List Term}
    (ok : showsWords fs heap cells d = true) (f : full) :
    PanicWords H.heap (cellsDen w cells) (words w d) := by
  unfold showsWords at ok
  split at ok
  case h_2 => cases ok
  next b a front rev =>
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨few, last⟩, h, m, start, same⟩ := ok
  have e : cells = front.reverse ++ [a, b] := by
    rw [← List.reverse_reverse cells, rev]; simp
  refine ⟨?_, cellsDen w front.reverse, Felt.ofInt (a.eval w), Felt.ofInt (b.eval w), ?_, ?_, ?_⟩
  · rw [words, List.length_map, PRIME_eq]; omega
  · rw [e]; exact SV.words_append
  · rw [ofInt_eq_iff.mpr (vanishes_sound k.1 last)]
    simp only [Term.eval, ofInt_add, Felt.ofInt_natCast, words, List.length_map]
  · intro i x at_
    rw [← show cellsDen w h.cells = words w d from sameCells_sound k.1 same] at at_
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans at_)
    rw [ofInt_eq_iff.mpr (vanishes_sound k.1 start)]
    exact k.2 h m f i t ht

/-- Runs the source to its end after the entry has returned. -/
def finish (P : Cairo.Program) (fs : List Fact) (c : SCfg) : Option SEnd :=
  match c.ending? with
  | some e => some e
  | none => match c.step P fs [] with
    | .go c => c.ending?
    | _ => none

/-- **One ending is right**: it has the declared sizes, and the Sierra cells show what the source
shows. Only a program with a gas counter may run out of gas, and then the counter was followed. -/
def endingOk (p : V1.Sierra) (mode : Semantic.Mode) (metered : Bool) (price : Nat) (f : SFunc)
    (d : Cairo.Decl) (a : Alt) (e : SEnd) : Bool :=
  let sel := selectorTerm p mode f a.outs
  a.outs.map List.length == widths p f && match e.focus with
    | .give (.val v) => vanishes a.facts sel &&
        sameCells a.facts (returnedCells p mode f a.outs)
          (SV.cellsAll d.refs e.env ++ SV.cells d.out v)
    | .stop w => decide (mode = .family) && vanishes a.facts (.sub sel (.num 1)) &&
        showsWords a.facts a.heap a.outs.flatten w
    | .out => (metered && decide (1 ≤ price) && a.purse.any (fun x => decide (x.2 ≤ (share : Int))) &&
        spentFocus a.ending.focus) && decide (mode = .family) && vanishes a.facts (.sub sel (.num 1)) &&
        showsWords a.facts a.heap a.outs.flatten [message "Out of gas"]
    | _ => false

/-- The outcome that an ending describes. -/
def SEnd.shownAs (w : World) (e : SEnd) : Option Cairo.Ending :=
  match e.focus with
  | .give (.val v) => some (.returned (v.den w) (SV.dens w e.env))
  | .stop d => some (.panicked (words w d))
  | .out => some .outOfGas
  | _ => none

theorem endingOk_sound {full : Prop} {H : RunContext} {w : World} {mode : Semantic.Mode}
    {metered : Bool} {price : Nat} {f : SFunc} {d : Cairo.Decl} {a : Alt} {e : SEnd}
    (k : Known full H w a.facts a.heap) (ok : endingOk p mode metered price f d a e = true) :
    (a.outs.map (cellsDen w)).map List.length = widths p f ∧
    ∃ x g, SEnd.shownAs w e = some x ∧ (x = .outOfGas → metered = true ∧ 1 ≤ price ∧
        spentFocus a.ending.focus = true ∧ ∃ i rise, a.purse = some (i, rise) ∧ rise ≤ (share : Int)) ∧
      ((f.rets.all fun t => !isGas p t) = true → g = 0) ∧
      Reads full p mode f H.heap (a.outs.map (cellsDen w)) (shown d ⟨x, g⟩) := by
  simp only [endingOk, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨sizes, ok⟩ := ok
  refine ⟨?_, ?_⟩
  · rw [← sizes, List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp, cellsDen, words,
      List.length_map]
  · split at ok
    · next v at_ =>
      simp only [Bool.and_eq_true] at ok
      refine ⟨.returned (v.den w) (SV.dens w e.env), _, by simp only [SEnd.shownAs, at_], nofun,
        fun gas => gasLeft_none gas (a.outs.map (cellsDen w)), ?_⟩
      have r := Reads.returned (full := full) (heap := H.heap)
        (((selectorTerm_den w mode f a.outs).trans (vanishes_sound k.1 ok.1)))
      rw [returnedCells_den, sameCells_sound k.1 ok.2, cellsDen, SV.words_append,
        SV.cellsAll_den, SV.cells_den] at r
      exact r
    · next v at_ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      refine ⟨.panicked (words w v), _, by simp only [SEnd.shownAs, at_], nofun,
        fun gas => gasLeft_none gas (a.outs.map (cellsDen w)),
        .panicked ok.1.1 ?_ fun fl => ?_⟩
      · rw [selectorTerm_den]
        exact (ofInt_eq_iff.mpr (vanishes_sound k.1 ok.1.2)).trans rfl
      · have := showsWords_sound k ok.2 fl
        rw [cellsDen, words, List.map_flatten] at this
        exact this
    · next at_ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at ok
      obtain ⟨⟨⟨⟨m, one⟩, x, some_, small⟩, spent⟩, _⟩ := ok.1.1
      refine ⟨.outOfGas, _, by simp only [SEnd.shownAs, at_], fun _ => ⟨m, one, spent, x.1, x.2, some_, small⟩,
        fun gas => gasLeft_none gas (a.outs.map (cellsDen w)),
        .panicked ok.1.1.2 ?_ fun fl => ?_⟩
      · rw [selectorTerm_den]
        exact (ofInt_eq_iff.mpr (vanishes_sound k.1 ok.1.2)).trans rfl
      · have := showsWords_sound k ok.2 fl
        rw [cellsDen, words, List.map_flatten, message_eval] at this
        exact this
    · cases ok

/-! ## The source run of a call -/

/-- The run that `Behaves` speaks about, without fuel. -/
noncomputable def start (P : Cairo.Program) (i : Cairo.Invocation) : Run := fun cut =>
  Cairo.den P cut (.call i.entry (i.args.map .lit) (Cairo.Place.slots 0 i.refs.length)) ⟨i.refs, 0⟩

theorem behaves_of_run {P : Cairo.Program} {i : Cairo.Invocation} {r : Cairo.Res Cairo.Opd}
    {e : Option Cairo.Ending} {τ : Cairo.Tariff} (runs : τ.refuses i = false)
    (run : start P i (τ.cut i) = r) (ending : r.ending? = some e) : Cairo.Behaves P τ i e := by
  obtain ⟨N, hN⟩ := Cairo.den_limit P (τ.cut i)
    (.call i.entry (i.args.map .lit) (Cairo.Place.slots 0 i.refs.length)) ⟨i.refs, 0⟩
  exact .done N e runs (by
    rw [show Cairo.exec P (τ.cut i) N i = r from (hN N (Nat.le_refl _)).trans run]
    exact ending)

theorem read_slots (l : List Cairo.Val) : ∀ (vs : List Cairo.Val),
    Cairo.Place.readAll (l ++ vs) (Cairo.Place.slots l.length vs.length) = some vs
  | [] => rfl
  | v :: vs => by
    have := read_slots (l ++ [v]) vs
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at this
    simp only [List.length_cons, Cairo.Place.slots, Cairo.Place.readAll, Cairo.Place.read, this,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rfl

/-- The entry as the machine sees it: the function is entered, and its caller holds the `ref`
arguments. -/
def outer (d : Cairo.Decl) (e : Nat) (vals : List SV) : SCfg :=
  ⟨.enter e, [.leave d (vals.drop d.args.length) (Cairo.Place.slots 0 d.refs.length)], vals⟩

theorem outer_start {P : Cairo.Program} {i : Cairo.Invocation} {d : Cairo.Decl} {w : World}
    {vals : List SV} (known : P[i.entry]? = some d)
    (ta : Cairo.Ty.hasAll d.args i.args = true) (tr : Cairo.Ty.hasAll d.refs i.refs = true)
    (same : SV.dens w vals = i.args ++ i.refs) (cut : Option Nat) :
    start P i cut = ((outer d i.entry vals).den w 0).den P cut := by
  have la := Cairo.Ty.hasAll_length ta
  have lr := Cairo.Ty.hasAll_length tr
  have refs : SV.dens w (vals.drop d.args.length) = i.refs := by
    rw [SV.dens_eq, List.map_drop, ← SV.dens_eq, same, ← la, List.drop_left]
  have := call_lits (P := P) (cut := cut) (fs := []) (s := ⟨i.refs, 0⟩) (vs := i.args) known
    (read_slots [] i.refs) (by rw [ta, tr]; rfl)
  simp only [outer, SCfg.den, SFocus.den, SFrame.dens, List.map_cons, List.map_nil, SFrame.den,
    same, refs, ← lr]
  exact this

/-! ## One shape -/

/-- How a run may end, with or without a gas counter. -/
def Ends (metered : Bool) (price : Nat) (P : Cairo.Program) (i : Cairo.Invocation) (x : Cairo.Ending) :
    Prop :=
  if metered then EndsMetered P price i x else Cairo.Behaves P .free i (some x)

/-- The claim for one call with a base for the range-check segment. -/
def CallRight (cx : Context) (mode : Semantic.Mode) (f : SFunc) (d : Cairo.Decl)
    (i : Cairo.Invocation) (rc : Nat) : Prop :=
  ∃ args, fill cx.p [Felt.ofNat' rc] [Felt.ofNat' i.gas] (f.params.map Prod.snd)
      (userArgs d i) = some args ∧
    Automatic.Admissible cx.p f args ∧ ∀ (full : Prop) (H : RunContext) (vs : List Sierra.Value),
      Refine.Returns (recorded full cx.p cx.md) H f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) args) vs →
      vs.map List.length = widths cx.p f ∧ ∃ x g, Ends cx.metered cx.price cx.P i x ∧
        ((f.rets.all fun t => !isGas cx.p t) = true → g = 0) ∧
        Reads full cx.p mode f H.heap vs (shown d ⟨x, g⟩)

/-- The cells of the user's arguments of a shape. -/
def shapeArgs (d : Cairo.Decl) (vals : List SV) : List Cells :=
  ((d.args ++ d.refs).zip vals).map fun x => SV.cells x.1 x.2

theorem shapeArgs_den {d : Cairo.Decl} {w : World} {vals : List SV} {i : Cairo.Invocation}
    (same : SV.dens w vals = i.args ++ i.refs) :
    (shapeArgs d vals).map (cellsDen w) = userArgs d i := by
  unfold shapeArgs userArgs
  rw [← same, SV.dens_eq, List.zip_map_right, List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => SV.cells_den x.1 x.2

/-- What holds at the start: the shape of the arguments, and the range of the gas counter. The base
of the range-check segment is the variable after those of the shape, and the counter the next one. -/
def shapeFacts (s : Shape) : List Fact :=
  .nonneg (.var (s.ints + 1)) :: .nonneg (.sub (.num (2 ^ 64 - 1)) (.var (s.ints + 1))) :: s.facts

/-- The position of the gas counter in the parameters. -/
def gasAt (cx : Context) (f : SFunc) : Option Nat :=
  if cx.metered then (f.params.map Prod.snd).findIdx? fun t => !isRc cx.p t && isGas cx.p t else none

/-- What a check of a shape decides. -/
structure ShapeCheck (cx : Context) (mode : Semantic.Mode) (f : SFunc) (d : Cairo.Decl) (e : Nat)
    (s : Shape) (args : List Cells) (alts : List Alt) : Prop where
  /-- The arguments of the Sierra call. -/
  placed : fill cx.p [.var s.ints] [.var (s.ints + 1)] (f.params.map Prod.snd)
    (shapeArgs d s.vals) = some args
  /-- They have the declared types. -/
  typed : ((Automatic.inputDomains cx.p f).any fun ts => argsOk (shapeFacts s) ts args) = true
  /-- The endings are complete. -/
  right : Point.Right cx
    { ints := s.ints + 2, facts := shapeFacts s, pc := f.entry, names := f.params.map Prod.fst,
      params := args, fn := some (.fn e, s.vals), alts, purse := gasAt cx f }
  /-- Each ending is right. -/
  endings : (alts.all fun a => (finish cx.P a.facts (resumeAt (outer d e s.vals) a.ending
    (some (.fn e, s.vals)))).any fun x => endingOk cx.p mode cx.metered cx.price f d a x) = true

theorem finish_sound {P : Cairo.Program} {w : World} {fs : List Fact} (h : Holds w fs) {c : SCfg}
    {e : SEnd} (ok : finish P fs c = some e) (v : Nat) (cut : Option Nat) :
    (c.den w v).den P cut = e.den w v ∧ (e.den w v).visits = some v := by
  unfold finish at ok
  split at ok
  · next q => cases ok; exact SCfg.ending_sound q w v
  · split at ok
    · next c' q =>
      have step := SCfg.step_sound (P := P) (cut := cut) h (hints := []) c v
      rw [q] at step
      rw [show (c.den w v).den P cut = _ from step]
      exact SCfg.ending_sound ok w v
    · cases ok

/-- The ending of the whole run. -/
theorem shownAs_ending {w : World} {e : SEnd} {x : Cairo.Ending} (h : SEnd.shownAs w e = some x)
    (v : Nat) : (e.den w v).ending? = some (some x) := by
  obtain ⟨f, env⟩ := e
  unfold SEnd.shownAs at h
  split at h <;> cases h
  · next q => simp only at q; subst q; rfl
  · next q => simp only at q; subst q; rfl
  · next q => simp only at q; subst q; rfl

theorem shownAs_ends {w : World} {e : SEnd} {x : Cairo.Ending} (h : SEnd.shownAs w e = some x) :
    x ≠ .diverged := by
  unfold SEnd.shownAs at h
  split at h <;> cases h <;> exact nofun

theorem withins_drop {n : Nat} : ∀ {k : Nat} {vs : List SV}, SV.withins n vs = true →
    SV.withins n (vs.drop k) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | k + 1, v :: vs, h => by
    simp only [SV.withins, Bool.and_eq_true] at h
    exact withins_drop (k := k) h.2

/-- **A checked shape is right for each of its calls.** -/
theorem ShapeCheck.sound {cx : Context} {mode : Semantic.Mode} {f : SFunc} {d : Cairo.Decl}
    {i : Cairo.Invocation} {s : Shape} {args : List Cells} {alts : List Alt} {w : World}
    (c : ShapeCheck cx mode f d i.entry s args alts) (known : cx.P[i.entry]? = some d)
    (low : i.gas < 2 ^ 64) (ta : Cairo.Ty.hasAll d.args i.args = true)
    (tr : Cairo.Ty.hasAll d.refs i.refs = true)
    (scope : (s.facts.all fun x => x.term.below s.ints) = true)
    (vals : SV.withins s.ints s.vals = true) (holds : Holds w s.facts)
    (same : SV.dens w s.vals = i.args ++ i.refs) (rc : Nat) : CallRight cx mode f d i rc := by
  -- Two more variables hold the base of the range-check segment and the gas counter.
  let u := World.put (World.put w s.ints rc) (s.ints + 1) i.gas
  have old : ∀ j < s.ints, w j = u j := fun j lt =>
    (World.put_old w s.ints rc j lt).trans (World.put_old _ (s.ints + 1) i.gas j (by omega))
  have base : u s.ints = rc :=
    (World.put_old (World.put w s.ints rc) (s.ints + 1) i.gas s.ints (by omega)).symm.trans
      (World.put_new w s.ints rc)
  have counter : u (s.ints + 1) = i.gas := World.put_new _ _ _
  have holds : Holds u (shapeFacts s) := by
    intro x m
    simp only [shapeFacts, List.mem_cons] at m
    rcases m with rfl | rfl | m
    · simp only [Fact.holds, Term.eval, counter]; omega
    · simp only [Fact.holds, Term.eval, counter]; omega
    · exact Holds.agree old scope holds x m
  have same : SV.dens u s.vals = i.args ++ i.refs := (SV.dens_congr old vals).symm.trans same
  have placed := fill_map (cellsDen u) c.placed
  rw [show cellsDen u [.var s.ints] = [Felt.ofNat' rc] by
      simp only [cellsDen, words, List.map_cons, List.map_nil, Term.eval, base, Felt.ofInt_natCast],
    show cellsDen u [.var (s.ints + 1)] = [Felt.ofNat' i.gas] by
      simp only [cellsDen, words, List.map_cons, List.map_nil, Term.eval, counter,
        Felt.ofInt_natCast], shapeArgs_den same] at placed
  refine ⟨_, placed, ?_, fun full H vs run => ?_⟩
  · obtain ⟨ts, dom, ok⟩ := Option.any_eq_true .. |>.mp c.typed
    exact ⟨ts, dom, argsOk_sound holds ok⟩
  -- The counter at the start is the one of the call.
  let point : Point :=
    { ints := s.ints + 2, facts := shapeFacts s, pc := f.entry, names := f.params.map Prod.fst,
      params := args, fn := some (.fn i.entry, s.vals), alts, purse := gasAt cx f }
  have owes : point.start.Owes cx.price u 0 i.gas i.gas := by
    intro q e
    obtain ⟨n, at_, e⟩ := Option.bind_eq_some_iff.mp e
    change gasAt cx f = some n at at_
    unfold gasAt at at_
    split at at_
    case isFalse => cases at_
    obtain ⟨lt, ok, _⟩ := List.findIdx?_eq_some_iff_getElem.mp at_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    have cell := (fill_implicit c.placed n _ (List.getElem?_eq_getElem lt)).2 ok.1 ok.2
    change (match args[n]? with | some [x] => some (Purse.mk x 0) | _ => none) = some q at e
    rw [cell] at e
    cases e
    have value : (Purse.mk (.var (s.ints + 1)) 0).value u = i.gas := by
      simp only [Purse.value, Term.eval, counter, Felt.ofInt_natCast]
      exact Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)
    rw [value]; exact Owed.start
  obtain ⟨r, ⟨a, am, u', v, keep, k, rfl, rfl, after⟩, sh⟩ := Goal.all_runs (c.right full H)
    (w := (u, 0, i.gas, i.gas)) ⟨⟨holds, nofun⟩, owes⟩ (vs := vs) (by
      show Refine.Returns _ _ f.entry ((Refine.Env.ofList (f.params.map Prod.fst) args).map _) _
      rw [Refine.Env.ofList, map_set_all]; exact run)
  have fin := List.all_eq_true.mp c.endings a am
  obtain ⟨e, he, ok⟩ := Option.any_eq_true .. |>.mp fin
  have ends := fun cut => finish_sound k.1 he v cut
  obtain ⟨sizes, x, g, shown_, paid, gasless, reads⟩ := endingOk_sound k ok
  refine ⟨sizes, x, g, ?_, gasless, reads⟩
  have keep' : ∀ j < s.ints, u j = u' j := fun j h => keep j (Nat.lt_add_right 2 h)
  have whole := back_shows (P := cx.P) (src := outer d i.entry s.vals) (r := e.den u' v) rfl sh rfl
    (List.map_congr_left fun x m => ?_) (Shows.congr (fun cut => (ends cut).1)
      (ending_shows e u' v (ends none).2))
  · have last := shownAs_ending shown_ v
    unfold Shows at whole
    split at whole
    · next n q =>
      have at_ := (ends none).2
      rw [q] at last at_; cases last; cases at_
      obtain ⟨m, one, spent, j, rise, some_, small⟩ := paid rfl
      have owed := after j rise some_
      rw [spent_den, spent] at owed
      simp only [Ends, m, ite_true]
      exact .inr ⟨rfl, v, behaves_of_run (τ := stopAt v) rfl
        ((outer_start known ta tr same (some v)).trans whole.2) rfl, owed.short low small one⟩
    · obtain ⟨_, _, _, all⟩ := whole
      have free : Cairo.Behaves cx.P .free i (some x) := behaves_of_run (τ := .free) rfl
        ((outer_start known ta tr same none).trans (all none nofun)) last
      unfold Ends
      split
      · exact .inl ⟨free, shownAs_ends shown_⟩
      · exact free
  · cases List.mem_singleton.mp m
    exact SFrame.den_congr keep' (withins_drop vals)

end HairyCairoChecker.V1.SourceSierra
