import HairyCairoChecker.SourceSierra.Complete
import HairyCairoSpec.Contract.Action

/-!
# The source of an entry point on symbolic cells

A list that a caller or the host chose has no known length. It is a variable of its own, and a piece `rest i k`
is the list `i` without its first `k` cells. What a path knows of the list is a set of `Elem`s: the cell at a
position, or that the list ends there. The code finds them out when it takes a cell from the array, and the
source then uses them. The source itself never opens a list: calldata that the code does not look at is a
reason to refuse it. See docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoChecker.V1.Contract

open HairyCairoSpec HairyCairoSpec.SourceSierra HairyCairoSpec.Contract
open HairyCairoSpec.EndToEnd (Trace Request Reply)
open HairyCairoChecker.V1.SourceSierra

/-! ## Lists -/

/-- Values of the lists. -/
abbrev Lists := Nat → List Felt

/-- A piece of a list. -/
inductive Piece where
  /-- One cell. -/
  | cell (t : Term)
  /-- The list `i` from position `k` on. -/
  | rest (i k : Nat)

/-- The cells of a piece. -/
def Piece.den (w : World) (l : Lists) : Piece → List Felt
  | .cell t => [Felt.ofInt (t.eval w)]
  | .rest i k => (l i).drop k

/-- The cells of pieces. -/
def dens (w : World) (l : Lists) : List Piece → List Felt
  | [] => []
  | p :: ps => p.den w l ++ dens w l ps

/-- Variables below `n` and lists below `m`. -/
def Piece.within (n m : Nat) : Piece → Bool
  | .cell t => t.below n
  | .rest i _ => decide (i < m)

/-- Two values of the variables that a path has. -/
structure Agree (n m : Nat) (w w' : World) (l l' : Lists) : Prop where
  /-- The integers. -/
  ints : ∀ i < n, w i = w' i
  /-- The lists. -/
  lists : ∀ i < m, l i = l' i

variable {n m : Nat} {w w' : World} {l l' : Lists}

theorem Agree.refl : Agree n m w w l l := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem dens_agree (a : Agree n m w w' l l') : ∀ {ps : List Piece}, ps.all (Piece.within n m) = true →
    dens w l ps = dens w' l' ps
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [dens, dens_agree a h.2]
    congr 1
    cases p with
    | cell t => simp only [Piece.den, Term.eval_congr a.ints h.1]
    | rest i k => simp only [Piece.den, a.lists i (of_decide_eq_true h.1)]

theorem dens_cells : ∀ ts : List Term, dens w l (ts.map .cell) = words w ts
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, dens, Piece.den, dens_cells ts]; rfl

/-- What is known of a list at a position. -/
structure Elem where
  /-- The list. -/
  list : Nat
  /-- The position. -/
  pos : Nat
  /-- The cell, or nothing if the list ends there or before. -/
  cell : Option Term

/-- The meaning. -/
def Elem.holds (w : World) (l : Lists) (e : Elem) : Prop := match e.cell with
  | some t => (l e.list)[e.pos]? = some (Felt.ofInt (t.eval w))
  | none => (l e.list).length ≤ e.pos

/-- The first cell of a list. -/
inductive Pull where
  /-- It is empty. -/
  | empty
  /-- A cell, and what follows. -/
  | cell (t : Term) (ps : List Piece)
  /-- Not known. -/
  | unknown

/-- Takes the first cell. -/
def pull (es : List Elem) : List Piece → Pull
  | [] => .empty
  | .cell t :: ps => .cell t ps
  | .rest i k :: ps => match es.find? fun e => e.list == i && e.pos == k with
    | some ⟨_, _, some t⟩ => .cell t (.rest i (k + 1) :: ps)
    | some ⟨_, _, none⟩ => pull es ps
    | none => .unknown

theorem pull_sound {es : List Elem} (h : ∀ e ∈ es, e.holds w l) : ∀ {ps : List Piece}, match pull es ps with
    | .empty => dens w l ps = []
    | .cell t rest => dens w l ps = Felt.ofInt (t.eval w) :: dens w l rest
    | .unknown => True
  | [] => rfl
  | .cell t :: ps => rfl
  | .rest i k :: ps => by
    have ih := pull_sound h (ps := ps)
    simp only [pull]
    cases found : es.find? fun e => e.list == i && e.pos == k with
    | none => trivial
    | some e =>
      have ok := List.find?_some found
      have here := h _ (List.mem_of_find?_eq_some found)
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨a, b, c⟩ := e
      obtain ⟨rfl, rfl⟩ := ok
      cases c with
      | some t =>
        obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp here
        simp only [dens, Piece.den]
        rw [List.drop_eq_getElem_cons lt, at_, List.cons_append]
      | none =>
        have none : (l a).drop b = [] := List.drop_eq_nil_of_le here
        simp only [dens, Piece.den, none, List.nil_append]
        exact ih

/-! ## Where the source is -/

/-- The position in an entry point. -/
inductive Src where
  /-- At an action, with a frame and an input. -/
  | act (a : Act) (env : List SV) (inp : List Piece)
  /-- Inside a pure expression. -/
  | run (c : SCfg) (next : Act) (inp : List Piece)
  /-- At the end, with a result or with panic data. -/
  | over (ok : Bool) (data : List Piece)

/-- An ending with this data. -/
def final (ok : Bool) (d : List Felt) : Final := if ok then .returned d else .panicked d

/-- What the source shows from there. The number of gas sites passed does not matter. -/
def Src.Shows (hash : Hash) (P : Cairo.Program) (w : World) (l : Lists) : Src → Trace Request Reply → Final → Prop
  | .act a env inp, t, r => a.Shows hash P (SV.dens w env) (dens w l inp) t r
  | .run c next inp, t, r => ∀ v, match (c.den w v).den P none with
    | .ok o s => ∃ x, o.force s.env = some x ∧ next.Shows hash P (s.env ++ [x]) (dens w l inp) t r
    | .halt (.panic d) _ => t = [] ∧ r = .panicked d
    | _ => False
  | .over ok d, t, r => t = [] ∧ r = final ok (dens w l d)

/-- All variables and lists are in scope. -/
def Src.within (n m : Nat) : Src → Bool
  | .act _ env inp => SV.withins n env && inp.all (Piece.within n m)
  | .run c _ inp => c.within n && inp.all (Piece.within n m)
  | .over _ d => d.all (Piece.within n m)

theorem Src.shows_agree {hash : Hash} {P : Cairo.Program} (a : Agree n m w w' l l') {s : Src} (h : s.within n m = true)
    {t : Trace Request Reply} {r : Final} : s.Shows hash P w l t r ↔ s.Shows hash P w' l' t r := by
  cases s with
  | act b env inp =>
    simp only [within, Bool.and_eq_true] at h
    simp only [Shows, SV.dens_congr a.ints h.1, dens_agree a h.2]
  | run c next inp =>
    simp only [within, Bool.and_eq_true] at h
    simp only [Shows, SCfg.den_congr a.ints h.1, dens_agree a h.2]
  | over ok d => simp only [Shows, dens_agree a h]

/-- A step of the source. -/
inductive Next where
  /-- It goes on there. -/
  | go (s : Src)
  /-- The facts do not decide this test. -/
  | ask (f : Fact)
  /-- No rule applies. -/
  | refuse (why : String)

/-- A constant as a piece. -/
def Piece.word (x : Felt) : Piece := .cell (.num (x.val : Nat))

theorem dens_word (x : Felt) : dens w l [.word x] = [x] := by
  simp only [Piece.word, dens, Piece.den, List.append_nil, List.cons.injEq, and_true]
  exact ofInt_val x

/-- A cell below a bound, or not, or a question. -/
def small (fs : List Fact) (t : Term) (hi : Int) (yes no : Src) : Next :=
  if canonical fs t then
    if atLeast fs (.sub (.num hi) t) then .go yes
    else if atLeast fs (.sub (.sub t (.num hi)) (.num 1)) then .go no
    else .ask (.nonneg (.sub (.num hi) t))
  else .refuse "a cell without a range"

/-- Reads a cell as a value of the kind. -/
def readCell (fs : List Fact) (k : Kind) (t : Term) (yes : SV → Src) (no : Src) : Next :=
  match k with
  | .felt => .go (yes (.felt t))
  | .int ty => if ty.lo = 0 then small fs t ty.hi (yes (.int ty t)) no else .refuse "a signed integer"
  | .bool => if apart fs t then .go (yes (SV.bool true)) else if vanishes fs t then .go (yes (SV.bool false))
      else .ask (.differ t)
  | .address => small fs t (2 ^ 251 - 1) (yes (.tup [.felt t])) no

/-- The address of a map entry from the cells of its keys, if the code computed it. -/
abbrev Lookup := Felt → List Term → Option Term

/-- The cell of a place. -/
def symPlace (env : List SV) (x : Cairo.Place × Kind) : Option Term :=
  (SOpd.readPlace env x.1).bind fun v => match x.2, v with
    | .felt, .felt t => some t
    | .int s, .int s' t => if s = s' then some t else none
    | .bool, .enm k _ => if k < 2 then some (.num (k : Nat)) else none
    | .address, .tup [.felt t] => some t
    | _, _ => none

/-- The cells of places. -/
def symPlaces (env : List SV) : List (Cairo.Place × Kind) → Option (List Term)
  | [] => some []
  | x :: xs => do some ((← symPlace env x) :: (← symPlaces env xs))

/-- A cell of a request or of a result. -/
def symCell (look : Lookup) (env : List SV) : Arg → Option Term
  | .word x => some (.num (x.val : Nat))
  | .at p k => symPlace env (p, k)
  | .slot start keys j => (symPlaces env keys).bind fun ts => (look start ts).map fun t => .add t (.num (j : Nat))

/-- Several of them. -/
def symCells (look : Lookup) (env : List SV) : List Arg → Option (List Term)
  | [] => some []
  | a :: as => do some ((← symCell look env a) :: (← symCells look env as))

/-- The step from a position. A system call is not a step of the source alone. -/
def Src.step (P : Cairo.Program) (fs : List Fact) (hints : List Division) (es : List Elem) : Src → Next
  | .over .. => .refuse "the source ended"
  | .run c next inp => match c.ending? with
    | some ⟨.stop d, _⟩ => .go (.over false (d.map .cell))
    | some ⟨.give o, env⟩ => match o.force env with
      | some v => .go (.act next (env ++ [v]) inp)
      | none => .refuse "a place"
    | some _ => .refuse "a jump out of an expression"
    | none => match c.step P fs hints with
      | .go c | .tick c => .go (.run c next inp)
      | .ask f => .ask f
      | .refuse why => .refuse why
  | .act a env inp => match a with
    | .take k why next => match pull es inp with
      | .empty => .go (.over false [.word why])
      | .cell t rest => readCell fs k t (fun v => .act next (env ++ [v]) rest) (.over false [.word why])
      | .unknown => .refuse "the code does not look at an input that the source reads"
    | .over why next => match pull es inp with
      | .empty => .go (.act next env [])
      | .cell .. => .go (.over false [.word why])
      | .unknown => .refuse "the code does not look for the end of the input"
    | .letE e next => .go (.run ⟨.eval e, [], env⟩ next inp)
    | .test p yes no => match SOpd.readPlace env p with
      | some (.enm 1 _) => .go (.act yes env inp)
      | some (.enm 0 _) => .go (.act no env inp)
      | _ => .refuse "a test of a value that is not known"
    | .ask .. => .refuse "a system call that the code does not make"
    | .ret out => match symCells (fun _ _ => none) env out with
      | some ts => .go (.over true (ts.map .cell))
      | none => .refuse "a result"

/-! ## Soundness -/

variable {hash : Hash} {P : Cairo.Program} {fs : List Fact} {hints : List Division} {es : List Elem}

/-- The address is the one that the source means. -/
def Lookup.Sound (hash : Hash) (w : World) (look : Lookup) : Prop :=
  ∀ start ts t, look start ts = some t → Felt.ofInt (t.eval w) = slot hash start (words w ts)

theorem symPlace_sound {env : List SV} {x : Cairo.Place × Kind} {t : Term} (h : symPlace env x = some t) :
    cellOf (SV.dens w env) x = some (Felt.ofInt (t.eval w)) := by
  obtain ⟨p, k⟩ := x
  obtain ⟨v, read, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [cellOf, SOpd.readPlace_sound read, Option.bind_some]
  dsimp only at h
  split at h
  · cases h; rfl
  · next s s' t =>
    split at h
    · next same => cases h; subst same; simp only [SV.den, Kind.cell, ite_true]
    · cases h
  · split at h
    · next lt =>
      cases h
      simp only [SV.den, Kind.cell, lt, ite_true, Option.some.injEq]
      exact (SourceSierra.Felt.ofInt_natCast _).symm
    · cases h
  · cases h; simp only [SV.den, SV.dens, Kind.cell]
  · cases h

theorem symPlaces_sound {env : List SV} : ∀ {xs : List (Cairo.Place × Kind)} {ts : List Term}, symPlaces env xs = some ts →
    cellsOf (SV.dens w env) xs = some (words w ts)
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    simp only [symPlaces, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, ts, hts, rfl⟩ := h
    simp only [cellsOf, symPlace_sound ht, symPlaces_sound hts, Option.bind_eq_bind, Option.bind_some, words,
      List.map_cons]

theorem symCell_sound {look : Lookup} (known : look.Sound hash w) {env : List SV} {a : Arg} {t : Term}
    (h : symCell look env a = some t) : a.cell hash (SV.dens w env) = some (Felt.ofInt (t.eval w)) := by
  cases a with
  | word x => cases h; exact congrArg some (ofInt_val x).symm
  | «at» p k => exact symPlace_sound h
  | slot start keys j =>
    obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Arg.cell, symPlaces_sound hts, Option.map_some, ← known _ _ _ ht, Term.eval, ofInt_add,
      SourceSierra.Felt.ofInt_natCast]

theorem symCells_sound {look : Lookup} (known : look.Sound hash w) {env : List SV} : ∀ {as : List Arg} {ts : List Term},
    symCells look env as = some ts → Arg.cells hash (SV.dens w env) as = some (words w ts)
  | [], _, h => by cases h; rfl
  | a :: as, _, h => by
    simp only [symCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, ts, hts, rfl⟩ := h
    simp only [Arg.cells, symCell_sound known ht, symCells_sound known hts, Option.bind_eq_bind, Option.bind_some, words,
      List.map_cons]

/-- What a step means: the positions show the same. -/
def Next.Of (hash : Hash) (P : Cairo.Program) (w : World) (l : Lists) (s : Src) : Next → Prop
  | .go s' => ∀ t r, s'.Shows hash P w l t r → s.Shows hash P w l t r
  | .ask _ | .refuse _ => True

theorem small_of {s yes no : Src} {t : Term} {hi : Int} (h : Holds w fs)
    (a : 0 ≤ t.eval w → t.eval w ≤ hi → ((Felt.ofInt (t.eval w)).val : Int) = t.eval w →
      ∀ u r, yes.Shows hash P w l u r → s.Shows hash P w l u r)
    (b : hi < t.eval w → ((Felt.ofInt (t.eval w)).val : Int) = t.eval w →
      ∀ u r, no.Shows hash P w l u r → s.Shows hash P w l u r) : (small fs t hi yes no).Of hash P w l s := by
  unfold small
  split
  · next ok =>
    obtain ⟨lo, val⟩ := canonical_sound h ok
    split
    · next q =>
      have := atLeast_sound h q
      simp only [Term.eval] at this
      exact a lo (by omega) val
    · split
      · next q =>
        have := atLeast_sound h q
        simp only [Term.eval] at this
        exact b (by omega) val
      · trivial
  · trivial

theorem readCell_of {s : Src} {k : Kind} {t : Term} {yes : SV → Src} {no : Src} (h : Holds w fs)
    (a : ∀ v, k.read (Felt.ofInt (t.eval w)) = some (v.den w) → ∀ u r, (yes v).Shows hash P w l u r → s.Shows hash P w l u r)
    (b : k.read (Felt.ofInt (t.eval w)) = none → ∀ u r, no.Shows hash P w l u r → s.Shows hash P w l u r) :
    (readCell fs k t yes no).Of hash P w l s := by
  unfold readCell
  split
  · exact a _ rfl
  · next ty =>
    split
    case isFalse => trivial
    next lo =>
    refine small_of h (fun x y z => a _ ?_) (fun x z => b ?_)
    all_goals
      have lt : t.eval w < ty.lo + PRIME := by rw [lo, ← z]; have := (Felt.ofInt (t.eval w)).isLt; omega
    · simp only [Kind.read, ofFelt_stands (by omega) lt, Cairo.IntTy.has_iff.mpr ⟨by omega, y⟩, ite_true,
        Option.map_some, SV.den]
    · have no : ty.has (t.eval w) = false := by
        cases e : ty.has (t.eval w)
        · rfl
        · have := Cairo.IntTy.has_iff.mp e; omega
      simp only [Kind.read, ofFelt_stands (t := ty) (c := t.eval w) (by
        have := (Felt.ofInt (t.eval w)).val.zero_le; omega) lt, no, Bool.false_eq_true, ite_false, Option.map_none]
  · split
    · next q =>
      refine a _ ?_
      simp only [Kind.read, apart_sound h q, ne_eq, not_false_eq_true, decide_true]; rfl
    · split
      · next q =>
        refine a _ ?_
        simp only [Kind.read, vanishes_sound h q, ne_eq, not_true_eq_false, decide_false]; rfl
      · trivial
  · refine small_of h (fun x y z => a _ ?_) (fun x z => b ?_)
    · have : (Felt.ofInt (t.eval w)).val < 2 ^ 251 := by omega
      simp only [Kind.read, this, ite_true]; rfl
    · have : ¬ (Felt.ofInt (t.eval w)).val < 2 ^ 251 := by omega
      simp only [Kind.read, this, ite_false]

/-- **A step does not change what the source shows.** -/
theorem Src.step_sound (h : Holds w fs) (he : ∀ e ∈ es, e.holds w l) (s : Src) :
    (s.step P fs hints es).Of hash P w l s := by
  cases s with
  | over => trivial
  | run c next inp =>
    unfold step
    simp only
    split
    · next d _ q =>
      intro t r sh v
      have := (SCfg.ending_sound (P := P) (cut := none) q w v).1
      rw [this]
      simp only [Shows, dens_cells, final] at sh
      exact sh
    · next o env q =>
      split
      · next v force =>
        intro t r sh n
        have := (SCfg.ending_sound (P := P) (cut := none) q w n).1
        rw [this]
        refine ⟨_, SOpd.force_sound force, ?_⟩
        simpa only [Shows, dens_snoc] using sh
      · trivial
    · trivial
    · have step := fun v => SCfg.step_sound (P := P) (cut := none) (hints := hints) h c v
      split
      · next c' q =>
        intro t r sh v
        have := step v
        simp only [q, Move.Of] at this
        rw [this]; exact sh v
      · next c' q =>
        intro t r sh v
        have := step v
        simp only [q, Move.Of] at this
        rw [this nofun]; exact sh (v + 1)
      · trivial
      · trivial
  | act a env inp =>
    have first := pull_sound he (ps := inp)
    unfold step
    cases a with
    | take k why next =>
      simp only
      split
      · next q =>
        simp only [q] at first
        intro t r sh
        simp only [Shows, dens_word, final, Bool.false_eq_true, ite_false] at sh
        simp only [Shows, Act.Shows, first]; exact sh
      · next x rest q =>
        simp only [q] at first
        refine readCell_of h (fun v read t r sh => ?_) fun read t r sh => ?_
        · simp only [Shows, Act.Shows, first, read]
          simpa only [Shows, dens_snoc] using sh
        · simp only [Shows, dens_word, final, Bool.false_eq_true, ite_false] at sh
          simp only [Shows, Act.Shows, first, read]; exact sh
      · trivial
    | over why next =>
      simp only
      split
      · next q =>
        simp only [q] at first
        intro t r sh
        simp only [Shows, Act.Shows, first]; exact sh
      · next q =>
        simp only [q] at first
        intro t r sh
        simp only [Shows, dens_word, final, Bool.false_eq_true, ite_false] at sh
        simp only [Shows, Act.Shows, first]; exact sh
      · trivial
    | letE e next =>
      intro t r sh
      exact sh 0
    | test p yes no =>
      simp only
      split
      · next q =>
        intro t r sh
        simp only [Shows, Act.Shows, SOpd.readPlace_sound q, SV.den]; exact sh
      · next q =>
        intro t r sh
        simp only [Shows, Act.Shows, SOpd.readPlace_sound q, SV.den]; exact sh
      · trivial
    | ask => trivial
    | ret out =>
      simp only
      split
      · next ts q =>
        intro t r sh
        simp only [Shows, dens_cells, final, ite_true] at sh
        exact ⟨_, symCells_sound (fun _ _ _ no => by cases no) q, sh⟩
      · trivial

end HairyCairoChecker.V1.Contract
