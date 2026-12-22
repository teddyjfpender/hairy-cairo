import HairyCairoChecker.Registry
import HairyCairoSpec.SourceSierra.Operation

/-!
# Sierra library functions on symbolic cells

A rule lists every way in which one library function can end: the branch, the facts that hold there,
new variables, and the cells of the results. `Rule.Sound` compares a rule with the relation of the
registry, so a rule cannot leave out an outcome that a prover could choose. A rule that needs a
range which the facts do not give refuses the program. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.SourceSierra

/-- Sierra cells: each one is the residue of a term. An address is a variable too. -/
abbrev Cells := List Term

/-- The cells in a world. -/
abbrev cellsDen (w : World) (c : Cells) : Sierra.Value := words w c

/-- What is known of the heap: from `start` on it holds these felts. -/
structure Stored where
  /-- The address. -/
  start : Term
  /-- The contents. -/
  cells : Cells

/-- The meaning. `full` says whether the Sierra relation records appends. Without it the fact is
empty, and no claim about panic data follows. -/
def Stored.holds (full : Prop) (H : Heap) (w : World) (s : Stored) : Prop :=
  full → ∀ k t, s.cells[k]? = some t →
    H (((Felt.ofInt (s.start.eval w)).val + k) % PRIME) = some (Felt.ofInt (t.eval w))

/-- One way for a library function to end. -/
structure Exit where
  /-- The branch. -/
  branch : Nat := 0
  /-- The number of new variables. -/
  fresh : Nat := 0
  /-- What holds after it. -/
  facts : List Fact := []
  /-- Divisions that it computed. Untrusted. -/
  hints : List Division := []
  /-- New knowledge of the heap. -/
  stored : List Stored := []
  /-- The results. -/
  outs : List Cells

/-- The exit describes this outcome, for some values of the new variables. -/
def Exit.Of (full : Prop) (H : Heap) (n : Nat) (w : World) (b : Nat) (outs : List Sierra.Value)
    (e : Exit) : Prop :=
  e.branch = b ∧ ∃ w' : World, (∀ i < n, w i = w' i) ∧ Holds w' e.facts ∧
    (∀ s ∈ e.stored, s.holds full H w') ∧ outs = e.outs.map (cellsDen w')

/-- A rule: facts, the number of variables, and the argument cells. -/
abbrev Rule := List Fact → Nat → List Cells → Option (List Exit)

/-- Every outcome of the relation is among the exits. -/
def Rule.Sound (r : Rule) (sem : LibfuncSem) : Prop :=
  ∀ (full : Prop) (H : Heap) (fs : List Fact) (n : Nat) (args : List Cells) (es : List Exit)
    (w : World) (b : Nat) (outs : List Sierra.Value), r fs n args = some es → Holds w fs →
    (args.all fun c => c.all (Term.below n)) = true → sem.pre (args.map (cellsDen w)) →
    sem.rel b (args.map (cellsDen w)) outs → ∃ e ∈ es, e.Of full H n w b outs

/-! ## Tools -/

variable {full : Prop} {H : Heap} {n b : Nat} {w : World} {fs : List Fact}
  {outs : List Sierra.Value}

/-- An exit without new variables. -/
theorem Exit.Of.plain {e : Exit} (br : e.branch = b) (facts : Holds w e.facts)
    (none : e.stored = []) (same : outs = e.outs.map (cellsDen w)) : e.Of full H n w b outs :=
  ⟨br, w, fun _ _ => rfl, facts, by rw [none]; nofun, same⟩

theorem noFacts : Holds w [] := nofun

theorem cells_one {t : Term} : cellsDen w [t] = [Felt.ofInt (t.eval w)] := rfl

/-- New values from `n` on. -/
def World.extend (w : World) (n : Nat) (xs : List Int) : World :=
  fun i => if i < n then w i else xs.getD (i - n) 0

theorem World.extend_old (w : World) (n : Nat) (xs : List Int) :
    ∀ i < n, w i = World.extend w n xs i := fun i h => by simp only [extend, h, ite_true]

theorem World.extend_new (w : World) (n k : Nat) (xs : List Int) :
    World.extend w n xs (n + k) = xs.getD k 0 := by
  simp only [extend, show ¬ n + k < n by omega, ite_false, Nat.add_sub_cancel_left]

/-- The canonical integer of a cell. -/
theorem val_of (h : Holds w fs) {t : Term} (ok : canonical fs t = true) :
    ((Felt.ofInt (t.eval w)).val : Int) = t.eval w := (canonical_sound h ok).2

/-- A felt with a known canonical integer. -/
theorem felt_of_val {x : Felt} {z : Int} (h : (x.val : Int) = z) : x = Felt.ofInt z := by
  rw [← h, ofInt_val]

/-! ## Moving cells -/

/-- One exit with these results. -/
def plain (outs : List Cells) : Option (List Exit) := some [{ outs }]

theorem plain_of {outs : List Cells} {es : List Exit} (h : plain outs = some es)
    {vs : List Sierra.Value}
    (br : b = 0) (same : vs = outs.map (cellsDen w)) : ∃ e ∈ es, e.Of full H n w b vs := by
  cases h
  exact ⟨_, List.mem_singleton_self _, .plain br.symm noFacts rfl same⟩

/-- `store_temp`, `rename`. -/
def moveRule : Rule := fun _ _ args => match args with | [v] => plain [v] | _ => none
/-- `dup`. -/
def dupRule : Rule := fun _ _ args => match args with | [v] => plain [v, v] | _ => none
/-- `drop`. -/
def dropRule : Rule := fun _ _ args => match args with | [_] => plain [] | _ => none
/-- `jump`, `branch_align`. -/
def nothingRule : Rule := fun _ _ args => match args with | [] => plain [] | _ => none
/-- `upcast` and conversions that keep the cells. -/
def passRule : Rule := fun _ _ args => plain args
/-- `struct_construct`. -/
def joinRule : Rule := fun _ _ args => plain [args.flatten]
/-- `struct_deconstruct`. -/
def splitRule (sizes : List Nat) : Rule := fun _ _ args =>
  match args with | [v] => plain (splitBy sizes v) | _ => none
/-- `const_as_immediate`. -/
def constRule (cs : List Int) : Rule := fun _ _ args =>
  match args with | [] => plain [cs.map .num] | _ => none
/-- `store_local`. -/
def localRule : Rule := fun _ _ args => match args with | [_, a] => plain [a] | _ => none

theorem moveRule_sound : moveRule.Sound identity := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold moveRule at r; split at r
  · obtain ⟨rfl, v, e, rfl⟩ := rel; cases e; exact plain_of r rfl rfl
  · cases r

theorem dupRule_sound : dupRule.Sound duplicate := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold dupRule at r; split at r
  · obtain ⟨rfl, v, e, rfl⟩ := rel; cases e; exact plain_of r rfl rfl
  · cases r

theorem dropRule_sound : dropRule.Sound dropValue := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold dropRule at r; split at r
  · obtain ⟨rfl, _, rfl⟩ := rel; exact plain_of r rfl rfl
  · cases r

theorem nothingRule_sound : nothingRule.Sound nothing := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold nothingRule at r; split at r
  · obtain ⟨rfl, _, rfl⟩ := rel; exact plain_of r rfl rfl
  · cases r

theorem passRule_sound : passRule.Sound passthrough := by
  intro full H fs n args es w b outs r _ _ _ rel
  obtain ⟨rfl, rfl⟩ := rel; exact plain_of r rfl rfl

theorem joinRule_sound : joinRule.Sound structConstruct := by
  intro full H fs n args es w b outs r _ _ _ rel
  obtain ⟨rfl, rfl⟩ := rel
  refine plain_of r rfl ?_
  simp only [List.map_cons, List.map_nil, words, List.map_flatten]
  rfl

theorem splitBy_map {α β : Type} (f : α → β) : ∀ (ns : List Nat) (v : List α),
    splitBy ns (v.map f) = (splitBy ns v).map (List.map f)
  | [], _ => rfl
  | n :: ns, v => by
    simp only [splitBy, List.map_cons, List.map_take, List.map_drop, ← splitBy_map f ns]

theorem splitRule_sound (sizes : List Nat) : (splitRule sizes).Sound (structDeconstruct sizes) := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold splitRule at r; split at r
  · obtain ⟨rfl, v, e, rfl⟩ := rel; cases e; exact plain_of r rfl (splitBy_map _ _ _)
  · cases r

theorem constRule_sound (cs : List Int) : (constRule cs).Sound (constCells cs) := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold constRule at r; split at r
  · obtain ⟨rfl, _, rfl⟩ := rel
    refine plain_of r rfl ?_
    simp only [List.map_cons, List.map_nil, words, List.map_map]; rfl
  · cases r

theorem localRule_sound : localRule.Sound storeLocal := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold localRule at r; split at r
  · obtain ⟨rfl, _, _, e, rfl⟩ := rel; cases e; exact plain_of r rfl rfl
  · cases r

/-- `alloc_local`: cells that nobody has written. -/
def allocRule (k : Nat) : Rule := fun _ n args => match args with
  | [] => some [{ fresh := k, outs := [(List.range k).map fun i => .var (n + i)] }]
  | _ => none

theorem allocRule_sound (k : Nat) : (allocRule k).Sound (allocLocal k) := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold allocRule at r; split at r
  · cases r
    obtain ⟨rfl, _, v, rfl, len⟩ := rel
    refine ⟨_, List.mem_singleton_self _, rfl, World.extend w n (v.map fun x => (x.val : Int)),
      World.extend_old _ _ _, noFacts, nofun, ?_⟩
    simp only [List.map_cons, List.map_nil, words, List.map_map, List.cons.injEq, and_true]
    refine List.ext_getElem? fun i => ?_
    by_cases lt : i < k
    · simp only [List.getElem?_map, List.getElem?_range lt, Option.map_some, Function.comp,
        Term.eval, World.extend_new, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (ofInt_val _).symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · cases r

/-! ## Felts -/

/-- `felt252_add`, `felt252_sub`, `felt252_mul`, with two cells. -/
def feltRule (op : Refine.CellOp) : Rule := fun _ _ args => match op, args with
  | .add, [[a], [b]] => plain [[.add a b]]
  | .sub, [[a], [b]] => plain [[.sub a b]]
  | .mul, [[a], [b]] => plain [[.mul a b]]
  | _, _ => none

theorem feltRule_sound (op : Refine.CellOp) :
    (feltRule op).Sound (felt252BinOp (Refine.CellOp.fn op)) := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold feltRule at r
  split at r
  all_goals first
    | cases r; done
    | obtain ⟨rfl, x, y, e, rfl⟩ := rel
      cases e
      refine plain_of r rfl ?_
      simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, ofInt_sub, ofInt_mul,
        Refine.CellOp.fn]

/-- `felt252_is_zero`. -/
def isZeroRule : Rule := fun fs _ args => match args with
  | [[a]] => some [{ facts := zeroFacts fs a, outs := [] },
      { branch := 1, facts := apartFacts fs a, outs := [[a]] }]
  | _ => none

theorem isZeroRule_sound : isZeroRule.Sound felt252IsZero := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold isZeroRule at r; split at r
  · cases r
    obtain ⟨x, e, ⟨rfl, z, rfl⟩ | ⟨rfl, z, rfl⟩⟩ := rel <;> cases e
    · exact ⟨_, .head _, .plain rfl (zeroFacts_sound h z) rfl rfl⟩
    · exact ⟨_, .tail _ (.head _), .plain rfl (apartFacts_sound h z) rfl rfl⟩
  · cases r

/-- `bounded_int_trim`. -/
def trimRule (t : Int) : Rule := fun fs _ args => match args with
  | [[a]] => some [{ facts := zeroFacts fs (.sub a (.num t)), outs := [] },
      { branch := 1, facts := apartFacts fs (.sub a (.num t)), outs := [[a]] }]
  | _ => none

theorem trimRule_sound (t : Int) : (trimRule t).Sound (boundedTrim t) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold trimRule at r; split at r
  · cases r
    obtain ⟨x, e, ⟨rfl, z, rfl⟩ | ⟨rfl, z, rfl⟩⟩ := rel <;> cases e
    · exact ⟨_, .head _, .plain rfl (zeroFacts_sound h (ofInt_eq_iff.mp z)) rfl rfl⟩
    · exact ⟨_, .tail _ (.head _), .plain rfl
        (apartFacts_sound h fun q => z (ofInt_eq_iff.mpr q)) rfl rfl⟩
  · cases r

/-! ## Integers -/

/-- `uN_overflowing_add`. -/
def addRule (L : Nat) : Rule := fun fs _ args => match args with
  | [[p], [a], [b]] =>
    if canonical fs a && canonical fs b then
      some [{ facts := [.nonneg (.sub (.sub (.num (L : Nat)) (.num 1)) (.add a b))],
              outs := [[.add p (.num 1)], [.add a b]] },
        { branch := 1, facts := [.nonneg (.sub (.add a b) (.num (L : Nat)))],
          outs := [[.add p (.num 1)], [.sub (.add a b) (.num (L : Nat))]] }]
    else none
  | _ => none

/-- `uN_overflowing_sub`. -/
def subRule (L : Nat) : Rule := fun fs _ args => match args with
  | [[p], [a], [b]] =>
    if canonical fs a && canonical fs b then
      some [{ facts := [.nonneg (.sub a b)], outs := [[.add p (.num 1)], [.sub a b]] },
        { branch := 1, facts := [.nonneg (.sub (.sub b a) (.num 1))],
          outs := [[.add p (.num 1)], [.add (.sub a b) (.num (L : Nat))]] }]
    else none
  | _ => none

theorem one_fact {f : Fact} (h : f.holds w) : Holds w [f] := fun g m => by
  cases List.mem_singleton.mp m; exact h

theorem next_check {p : Term} (k : Int) : Felt.ofInt ((Term.eval w p) + k) =
    Felt.ofInt (p.eval w) + Felt.ofInt k := ofInt_add _ _

theorem addRule_sound (L : Nat) : (addRule L).Sound (uintOverflowingAdd L) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold addRule at r; split at r
  · next p a d _ _ =>
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true] at ok
      have va := val_of h ok.1
      have vd := val_of h ok.2
      obtain ⟨_, _, _, x, e, rfl, rel⟩ := rel
      cases e
      dsimp only at rel
      rcases rel with ⟨rfl, small, v⟩ | ⟨rfl, big, v⟩
      · obtain rfl := felt_of_val (x := x) (z := a.eval w + d.eval w) (by omega)
        refine ⟨_, .head _, .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · obtain rfl := felt_of_val (x := x) (z := a.eval w + d.eval w - (L : Nat)) (by omega)
        refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

theorem subRule_sound (L : Nat) : (subRule L).Sound (uintOverflowingSub L) := by
  intro full H fs n args es w b outs r h _ pre rel
  unfold subRule at r; split at r
  · next p a d _ =>
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true] at ok
      have va := val_of h ok.1
      have vd := val_of h ok.2
      obtain ⟨_, _, _, e, _, fit⟩ := pre
      cases e
      obtain ⟨_, _, _, x, e, rfl, rel⟩ := rel
      cases e
      dsimp only at rel fit
      rcases rel with ⟨rfl, small, v⟩ | ⟨rfl, big, v⟩
      · obtain rfl := felt_of_val (x := x) (z := a.eval w - d.eval w) (by omega)
        refine ⟨_, .head _, .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · obtain rfl := felt_of_val (x := x) (z := a.eval w - d.eval w + (L : Nat)) (by omega)
        refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

/-- The cell of a signed integer of at most 128 bits, or of an unsigned one. -/
def signedCell (fs : List Fact) (t : Term) : Bool :=
  atLeast fs (.sub t (.num (-(2 ^ 128)))) && atLeast fs (.sub (.num (2 ^ 128 - 1)) t)

theorem signedCell_sound (h : Holds w fs) {t : Term} (ok : signedCell fs t = true) :
    asInt (Felt.ofInt (t.eval w)) = t.eval w := by
  simp only [signedCell, Bool.and_eq_true] at ok
  have a := atLeast_sound h ok.1
  have b := atLeast_sound h ok.2
  simp only [Term.eval] at a b
  exact asInt_ofInt (by omega) (by omega)

/-- `iN_diff`. -/
def diffRule (L : Nat) : Rule := fun fs _ args => match args with
  | [[p], [a], [b]] =>
    if signedCell fs a && signedCell fs b then
      some [{ facts := [.nonneg (.sub a b)], outs := [[.add p (.num 1)], [.sub a b]] },
        { branch := 1, facts := [.nonneg (.sub (.sub b a) (.num 1))],
          outs := [[.add p (.num 1)], [.add (.sub a b) (.num (L : Nat))]] }]
    else none
  | _ => none

theorem diffRule_sound (L : Nat) : (diffRule L).Sound (intDiff L) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold diffRule at r; split at r
  · next p a d _ =>
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true] at ok
      have va := signedCell_sound h ok.1
      have vd := signedCell_sound h ok.2
      obtain ⟨_, _, _, e, rel⟩ := rel
      cases e
      rw [va, vd] at rel
      rcases rel with ⟨rfl, small, rfl⟩ | ⟨rfl, big, rfl⟩
      · refine ⟨_, .head _, .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

/-- The sum or the difference. -/
def signedTerm (sub : Bool) (a b : Term) : Term := if sub then .sub a b else .add a b

/-- `iN_overflowing_add_impl`, `iN_overflowing_sub_impl`: in range, below it and above it. -/
def signedRule (sub : Bool) (h : Int) : Rule := fun fs _ args => match args with
  | [[p], [a], [b]] =>
    if signedCell fs a && signedCell fs b then
      let z := signedTerm sub a b
      some [{ facts := [.nonneg (.add z (.num h)), .nonneg (.sub (.num (h - 1)) z)],
              outs := [[.add p (.num (signedChecks h : Nat))], [z]] },
        { branch := 1, facts := [.nonneg (.sub (.num (-h - 1)) z)],
          outs := [[.add p (.num 1)], [.add z (.num (2 * h))]] },
        { branch := 2, facts := [.nonneg (.sub z (.num h))],
          outs := [[.add p (.num 1)], [.sub z (.num (2 * h))]] }]
    else none
  | _ => none

theorem signedRule_sound (sub : Bool) (k : Int) :
    (signedRule sub k).Sound (signedOverflow sub k) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold signedRule at r; split at r
  · next p a d _ _ =>
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true] at ok
      have va := signedCell_sound h ok.1
      have vd := signedCell_sound h ok.2
      obtain ⟨_, _, _, e, rel⟩ := rel
      cases e
      have op : signedOp sub (Felt.ofInt (a.eval w)) (Felt.ofInt (d.eval w)) =
          (signedTerm sub a d).eval w := by
        cases sub <;> simp only [signedOp, signedTerm, va, vd] <;> rfl
      dsimp only at rel
      rw [op] at rel
      rcases rel with ⟨rfl, low, high, rfl⟩ | ⟨rfl, low, rfl⟩ | ⟨rfl, high, rfl⟩
      · refine ⟨_, .head _, .plain rfl (fun g m => ?_) rfl ?_⟩
        · rcases List.mem_cons.mp m with rfl | m
          · simp only [Fact.holds, Term.eval]; omega
          · cases List.mem_singleton.mp m
            simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast]
      · refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · refine ⟨_, .tail _ (.tail _ (.head _)), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

/-- `bounded_int_constrain`. -/
def constrainRule (k : Int) : Rule := fun fs _ args => match args with
  | [[p], [a]] =>
    if signedCell fs a then
      some [{ facts := [.nonneg (.sub (.num (k - 1)) a)], outs := [[.add p (.num 1)], [a]] },
        { branch := 1, facts := [.nonneg (.sub a (.num k))], outs := [[.add p (.num 1)], [a]] }]
    else none
  | _ => none

theorem constrainRule_sound (k : Int) : (constrainRule k).Sound (constrainInt k) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold constrainRule at r; split at r
  · split at r
    · next ok =>
      cases r
      have va := signedCell_sound h ok
      obtain ⟨_, _, e, rfl, rel⟩ := rel
      cases e
      rw [va] at rel
      rcases rel with ⟨rfl, small⟩ | ⟨rfl, big⟩
      · refine ⟨_, .head _, .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

/-- `downcast` from a signed type to an unsigned one that has room for each positive value. -/
def signRule : Rule := fun fs _ args => match args with
  | [[p], [a]] =>
    if signedCell fs a then
      some [{ facts := [.nonneg a], outs := [[.add p (.num 1)], [a]] },
        { branch := 1, facts := [.nonneg (.sub (.num (-1)) a)], outs := [[.add p (.num 1)]] }]
    else none
  | _ => none

theorem signRule_sound (k : Int) : signRule.Sound (downcastNonnegative k) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold signRule at r; split at r
  · split at r
    · next ok =>
      cases r
      have va := signedCell_sound h ok
      obtain ⟨_, _, e, rel⟩ := rel
      cases e
      rw [va] at rel
      rcases rel with ⟨rfl, big, _, rfl⟩ | ⟨rfl, small, rfl⟩
      · refine ⟨_, .head _, .plain rfl (one_fact big) rfl ?_⟩
        simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

/-- `downcast` with a check at both ends of `[lo, hi)`. The two failures share a branch. -/
def intervalRule (lo hi : Int) : Rule := fun fs _ args => match args with
  | [[p], [a]] =>
    if signedCell fs a then
      some [{ facts := [.nonneg (.sub a (.num lo)), .nonneg (.sub (.num (hi - 1)) a)],
              outs := [[.add p (.num (2 : Nat))], [a]] },
        { branch := 1, facts := [.nonneg (.sub (.num (lo - 1)) a)], outs := [[.add p (.num 1)]] },
        { branch := 1, facts := [.nonneg (.sub a (.num hi))], outs := [[.add p (.num 1)]] }]
    else none
  | _ => none

theorem intervalRule_sound (lo hi : Int) : (intervalRule lo hi).Sound (downcastBoth lo hi) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold intervalRule at r; split at r
  · split at r
    · next ok =>
      cases r
      have va := signedCell_sound h ok
      obtain ⟨_, _, e, rel⟩ := rel
      cases e
      rw [va] at rel
      rcases rel with ⟨rfl, low, high, rfl⟩ | ⟨rfl, low | high, rfl⟩
      · refine ⟨_, .head _, .plain rfl (fun g m => ?_) rfl ?_⟩
        · rcases List.mem_cons.mp m with rfl | m
          · simp only [Fact.holds, Term.eval]; omega
          · cases List.mem_singleton.mp m
            simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast]
      · refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · refine ⟨_, .tail _ (.tail _ (.head _)), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

/-- `iN_wide_mul`. -/
def signedMulRule : Rule := fun fs _ args => match args with
  | [[a], [b]] => if signedCell fs a && signedCell fs b then plain [[.mul a b]] else none
  | _ => none

theorem signedMulRule_sound : signedMulRule.Sound intWideMul := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold signedMulRule at r; split at r
  · split at r
    · next ok =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨rfl, _, _, e, rfl⟩ := rel
      cases e
      refine plain_of r rfl ?_
      rw [signedCell_sound h ok.1, signedCell_sound h ok.2]
      rfl
    · cases r
  · cases r

/-- `uN_eq`. -/
def eqRule : Rule := fun fs _ args => match args with
  | [[a], [b]] => some [{ facts := apartFacts fs (.sub a b), outs := [] },
      { branch := 1, facts := zeroFacts fs (.sub a b), outs := [] }]
  | _ => none

theorem eqRule_sound : eqRule.Sound uintEq := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold eqRule at r; split at r
  · cases r
    obtain ⟨x, y, e, rfl, ⟨rfl, z⟩ | ⟨rfl, z⟩⟩ := rel <;> cases e
    · exact ⟨_, .head _, .plain rfl
        (apartFacts_sound h fun q => z (ofInt_eq_iff.mpr q)) rfl rfl⟩
    · exact ⟨_, .tail _ (.head _), .plain rfl
        (zeroFacts_sound h (ofInt_eq_iff.mp z)) rfl rfl⟩
  · cases r

/-- `uN_wide_mul`. The bound comes from the types. -/
def mulRule (L : Nat) : Rule := fun fs _ args => match args with
  | [[a], [b]] =>
    if canonical fs a && canonical fs b then
      some [{ facts := [.nonneg (.mul a b),
                .nonneg (.sub (.num (((L - 1) * (L - 1) : Nat) : Int)) (.mul a b))],
              outs := [[.mul a b]] }]
    else none
  | _ => none

theorem mulRule_sound (L : Nat) : (mulRule L).Sound (uintWideMul L) := by
  intro full H fs n args es w b outs r h _ pre rel
  unfold mulRule at r; split at r
  · next a d _ =>
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true] at ok
      have va := val_of h ok.1
      have vd := val_of h ok.2
      obtain ⟨_, _, e, sa, sb⟩ := pre
      cases e
      obtain ⟨rfl, _, _, x, e, rfl, v⟩ := rel
      cases e
      dsimp only at v sa sb
      have bound := Nat.mul_le_mul (Nat.le_sub_one_of_lt sa) (Nat.le_sub_one_of_lt sb)
      rw [← v] at bound
      have v : (x.val : Int) = a.eval w * d.eval w := by rw [v, Int.natCast_mul, va, vd]
      obtain rfl := felt_of_val v
      refine ⟨_, .head _, .plain rfl ?_ rfl rfl⟩
      intro f m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> simp only [Fact.holds, Term.eval] <;> omega
    · cases r
  · cases r

/-- Division with `checks` range checks. -/
def divRule (checks : Nat) : Rule := fun fs n args => match args with
  | [[p], [a], [b]] =>
    if canonical fs a && canonical fs b then
      let q : Term := .var n
      let r : Term := .var (n + 1)
      let back : Term := .add (.mul q b) r
      some [{ fresh := 2
              facts := [.nonneg (.sub a back), .nonneg (.sub back a), .nonneg q, .nonneg r,
                .nonneg (.sub (.sub b r) (.num 1)), .nonneg (.sub a q)]
              hints := [⟨b, q, r⟩]
              outs := [[.add p (.num (checks : Nat))], [q], [r]] }]
    else none
  | _ => none

theorem divRule_core {checks : Nat} {args : List Cells} {es : List Exit}
    (r : divRule checks fs n args = some es) (h : Holds w fs)
    (fits : (args.all fun c => c.all (Term.below n)) = true) (br : b = 0)
    (rel : ∃ p x y q r, args.map (cellsDen w) = [[p], [x], [y]] ∧ 0 < y.val ∧
      outs = [[p + Felt.ofInt (checks : Nat)], [q], [r]] ∧ q.val = x.val / y.val ∧
      r.val = x.val % y.val) : ∃ e ∈ es, e.Of full H n w b outs := by
  unfold divRule at r; split at r
  · next p a d =>
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true] at ok
      have va := val_of h ok.1
      have vb := val_of h ok.2
      obtain ⟨_, _, _, q, r, e, pos, rfl, hq, hr⟩ := rel
      cases e
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fits
      obtain ⟨w', old, eq, er⟩ : ∃ w' : World, (∀ i < n, w i = w' i) ∧ w' n = q.val ∧
          w' (n + 1) = r.val :=
        ⟨World.extend w n [(q.val : Int), (r.val : Int)], World.extend_old _ _ _,
          World.extend_new w n 0 _, World.extend_new w n 1 _⟩
      have ep := Term.eval_congr old fits.1
      have ea := Term.eval_congr old fits.2.1
      have ed := Term.eval_congr old fits.2.2
      have split := Nat.div_add_mod (Felt.ofInt (a.eval w)).val (Felt.ofInt (d.eval w)).val
      have less := Nat.mod_lt (Felt.ofInt (a.eval w)).val pos
      have fit := Nat.div_le_self (Felt.ofInt (a.eval w)).val (Felt.ofInt (d.eval w)).val
      rw [← hq, ← hr, Nat.mul_comm] at split
      rw [← hr] at less
      dsimp only at less
      rw [← hq] at fit
      have split : (q.val : Int) * d.eval w + r.val = a.eval w := by
        rw [← vb, ← va]; exact_mod_cast split
      refine ⟨_, .head _, br.symm, w', old, ?_, nofun, ?_⟩
      · intro f m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Fact.holds, Term.eval, eq, er, ← ea, ← ed] <;> omega
      · simp only [List.map_cons, List.map_nil, words, Term.eval, eq, er, ← ep, ofInt_val,
          next_check]
    · cases r
  · cases r

theorem divRule_sound (N D : Nat) : (divRule 3).Sound (rangedDivmod N D) := by
  intro full H fs n args es w b outs r h fits pre rel
  obtain ⟨_, _, _, e, _, _, pos⟩ := pre
  obtain ⟨br, _, _, _, q, r', e', rfl, hq, hr⟩ := rel
  cases e.symm.trans e'
  exact divRule_core r h fits br ⟨_, _, _, q, r', e, pos, rfl, hq, hr⟩

theorem divRule_constant (N d : Nat) : (divRule 3).Sound (constantDivmod N d) := by
  intro full H fs n args es w b outs r h fits pre rel
  obtain ⟨_, _, _, e, _, same, pos⟩ := pre
  obtain ⟨br, _, _, _, q, r', e', rfl, hq, hr⟩ := rel
  cases e.symm.trans e'
  exact divRule_core r h fits br ⟨_, _, _, q, r', e, by omega, rfl, hq, hr⟩

theorem divRule_wide (N D : Nat) : (divRule 4).Sound (fourCheckDivmod N D) := by
  intro full H fs n args es w b outs r h fits pre rel
  obtain ⟨_, _, _, e, _, _, pos⟩ := pre
  obtain ⟨br, _, _, _, q, r', e', rfl, hq, hr⟩ := rel
  cases e.symm.trans e'
  exact divRule_core r h fits br ⟨_, _, _, q, r', e, pos, by rw [Felt.ofInt_natCast], hq, hr⟩

/-- `downcast` with one upper check. -/
def castRule (T : Nat) : Rule := fun fs _ args => match args with
  | [[p], [x]] =>
    if canonical fs x then
      some [{ facts := [.nonneg (.sub (.sub (.num (T : Nat)) (.num 1)) x)],
              outs := [[.add p (.num 1)], [x]] },
        { branch := 1, facts := [.nonneg (.sub x (.num (T : Nat)))],
          outs := [[.add p (.num 1)]] }]
    else none
  | _ => none

theorem castRule_sound (F T : Nat) : (castRule T).Sound (Sierra.downcast F T) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold castRule at r; split at r
  · split at r
    · next ok =>
      cases r
      have v := val_of h ok
      obtain ⟨_, _, e, ⟨rfl, s, rfl⟩ | ⟨rfl, s, rfl⟩⟩ := rel <;> cases e <;> dsimp only at s
      · refine ⟨_, .head _, .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
      · refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check]; rfl
    · cases r
  · cases r

theorem castRule_positive (lo F T : Nat) : (castRule T).Sound (Sierra.positiveCast lo F T) := by
  intro full H fs n args es w b outs r h fits pre rel
  obtain ⟨p, x, e, _, small⟩ := pre
  obtain ⟨p', x', e', _, rel⟩ := rel
  exact castRule_sound F T full H fs n args es w b outs r h fits ⟨p, x, e, small⟩ ⟨p', x', e', rel⟩

/-! ## Booleans and enums -/

/-- `bool_and`, `bool_or`, `bool_xor` on tags. -/
def boolRule (op : Sierra.BoolOp) : Rule := fun _ _ args => match op, args with
  | .conj, [[a], [b]] => plain [[.mul a b]]
  | .disj, [[a], [b]] => plain [[.sub (.add a b) (.mul a b)]]
  | .xor, [[a], [b]] => plain [[.sub (.add a b) (.mul (.num 2) (.mul a b))]]
  | _, _ => none

/-- `bool_not`. -/
def notRule : Rule := fun _ _ args => match args with
  | [[a]] => plain [[.sub (.num 1) a]]
  | _ => none

theorem boolRule_sound (op : Sierra.BoolOp) : (boolRule op).Sound (Sierra.boolBinary op) := by
  intro full H fs n args es w b outs r _ _ _ rel
  obtain ⟨rfl, x, y, e, rfl⟩ := rel
  unfold boolRule at r
  split at r
  all_goals first
    | cases r; done
    | simp only [List.map_cons, List.map_nil, words, List.cons.injEq, and_true] at e
      refine plain_of r rfl ?_
      simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, ofInt_sub, ofInt_mul,
        e.1, e.2]
      cases x <;> cases y <;> decide

theorem notRule_sound : notRule.Sound Sierra.boolNot := by
  intro full H fs n args es w b outs r _ _ _ rel
  obtain ⟨rfl, x, e, rfl⟩ := rel
  unfold notRule at r; split at r
  · simp only [List.map_cons, List.map_nil, words, List.cons.injEq, and_true] at e
    refine plain_of r rfl ?_
    simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_sub, e]
    cases x <;> decide
  · cases r

/-- `enum_init`. -/
def initRule (sel : Int) (pad : Nat) : Rule := fun _ _ args => match args with
  | [v] => plain [.num sel :: (List.replicate pad (.num 0) ++ v)]
  | _ => none

theorem initRule_sound (sel : Int) (pad : Nat) : (initRule sel pad).Sound (enumInit sel pad) := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold initRule at r; split at r
  · obtain ⟨rfl, v, e, rfl⟩ := rel
    cases e
    refine plain_of r rfl ?_
    simp only [List.map_cons, List.map_nil, words, List.map_append, List.map_replicate]; rfl
  · cases r

/-- `enum_match` with one variant. -/
def matchOneRule : Rule := fun _ _ args => match args with
  | [_ :: v] => plain [v]
  | _ => none

theorem matchOneRule_sound (k : Nat) : matchOneRule.Sound (enumMatchOne k) := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold matchOneRule at r; split at r
  · obtain ⟨rfl, v, e, _, rfl⟩ := rel
    simp only [List.map_cons, List.map_nil, words, List.cons.injEq, and_true] at e
    exact plain_of r rfl (by rw [← e.2]; rfl)
  · cases r

/-- `enum_match` with two variants. -/
def matchTwoRule (inner s₀ s₁ : Nat) : Rule := fun fs _ args => match args with
  | [t :: v] => some [{ facts := zeroFacts fs t, outs := [v.drop (inner - s₀)] },
      { branch := 1, facts := zeroFacts fs (.sub t (.num 1)), outs := [v.drop (inner - s₁)] }]
  | _ => none

theorem matchTwoRule_sound (inner s₀ s₁ : Nat) :
    (matchTwoRule inner s₀ s₁).Sound (enumMatch2 inner s₀ s₁) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold matchTwoRule at r; split at r
  · cases r
    obtain ⟨_, _, e, ⟨rfl, z, rfl⟩ | ⟨rfl, z, rfl⟩⟩ := rel <;>
      simp only [List.map_cons, List.map_nil, words, List.cons.injEq, and_true] at e <;>
      obtain ⟨rfl, rfl⟩ := e
    · exact ⟨_, .head _, .plain rfl (zeroFacts_sound h z) rfl
        (by simp only [List.map_cons, List.map_nil, words, List.map_drop])⟩
    · exact ⟨_, .tail _ (.head _), .plain rfl (zeroFacts_sound h (ofInt_eq_iff.mp z)) rfl
        (by simp only [List.map_cons, List.map_nil, words, List.map_drop])⟩
  · cases r

/-- `enum_match` with a jump table. -/
def matchRule (inner : Nat) (sizes : List Nat) : Rule := fun fs _ args => match args with
  | [t :: v] => some ((List.range sizes.length).map fun k =>
      { branch := k, facts := zeroFacts fs (.sub t (.num (longSelector sizes.length k))),
        outs := [v.drop (inner - sizes.getD k 0)] })
  | _ => none

theorem matchRule_sound (inner : Nat) (sizes : List Nat) :
    (matchRule inner sizes).Sound (enumMatchN inner sizes) := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold matchRule at r; split at r
  · cases r
    obtain ⟨_, _, e, lt, z, rfl⟩ := rel
    simp only [List.map_cons, List.map_nil, words, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, List.mem_map.mpr ⟨b, List.mem_range.mpr lt, rfl⟩, .plain rfl
      (zeroFacts_sound h (ofInt_eq_iff.mp z)) rfl
      (by simp only [List.map_cons, List.map_nil, words, List.map_drop])⟩
  · cases r

/-- A function that never returns. -/
def stopRule : Rule := fun _ _ _ => some []

theorem stopRule_sound : stopRule.Sound unsafePanic := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ rel; exact rel.elim

/-! ## Arrays -/

/-- `array_new`. The address is any felt. -/
def arrayRule : Rule := fun _ n args => match args with
  | [] => some [{ fresh := 1, stored := [⟨.var n, []⟩], outs := [[.var n, .var n]] }]
  | _ => none

theorem arrayRule_sound : arrayRule.Sound arrayNew := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold arrayRule at r; split at r
  · cases r
    obtain ⟨rfl, _, p, rfl⟩ := rel
    refine ⟨_, .head _, rfl, World.extend w n [(p.val : Int)], World.extend_old _ _ _, noFacts, ?_,
      ?_⟩
    · intro s m _ k t e
      cases List.mem_singleton.mp m
      simp at e
    · have : World.extend w n [(p.val : Int)] n = p.val := World.extend_new w n 0 _
      simp only [List.map_cons, List.map_nil, words, Term.eval, this, ofInt_val]
  · cases r

/-! ## The table -/

/-- **The rule for an implementation of the registry**, with the proof that it is sound for its
relation. `none` refuses the program. -/
def ruleFor : (op : Impl) → Option { r : Rule // ∀ H, r.Sound (op.sem H) }
  | .feltBinOp op => some ⟨_, fun _ => feltRule_sound op⟩
  | .const c => some ⟨_, fun _ => constRule_sound [c]⟩
  | .constCells cs => some ⟨_, fun _ => constRule_sound cs⟩
  | .rename => some ⟨_, fun _ => moveRule_sound⟩
  | .storeTemp => some ⟨_, fun _ => moveRule_sound⟩
  | .dup => some ⟨_, fun _ => dupRule_sound⟩
  | .drop => some ⟨_, fun _ => dropRule_sound⟩
  | .jump => some ⟨_, fun _ => nothingRule_sound⟩
  | .branchAlign _ => some ⟨_, fun _ => nothingRule_sound⟩
  | .finalizeLocals _ => some ⟨_, fun _ => nothingRule_sound⟩
  | .passthrough => some ⟨_, fun _ => passRule_sound⟩
  | .revokeAp => some ⟨_, fun _ => passRule_sound⟩
  | .storeLocal => some ⟨_, fun _ => localRule_sound⟩
  | .allocLocal _ k => some ⟨_, fun _ => allocRule_sound k⟩
  | .feltIsZero => some ⟨_, fun _ => isZeroRule_sound⟩
  | .trim t => some ⟨_, fun _ => trimRule_sound t⟩
  | .u128Add => some ⟨_, fun _ => addRule_sound (2 ^ 128)⟩
  | .smallAdd L => some ⟨_, fun _ => addRule_sound L⟩
  | .sub L => some ⟨_, fun _ => subRule_sound L⟩
  | .intDiff L => some ⟨_, fun _ => diffRule_sound L⟩
  | .signedOverflow sub h _ => some ⟨_, fun _ => signedRule_sound sub h⟩
  | .constrainInt k => some ⟨_, fun _ => constrainRule_sound k⟩
  | .downcastNonnegative k => some ⟨_, fun _ => signRule_sound k⟩
  | .intWideMul => some ⟨_, fun _ => signedMulRule_sound⟩
  | .downcastBoth lo hi => some ⟨_, fun _ => intervalRule_sound lo hi⟩
  | .eq => some ⟨_, fun _ => eqRule_sound⟩
  | .wideMul L => some ⟨_, fun _ => mulRule_sound L⟩
  | .divmod L => some ⟨_, fun _ => divRule_sound L L⟩
  | .boundedDiv N D => some ⟨_, fun _ => divRule_sound N D⟩
  | .constantDiv N D => some ⟨_, fun _ => divRule_constant N D⟩
  | .uint128Divmod => some ⟨_, fun _ => divRule_wide (2 ^ 128) (2 ^ 128)⟩
  | .wideDiv N D _ _ => some ⟨_, fun _ => divRule_wide N D⟩
  | .downcast F T => some ⟨_, fun _ => castRule_sound F T⟩
  | .positiveCast lo F T => some ⟨_, fun _ => castRule_positive lo F T⟩
  | .boolBinary op => some ⟨_, fun _ => boolRule_sound op⟩
  | .boolNot => some ⟨_, fun _ => notRule_sound⟩
  | .enumInit sel pad => some ⟨_, fun _ => initRule_sound sel pad⟩
  | .enumMatch k s₀ s₁ => some ⟨_, fun _ => matchTwoRule_sound k s₀ s₁⟩
  | .enumMatchOne k => some ⟨_, fun _ => matchOneRule_sound k⟩
  | .enumV2 false [k] _ => some ⟨_, fun _ => matchOneRule_sound k⟩
  | .enumMatchN k sizes _ => some ⟨_, fun _ => matchRule_sound k sizes⟩
  | .enumV2 false [a, b] _ => some ⟨_, fun _ => matchTwoRule_sound (max a b) a b⟩
  | .enumV2 false (a :: b :: c :: r) _ => some ⟨_, fun _ => matchRule_sound _ (a :: b :: c :: r)⟩
  | .structConstruct => some ⟨_, fun _ => joinRule_sound⟩
  | .structDeconstruct sizes => some ⟨_, fun _ => splitRule_sound sizes⟩
  | .arrayNew => some ⟨_, fun _ => arrayRule_sound⟩
  | .unsafePanic => some ⟨stopRule, fun _ => stopRule_sound⟩
  | _ => none

/-! ## Controls -/

private def pair : List Cells := [[.var 0], [.var 1], [.var 2]]
private def small : List Fact := [.nonneg (.var 1), .nonneg (.sub (.num (2 ^ 32 - 1)) (.var 1)),
  .nonneg (.var 2), .nonneg (.sub (.num (2 ^ 32 - 1)) (.var 2))]

/-- Both branches of an addition are listed, and a cell without a range is refused. -/
example : ((addRule (2 ^ 32) small 3 pair).map (·.map (·.branch))) = some [0, 1] ∧
    (addRule (2 ^ 32) [] 3 pair).isNone = true := by decide +kernel

private def ones : List Cells := [[.num 0], [.num 1], [.num 1]]

/-- **A rule that forgets the overflow branch is not sound**: `1 + 1` overflows below 2. -/
theorem forgotten_refused : ¬ Rule.Sound (fun fs n args => (addRule 2 fs n args).map (·.take 1))
    (uintOverflowingAdd 2) := by
  intro h
  have given : ((addRule 2 [] 0 ones).map (·.take 1)).isSome = true := by decide +kernel
  obtain ⟨es, e⟩ := Option.isSome_iff_exists.mp given
  have only : ∀ e ∈ es, e.branch = 0 := by
    have : (((addRule 2 [] 0 ones).map (·.take 1)).all fun es =>
        es.all (·.branch == 0)) = true := by
      decide +kernel
    rw [e] at this
    simpa using this
  obtain ⟨x, m, br, _⟩ := h False (fun _ => none) [] 0 ones es (fun _ => 0) 1
    [[Felt.ofInt 0 + 1], [0]] e nofun rfl
    ⟨_, _, _, rfl, by decide +kernel, by decide +kernel⟩
    ⟨_, _, _, 0, rfl, rfl, .inr ⟨rfl, by decide +kernel, by decide +kernel⟩⟩
  exact absurd ((only x m).symm.trans br) (by decide)

end HairyCairoChecker.V1.SourceSierra
