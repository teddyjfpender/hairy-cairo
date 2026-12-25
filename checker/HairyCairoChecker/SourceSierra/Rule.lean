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

theorem one_fact {f : Fact} (h : f.holds w) : Holds w [f] := fun g m => by
  cases List.mem_singleton.mp m; exact h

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

/-! ## Gas

The counter that comes out is a new variable. The source does not count gas, so nothing is known of
it, and no claim speaks about its value. -/

/-- `withdraw_gas`: both exits. -/
def withdrawRule : Rule := fun _ n args => match args with
  | [[p], [_]] =>
    let outs : List Cells := [[.add p (.num 1)], [.var n]]
    some [{ fresh := 1, outs }, { branch := 1, fresh := 1, outs }]
  | _ => none

/-- `redeposit_gas`. -/
def redepositRule : Rule := fun _ n args => match args with
  | [[_]] => some [{ fresh := 1, outs := [[.var n]] }]
  | _ => none

theorem withdrawRule_sound (k : Nat) : withdrawRule.Sound (withdrawGas k) := by
  intro full H fs n args es w b outs r _ fits _ rel
  unfold withdrawRule at r; split at r
  case h_2 => cases r
  next p _ _ =>
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fits
  cases r
  obtain ⟨rc, _, x, e, rfl, how⟩ := rel
  obtain ⟨rfl, _⟩ : Felt.ofInt (p.eval w) = rc ∧ True := by
    simp only [List.map_cons, words, List.map_nil, List.cons.injEq, and_true] at e
    exact ⟨e.1, trivial⟩
  have of : ∀ e : Exit, e.branch = b → e.facts = [] → e.stored = [] →
      e.outs = [[.add p (.num 1)], [.var n]] →
      e.Of full H n w b [[Felt.ofInt (p.eval w) + 1], [x]] := fun e br none none' same => by
    refine ⟨br, World.extend w n [(x.val : Int)], World.extend_old w n _, by rw [none]; exact noFacts,
      by rw [none']; nofun, ?_⟩
    rw [same]
    have new := World.extend_new w n 0 [(x.val : Int)]
    simp only [Nat.add_zero, List.getD_cons_zero] at new
    simp only [List.map_cons, List.map_nil, words, Term.eval, new, ofInt_val,
      ← Term.eval_congr (World.extend_old w n [(x.val : Int)]) fits.1, ofInt_add]
    rfl
  rcases how with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨_, .head _, of _ rfl rfl rfl rfl⟩
  · exact ⟨_, .tail _ (.head _), of _ rfl rfl rfl rfl⟩

theorem redepositRule_sound (k : Nat) : redepositRule.Sound (redepositGas k) := by
  intro full H fs n args es w b outs r _ _ _ rel
  unfold redepositRule at r; split at r
  case h_2 => cases r
  cases r
  obtain ⟨rfl, g, _, rfl⟩ := rel
  refine ⟨_, .head _, rfl, World.extend w n [((g + Felt.ofNat' k).val : Int)],
    World.extend_old w n _, noFacts, nofun, ?_⟩
  have new := World.extend_new w n 0 [((g + Felt.ofNat' k).val : Int)]
  simp only [Nat.add_zero, List.getD_cons_zero] at new
  simp only [List.map_cons, List.map_nil, words, Term.eval, new, ofInt_val]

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

/-- `felt252_div`. The new variable is the residue whose product with the divisor is the dividend. -/
def fieldDivRule : Rule := fun _ n args => match args with
  | [[a], [b]] =>
    let q : Term := .var n
    some [{ fresh := 1, facts := [.same (.sub (.mul q b) a)], hints := [⟨b, q, .num 0, a⟩],
            outs := [[q]] }]
  | _ => none

theorem fieldDivRule_sound : fieldDivRule.Sound felt252Div := by
  intro full H fs n args es w b outs r _ fits _ rel
  unfold fieldDivRule at r; split at r
  case h_2 => cases r
  next a d =>
  cases r
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fits
  obtain ⟨rfl, x, y, q, e, rfl, prod⟩ := rel
  cases e
  have old := World.extend_old w n [(q.val : Int)]
  have new : World.extend w n [(q.val : Int)] n = q.val := World.extend_new w n 0 _
  refine ⟨_, .head _, rfl, World.extend w n [(q.val : Int)], old, one_fact ?_, nofun, ?_⟩
  · simp only [Fact.holds, Term.eval, new, ← Term.eval_congr old fits.1, ← Term.eval_congr old fits.2,
      ← ofInt_eq_iff, ofInt_mul, ofInt_val, prod]
  · simp only [List.map_cons, List.map_nil, words, Term.eval, new, ofInt_val]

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
              hints := [⟨b, q, r, a⟩]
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

/-- The two limbs of a product, under the relation that the verifier of the token enforces. A factor
that is itself the lower limb of a product without an upper limb is written as that product, so
that the search meets a power of the inputs and not a product of new variables. -/
def productRule (hints : List Division) : Rule := fun fs n args => match args with
  | [[a], [b]] =>
    let known := remainders fs hints
    let a := expand known a
    let b := expand known b
    if canonical fs a && canonical fs b && a.below n && b.below n then
      let turn : Term := .num (2 ^ 128 : Nat)
      let top : Term := .num (2 ^ 128 - 1)
      let hi : Term := .var n
      let lo : Term := .var (n + 1)
      let back : Term := .add (.mul hi turn) lo
      some [{ fresh := 2
              facts := [.nonneg (.sub (.mul a b) back), .nonneg (.sub back (.mul a b)),
                .nonneg hi, .nonneg (.sub top hi), .nonneg lo, .nonneg (.sub top lo)]
              hints := [⟨turn, hi, lo, .mul a b⟩]
              outs := [[hi], [lo], [a, b, hi, lo]] }]
    else none
  | _ => none

theorem productRule_sound (hints : List Division) : (productRule hints).Sound guaranteedMul := by
  intro full H fs n args es w b outs r h _ _ rel
  unfold productRule at r; split at r
  · next a₀ d₀ _ _ =>
    have ea₀ := expand_eval (remainders_sound h hints) a₀
    have ed₀ := expand_eval (remainders_sound h hints) d₀
    dsimp only at r
    generalize expand (remainders fs hints) a₀ = a at *
    generalize expand (remainders fs hints) d₀ = d at *
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨ka, kd⟩, fa⟩, fd⟩ := ok
      have va := val_of h ka
      have vd := val_of h kd
      obtain ⟨rfl, _, _, u, v, e, rfl, hu, hv, prod⟩ := rel
      cases e
      obtain ⟨w', old, eu, ev⟩ : ∃ w' : World, (∀ i < n, w i = w' i) ∧ w' n = u.val ∧
          w' (n + 1) = v.val :=
        ⟨World.extend w n [(u.val : Int), (v.val : Int)], World.extend_old _ _ _,
          World.extend_new w n 0 _, World.extend_new w n 1 _⟩
      have ea := Term.eval_congr old fa
      have ed := Term.eval_congr old fd
      have prod : a.eval w * d.eval w = (u.val : Int) * ((2 ^ 128 : Nat) : Int) + v.val := by
        rw [← va, ← vd, ea₀, ed₀]; exact_mod_cast prod
      refine ⟨_, .head _, rfl, w', old, ?_, nofun, ?_⟩
      · intro f m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Fact.holds, Term.eval, eu, ev, ← ea, ← ed] <;> omega
      · simp only [List.map_cons, List.map_nil, words, Term.eval, eu, ev, ← ea, ← ed, ← ea₀, ← ed₀,
          ofInt_val]
    · cases r
  · cases r

/-- The verifier of a product token. The producer already gave the arithmetic. -/
def verifyRule (checks : Nat) : Rule := fun _ _ args => match args with
  | [[p], [_, _, _, _]] => plain [[.add p (.num (checks : Nat))]]
  | _ => none

theorem verifyRule_core {checks : Nat} {args : List Cells} {es : List Exit}
    (r : verifyRule checks fs n args = some es) (br : b = 0)
    (rel : ∃ p a c d e, args.map (cellsDen w) = [[p], [a, c, d, e]] ∧
      outs = [[p + Felt.ofNat' checks]]) : ∃ e ∈ es, e.Of full H n w b outs := by
  unfold verifyRule at r; split at r
  · obtain ⟨_, _, _, _, _, e, rfl⟩ := rel
    cases e
    refine plain_of r br ?_
    simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast]
  · cases r

theorem verifyRule_sound : (verifyRule 9).Sound Sierra.verifyMul := by
  intro full H fs n args es w b outs r _ _ _ rel
  obtain ⟨br, p, a, c, d, e, same, out, _⟩ := rel
  exact verifyRule_core r br ⟨p, a, c, d, e, same, out⟩

theorem verifyRule_compact : (verifyRule (Refine.compactVerifyMulUses true)).Sound
    (Refine.compactVerifyMulSem true) := by
  intro full H fs n args es w b outs r _ _ _ rel
  obtain ⟨br, p, a, c, d, e, same, out, _⟩ := rel
  exact verifyRule_core r br ⟨p, a, c, d, e, same, out⟩

/-! ## Conversions from felts -/

/-- `c` has the residue of `a`, and any integer of `[lo, hi)` with that residue is `c`. -/
def near (fs : List Fact) (lo hi : Int) (a c : Term) : Bool :=
  sameResidue fs (.sub a c) && atLeast fs (.sub c (.num (hi - PRIME))) &&
    atLeast fs (.sub (.num (lo + PRIME - 1)) c)

/-- Conversion of a felt into `[lo, hi)`. If the facts have an integer with this residue within one
turn of the prime, that integer is compared. Otherwise a new variable stands for the only integer
from `lo` on, below one turn, with this residue. -/
def residueRule (lo hi : Int) (yes no : Nat) : Rule := fun fs n args => match args with
  | [[p], [a]] =>
    let done : Term := .add p (.num (yes : Nat))
    let left : Term := .add p (.num (no : Nat))
    match (representatives fs a).find? (near fs lo hi a) with
    | some c =>
      some [{ facts := [.nonneg (.sub c (.num lo)), .nonneg (.sub (.num (hi - 1)) c)],
              outs := [[done], [c]] },
        { branch := 1, facts := [.nonneg (.sub (.num (lo - 1)) c)], outs := [[left]] },
        { branch := 1, facts := [.nonneg (.sub c (.num hi))], outs := [[left]] }]
    | none =>
      let c : Term := .var n
      some [{ fresh := 1, outs := [[done], [c]]
              facts := [.same (.sub a c), .nonneg (.sub c (.num lo)),
                .nonneg (.sub (.num (hi - 1)) c)] },
        { branch := 1, fresh := 1, outs := [[left]]
          facts := [.same (.sub a c), .nonneg (.sub c (.num lo)), .nonneg (.sub c (.num hi)),
            .nonneg (.sub (.num (lo + PRIME - 1)) c)] }]
  | _ => none

theorem near_same {a b : Int} (h : Felt.ofInt a = Felt.ofInt b) (lo : -(PRIME : Int) < a - b)
    (hi : a - b < PRIME) : a = b := by
  have := small (ofInt_eq_iff.mp h) lo hi; omega

theorem residueRule_sound (lo hi : Int) (yes no : Nat) {sem : LibfuncSem}
    (means : ∀ {b : Nat} {vs ws : List Sierra.Value}, sem.rel b vs ws → ∃ rc x, vs = [[rc], [x]] ∧
      ((b = 0 ∧ ws = [[rc + Felt.ofNat' yes], [x]] ∧ Sierra.represents x lo hi) ∨
        (b = 1 ∧ ws = [[rc + Felt.ofNat' no]] ∧ ¬ Sierra.represents x lo hi))) :
    (residueRule lo hi yes no).Sound sem := by
  intro full H fs n args es w b outs r h fits _ rel
  obtain ⟨_, _, e, rel⟩ := means rel
  unfold residueRule at r; split at r
  case h_2 => cases r
  next p a _ =>
  cases e
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fits
  dsimp only at r
  split at r
  · next c e =>
    cases r
    have ok := List.find?_some e
    simp only [near, Bool.and_eq_true] at ok
    have eq := sameResidue_sound h ok.1.1
    have low := atLeast_sound h ok.1.2
    have high := atLeast_sound h ok.2
    simp only [Term.eval] at eq low high
    have eq := ofInt_eq_iff.mpr eq
    simp only [eq] at rel
    rcases rel with ⟨rfl, rfl, i, i0, i1, same⟩ | ⟨rfl, rfl, out⟩
    · have same := near_same same (by omega) (by omega)
      refine ⟨_, .head _, .plain rfl (fun g m => ?_) rfl ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · simp only [Fact.holds, Term.eval]; omega
        · cases List.mem_singleton.mp m
          simp only [Fact.holds, Term.eval]; omega
      · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast]
    · by_cases l : c.eval w < lo
      · refine ⟨_, .tail _ (.head _), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast]
      · have : ¬ c.eval w < hi := fun q => out ⟨_, by omega, q, rfl⟩
        refine ⟨_, .tail _ (.tail _ (.head _)), .plain rfl (one_fact ?_) rfl ?_⟩
        · simp only [Fact.holds, Term.eval]; omega
        · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast]
  · cases r
    have fresh : ∀ c : Int, World.extend w n [c] n = c := fun c => World.extend_new w n 0 _
    have kept : ∀ c : Int, a.eval (World.extend w n [c]) = a.eval w ∧
        p.eval (World.extend w n [c]) = p.eval w := fun c =>
      ⟨(Term.eval_congr (World.extend_old w n [c]) fits.2).symm,
        (Term.eval_congr (World.extend_old w n [c]) fits.1).symm⟩
    rcases rel with ⟨rfl, rfl, i, i0, i1, same⟩ | ⟨rfl, rfl, out⟩
    · refine ⟨_, .head _, rfl, World.extend w n [i], World.extend_old _ _ _, ?_, nofun, ?_⟩
      · intro f m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> simp only [Fact.holds, Term.eval, fresh, (kept i).1]
        · exact ofInt_eq_iff.mp same
        all_goals omega
      · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast,
          fresh, (kept i).2, same]
    · have pos : (0 : Int) < PRIME := by rw [PRIME_eq]; decide
      let c := lo + (a.eval w - lo) % PRIME
      have c0 : lo ≤ c := by have := Int.emod_nonneg (a.eval w - lo) (Int.ne_of_gt pos); omega
      have c1 : c < lo + PRIME := by have := Int.emod_lt_of_pos (a.eval w - lo) pos; omega
      have same : Felt.ofInt (a.eval w) = Felt.ofInt c := by
        rw [ofInt_eq_iff, ofInt_zero_iff]
        have := Int.dvd_self_sub_emod (x := a.eval w - lo) (m := PRIME)
        rwa [show a.eval w - lo - (a.eval w - lo) % PRIME = a.eval w - c by omega] at this
      have c2 : ¬ c < hi := fun q => out ⟨c, c0, q, same⟩
      refine ⟨_, .tail _ (.head _), rfl, World.extend w n [c], World.extend_old _ _ _,
        ?_, nofun, ?_⟩
      · intro f m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl <;>
          simp only [Fact.holds, Term.eval, fresh, (kept c).1]
        · exact ofInt_eq_iff.mp same
        all_goals omega
      · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast,
          (kept c).2]

theorem residueRule_downcast (lo hi : Int) :
    (residueRule lo hi 2 3).Sound (Sierra.fieldDowncast lo hi) :=
  residueRule_sound lo hi 2 3 id

theorem residueRule_interval {shift len : Nat} (size : len ≤ PRIME) (yes no : Nat) :
    (residueRule (-shift) (len - shift) yes no).Sound (Sierra.intoInterval shift len yes no) := by
  refine residueRule_sound _ _ yes no fun {b vs ws} rel => ?_
  obtain ⟨rc, x, e, rel⟩ := rel
  have iff := Sierra.represents_iff (lo := -(shift : Int)) (hi := len - shift) (x := x) (by omega)
  rw [Int.neg_neg, show ((len : Int) - shift - -shift).toNat = len by omega] at iff
  refine ⟨rc, x, e, rel.imp (fun ⟨b, c, d⟩ => ⟨b, c, iff.mpr d⟩)
    fun ⟨b, c, d⟩ => ⟨b, c, fun r => ?_⟩⟩
  have := iff.mp r; omega

/-- `u128s_from_felt252`: one limb, or two limbs of which the upper one is not zero. -/
def limbsRule : Rule := fun fs n args => match args with
  | [[p], [a]] =>
    let turn : Term := .num (2 ^ 128 : Nat)
    let c : Term := if canonical fs a then a else .var n
    let hi : Term := .var (n + 1)
    let lo : Term := .var (n + 2)
    let back : Term := .add (.mul hi turn) lo
    let whole : List Fact := [.same (.sub a c), .nonneg c,
      .nonneg (.sub (.sub primeTerm c) (.num 1))]
    some [{ fresh := 3, outs := [[.add p (.num (1 : Nat))], [c]]
            facts := whole ++ [.nonneg (.sub (.sub turn (.num 1)) c)] },
      { branch := 1, fresh := 3, hints := [⟨turn, hi, lo, c⟩]
        outs := [[.add p (.num (3 : Nat))], [hi], [lo]]
        facts := whole ++ [.nonneg (.sub c turn), .nonneg (.sub c back), .nonneg (.sub back c),
          .nonneg (.sub hi (.num 1)), .nonneg lo, .nonneg (.sub (.sub turn (.num 1)) lo)] }]
  | _ => none

theorem limbsRule_sound : limbsRule.Sound Sierra.uint128sFromFelt := by
  intro full H fs n args es w b outs r h fits _ rel
  unfold limbsRule at r; split at r
  case h_2 => cases r
  next p a _ =>
  cases r
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fits
  obtain ⟨_, x, e, rel⟩ := rel
  cases e
  obtain ⟨x, ex⟩ : ∃ x, x = Felt.ofInt (a.eval w) := ⟨_, rfl⟩
  simp only [← ex] at rel
  have lt := x.isLt
  have whole : ∀ y : Felt, Felt.ofNat' y.val = y := fun y => by rw [← Felt.ofInt_natCast, ofInt_val]
  -- The canonical integer of the felt, in a world with values for the limbs.
  have canon : ∀ (u v : Int), let w' := World.extend w n [x.val, u, v]
      (if canonical fs a then a else (.var n : Term)).eval w' = x.val ∧ a.eval w' = a.eval w ∧
      p.eval w' = p.eval w ∧ w' (n + 1) = u ∧ w' (n + 2) = v := by
    intro u v
    have old := World.extend_old w n [(x.val : Int), u, v]
    refine ⟨?_, (Term.eval_congr old fits.2).symm, (Term.eval_congr old fits.1).symm,
      World.extend_new w n 1 _, World.extend_new w n 2 _⟩
    split
    · next ok => rw [← Term.eval_congr old fits.2, ← val_of h ok, ← ex]
    · exact World.extend_new w n 0 _
  have same : Felt.ofInt (a.eval w - x.val) = 0 := by
    rw [← ofInt_eq_iff, ofInt_val, ex]
  rcases rel with ⟨rfl, rfl, small⟩ | ⟨rfl, u, v, rfl, un, vs, split⟩
  · obtain ⟨c, ea, ep, _, _⟩ := canon 0 0
    refine ⟨_, .head _, rfl, _, World.extend_old w n [(x.val : Int), 0, 0], ?_, nofun, ?_⟩
    · intro f m
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl <;>
        simp only [Fact.holds, Term.eval, c, ea, same] <;> omega
    · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast, c,
        ep, whole]
  · obtain ⟨c, ea, ep, eu, ev⟩ := canon u.val v.val
    refine ⟨_, .tail _ (.head _), rfl, _, World.extend_old w n [(x.val : Int), u.val, v.val], ?_,
      nofun, ?_⟩
    · intro f m
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Fact.holds, Term.eval, c, ea, same, eu, ev] <;> omega
    · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast, ep,
        eu, ev, whole]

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
  | .feltDiv => some ⟨_, fun _ => fieldDivRule_sound⟩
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
  | .verifyMul => some ⟨_, fun _ => verifyRule_sound⟩
  | .compactMul => some ⟨_, fun _ => verifyRule_compact⟩
  | .fieldDowncast lo hi => some ⟨_, fun _ => residueRule_downcast lo hi⟩
  | .narrowInterval _ len =>
    if size : len ≤ PRIME then some ⟨_, fun _ => residueRule_interval size _ _⟩ else none
  | .wideInterval len =>
    if size : len ≤ PRIME then some ⟨residueRule (-(0 : Nat)) (len - (0 : Nat)) 3 3,
      fun _ => residueRule_interval size 3 3⟩ else none
  | .uint128sFromFelt => some ⟨_, fun _ => limbsRule_sound⟩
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
  | .withdrawGas k => some ⟨withdrawRule, fun _ => withdrawRule_sound k⟩
  | .redepositGas k => some ⟨redepositRule, fun _ => redepositRule_sound k⟩
  | _ => none

/-! ## Controls -/

private def pair : List Cells := [[.var 0], [.var 1], [.var 2]]
private def small : List Fact := [.nonneg (.var 1), .nonneg (.sub (.num (2 ^ 32 - 1)) (.var 1)),
  .nonneg (.var 2), .nonneg (.sub (.num (2 ^ 32 - 1)) (.var 2))]

/-- Both branches of an addition are listed, and a cell without a range is refused. -/
example : ((addRule (2 ^ 32) small 3 pair).map (·.map (·.branch))) = some [0, 1] ∧
    (addRule (2 ^ 32) [] 3 pair).isNone = true := by decide +kernel

private def ones : List Cells := [[.num 0], [.num 1], [.num 1]]

/-- A felt without a range gets a new variable. A signed integer is compared itself, and both ways
to be negative or too large are listed. -/
example : ((residueRule 0 (2 ^ 64) 2 3 [] 2 [[.var 0], [.var 1]]).map (·.map (·.fresh))) =
      some [1, 1] ∧
    ((residueRule 0 (2 ^ 64) 2 3 [.nonneg (.add (.var 1) (.num (2 ^ 63))),
      .nonneg (.sub (.num (2 ^ 63 - 1)) (.var 1))] 2 [[.var 0], [.var 1]]).map (·.map (·.fresh))) =
      some [0, 0, 0] ∧
    (productRule [] [] 3 (pair.drop 1)).isNone = true := by decide +kernel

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
