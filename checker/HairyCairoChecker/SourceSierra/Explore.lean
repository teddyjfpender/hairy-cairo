import HairyCairoChecker.SourceSierra.Purse
import HairyCairoChecker.SourceSierra.Recorded
import HairyCairoSpec.Cairo.Equal
import HairyCairoSpec.SourceSierra.CutPoint
import HairyCairoSpec.SourceSierra.Execute

/-!
# Source and Sierra side by side

`explore` follows every path of a Sierra function on symbolic cells and runs the source next to it.
The source moves only when Sierra returns or calls, because the facts of the path then decide most
tests. A test that stays open splits the path. A call uses a cut point of the table. A Sierra loop is
a function that calls itself, so a cut point may also start at a loop of the source. The result is
the list of all endings, each with its facts, the Sierra results and the ending of the source.

`explore_sound` says that the list is complete: every finished Sierra run shows one of these
endings, and the source shows the same one. The arithmetic search inside is untrusted.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra
open HairyCairoSpec.Sierra (RunContext)

/-! ## States and endings -/

/-- A pair of states on one path. -/
structure State where
  /-- The number of variables. -/
  ints : Nat
  /-- What holds on the path. -/
  facts : List Fact
  /-- What is known of the heap. -/
  heap : List Stored := []
  /-- Divisions that Sierra computed. Untrusted. -/
  hints : List Division := []
  /-- The Sierra statement. -/
  pc : Nat
  /-- The Sierra variables. -/
  store : Refine.Env Cells
  /-- The source. -/
  src : SCfg
  /-- The source has left its start. Before that, a call to the function of the path itself is the
  next round and not this one. Untrusted. -/
  moved : Bool := false
  /-- Gas sites that the source passed since the last step of Sierra. Untrusted. -/
  sites : Nat := 0
  /-- The gas counter, while it is followed. -/
  purse : Option Purse := none

/-- The account of the counter holds, if there is one. The two numbers bound the counter at the start. -/
def State.Owes (price : Nat) (s : State) (w : World) (v least : Nat) (most : Int) :
    Prop :=
  ∀ u, s.purse = some u → Owed price least most u.rise (u.value w) (spentFocus s.src.focus) v

/-- One ending of a function on both sides. -/
structure Alt where
  /-- The number of variables. -/
  ints : Nat
  /-- What holds there. -/
  facts : List Fact
  /-- What is known of the heap. -/
  heap : List Stored
  /-- The Sierra results. -/
  outs : List Cells
  /-- How the source ends. -/
  ending : SEnd
  /-- Divisions that Sierra computed. Untrusted. -/
  hints : List Division := []
  /-- The position of the gas counter in the results, and what was added to it (`Purse.rise`). -/
  purse : Option (Nat × Int) := none

/-- What holds in a world. -/
def Known (full : Prop) (H : RunContext) (w : World) (fs : List Fact) (hs : List Stored) : Prop :=
  Holds w fs ∧ ∀ h ∈ hs, h.holds full H.heap w

/-- The account of the counter holds for these results. -/
def Alt.Owes (price : Nat) (a : Alt) (vs : List Refine.Value) (r : Cairo.Res Cairo.Opd)
    (v least : Nat) (most : Int) : Prop :=
  ∀ i rise, a.purse = some (i, rise) → Owed price least most rise (coin vs i) (spentResult r) v

/-- The ending describes these results, for some values of the variables from `n` on. -/
def Alt.Of (price : Nat) (full : Prop) (H : RunContext) (n : Nat) (w : World) (least : Nat) (most : Int)
    (vs : List Refine.Value) (r : Cairo.Res Cairo.Opd) (a : Alt) : Prop :=
  ∃ (w' : World) (v : Nat), (∀ i < n, w i = w' i) ∧ Known full H w' a.facts a.heap ∧
    vs = a.outs.map (cellsDen w') ∧ r = a.ending.den w' v ∧ a.Owes price vs r v least most

/-- The variables of a cut point: those of the terms, the gas sites passed, and two bounds of the gas
counter at the start. -/
abbrev Walk := World × Nat × Nat × Int

/-- The claim that these are all endings from the state on. -/
noncomputable def State.goal (P : Cairo.Program) (price : Nat) (full : Prop) (H : RunContext) (s : State)
    (as : List Alt) :
    Goal where
  W := Walk
  inv w := Known full H w.1 s.facts s.heap ∧ s.Owes price w.1 w.2.1 w.2.2.1 w.2.2.2
  pc := s.pc
  store w := s.store.map (cellsDen w.1)
  visits w := w.2.1
  src w := fun cut => (s.src.den w.1 w.2.1).den P cut
  post w vs r := ∃ a ∈ as, a.Of price full H s.ints w.1 w.2.2.1 w.2.2.2 vs r

/-- The state mentions only its own variables. -/
def State.within (s : State) : Bool :=
  (s.facts.all fun f => f.term.below s.ints) &&
  (s.heap.all fun h => h.start.below s.ints && h.cells.all (Term.below s.ints)) &&
  (s.store.all fun x => x.2.all (Term.below s.ints)) && s.src.within s.ints

/-! ## The table -/

/-- Where the source of a cut point starts. -/
inductive Start where
  /-- At the entry of a function. -/
  | fn (f : Nat)
  /-- At a loop. -/
  | loop (e : Cairo.Expr)

/-- The part of the source that runs there. -/
def Start.focus : Start → SFocus
  | .fn f => .enter f
  | .loop e => .eval e

/-- The source is there. -/
def Start.here : Start → SFocus → Bool
  | .fn f, .enter g => f == g
  | .loop e, .eval e' => e.same e'
  | _, _ => false

theorem Start.here_sound : ∀ {b : Start} {g : SFocus}, b.here g = true → g = b.focus
  | .fn _, .enter _, h => by rw [show _ = _ from beq_iff_eq.mp h]; rfl
  | .loop _, .eval _, h => by rw [Cairo.Expr.eq_of_same h]; rfl

/-- **A cut point**: a function for one shape of its arguments. -/
structure Point where
  /-- The number of variables in the arguments. -/
  ints : Nat
  /-- Ranges of the arguments. -/
  facts : List Fact
  /-- The Sierra entry. -/
  pc : Nat
  /-- The Sierra parameters. -/
  names : List Nat
  /-- Their cells. -/
  params : List Cells
  /-- The start of the source and its frame. A Sierra helper that the source does not have gets
  none. -/
  fn : Option (Start × List SV)
  /-- All endings. -/
  alts : List Alt
  /-- The position of the gas counter in the parameters, if it is followed. -/
  purse : Option Nat := none

/-- The source configuration at the start. A helper runs next to a source that does nothing. -/
def startCfg : Option (Start × List SV) → SCfg
  | some (b, env) => ⟨b.focus, [], env⟩
  | none => ⟨.give (.val .unit), [], []⟩

/-- The state at the start. -/
def Point.start (c : Point) : State :=
  { ints := c.ints, facts := c.facts, pc := c.pc, store := Refine.Env.ofList c.names c.params,
    src := startCfg c.fn, purse := c.purse.bind fun i => match c.params[i]? with
      | some [x] => some ⟨x, 0⟩
      | _ => none }

/-- The claim of a cut point. -/
noncomputable def Point.goal (P : Cairo.Program) (price : Nat) (full : Prop) (H : RunContext) (c : Point) :
    Goal :=
  c.start.goal P price full H c.alts

/-! ## Exploration -/

/-- A constant fact that is true. It says nothing, and a long program collects many. -/
def idle : Fact → Bool
  | .nonneg t => match t.toPoly with | .num k => decide (0 ≤ k) | _ => false
  | .same t => match t.toPoly with | .num k => decide (k % PRIME = 0) | _ => false
  | .differ _ => false

/-- The facts of `new` that add something to `old`. -/
def novel (old new : List Fact) : List Fact := new.filter fun f => !old.contains f && !idle f

theorem novel_sound {w : World} {old new : List Fact} (h : Holds w new) : Holds w (novel old new) :=
  fun f m => h f (List.mem_filter.mp m).1

/-- What a Sierra function stands for in the source. -/
inductive Role where
  /-- A source function. A special copy has some arguments built in. -/
  | fn (f : Nat) (special : Bool)
  /-- A loop. -/
  | loop

/-- What an exploration works on. -/
structure Context where
  /-- The Sierra program. -/
  p : V1.Sierra
  /-- Gas amounts. -/
  md : Meta
  /-- The source program. -/
  P : Cairo.Program
  /-- Entries of Sierra functions with their roles. The others are helpers. Untrusted. -/
  roles : List (Nat × Role)
  /-- Entries of Sierra functions on a call cycle, with a name of the cycle. Untrusted. -/
  cycles : List (Nat × Nat) := []
  /-- The Sierra program has a gas counter. A run may then end where the source has a gas site. -/
  metered : Bool := false
  /-- The greatest amount that a withdrawal may take. -/
  price : Nat := 0

/-- Why an exploration stopped. -/
inductive Stop where
  /-- The table has no cut point for this call, with these arguments. The point has no endings yet. -/
  | need (c : Point) (s : State) (args : List Cells)
  /-- Refused at a Sierra statement. -/
  | refuse (pc : Nat) (why : String)

/-- Explores several states and drops the impossible ones. -/
def gatherAll (f : State → Except Stop (List Alt)) : List State → Except Stop (List Alt)
  | [] => .ok []
  | s :: ss =>
    if refuted s.facts then gatherAll f ss
    else match f s with
      | .error e => .error e
      | .ok as => match gatherAll f ss with
        | .error e => .error e
        | .ok bs => .ok (as ++ bs)

/-- `gatherAll`. The only next state is not tested, because a test costs more than a step. -/
def gather (f : State → Except Stop (List Alt)) : List State → Except Stop (List Alt)
  | [s] => f s
  | ss => gatherAll f ss

/-- Bounds that a new fact gives to a term that is not zero. -/
def sharpened (new old : List Fact) : List Fact :=
  if new.isEmpty then [] else old.flatMap fun
    | .differ t => if new.any fun f => f matches .nonneg _ then apartFacts (new ++ old) t else []
    | _ => []

theorem sharpened_sound {w : World} {new old : List Fact} (h : Holds w (new ++ old)) :
    Holds w (sharpened new old) := by
  unfold sharpened
  split
  · nofun
  · intro f m
    obtain ⟨g, mem, m⟩ := List.mem_flatMap.mp m
    split at m
    · split at m
      · exact apartFacts_sound h (h _ (List.mem_append_right _ mem)) f m
      · cases m
    · cases m

/-- The counter after a library function. It is lost after an amount above `price`, and where the
function takes another cell than the counter. `n` is the number of variables. -/
def Purse.step (price n : Nat) (op : Impl) (args outs : List Cells) (u : Purse) : Option Purse :=
  match op, args, outs with
  | .withdrawGas k, [_, [g]], [_, [r]] =>
    if g.same u.cell && decide (k ≤ price) then some { u with cell := r } else none
  | .redepositGas k, [[g]], [[r]] => if g.same u.cell then some ⟨r, u.rise + k⟩ else none
  | .withdrawGas _, _, _ | .redepositGas _, _, _ => none
  | _, _, _ => if u.cell.below n then some u else none

/-- The state at the target `t` of an exit. -/
def State.next (s : State) (args : List Nat) (purse : Option Purse) (e : Exit) (t : Nat × List Nat) :
    State :=
  let facts := novel s.facts e.facts ++ s.facts
  let more := hintFacts facts e.hints s.hints ++ sharpened (novel s.facts e.facts) s.facts
  { ints := s.ints + e.fresh, facts := novel facts more ++ facts,
    heap := e.stored ++ s.heap,
    hints := e.hints ++ s.hints, pc := t.1, store := (s.store.drop args).setAll t.2 e.outs,
    src := s.src, moved := s.moved, purse }

/-- The state after one exit of a library function. -/
def State.after (s : State) (targets : List (Nat × List Nat)) (args : List Nat) (purse : Option Purse)
    (e : Exit) : Option State := (targets[e.branch]?).map (s.next args purse e)

/-- The exits of an append. With `full` the element is in memory. -/
def appendExits (s : State) : List Cells → Option (List Exit)
  | [[a, b], v] =>
    let grown := match v, s.heap.find? fun h => Term.same a h.start &&
        Term.same b (.add h.start (.num (h.cells.length : Nat))) with
      | [x], some h => [⟨h.start, h.cells ++ [x]⟩]
      | _, _ => []
    some [{ stored := grown, outs := [[a, .add b (.num (v.length : Nat))]] }]
  | _ => none

/-- The exits of a statement. -/
def exits (s : State) (op : Impl) (args : List Cells) : Option (List Exit) :=
  if op = .arrayAppend then appendExits s args
  else if (checkedSem op).isSome then (checkedRule s.hints op).1 s.facts s.ints args
  else (ruleFor op).bind fun r => r.1 s.facts s.ints args

/-- A fact is shown. -/
def shows (fs : List Fact) : Fact → Bool
  | .nonneg t => atLeast fs t
  | .same t => vanishes fs t
  | .differ t => apart fs t

/-- The cells are shown to be equal. -/
def sameCells (fs : List Fact) : Cells → Cells → Bool
  | [], [] => true
  | a :: as, b :: bs => vanishes fs (.sub a b) && sameCells fs as bs
  | _, _ => false

/-- `sameCells` for each value. -/
def sameValues (fs : List Fact) : List Cells → List Cells → Bool
  | [], [] => true
  | a :: as, b :: bs => sameCells fs a b && sameValues fs as bs
  | _, _ => false

/-- The source is where the cut point starts. -/
def sameSource (fs : List Fact) (g : Nat → Term) (src : SCfg) : Option (Start × List SV) → Bool
  | none => true
  | some (b, env) => b.here src.focus && SV.agrees fs src.env (SV.substs g env)

/-- The counter of the cut point is the one of the call. A helper does not follow it. -/
def Point.takes (c : Point) (s : State) (args : List Cells) : Bool :=
  match c.purse with
  | none => true
  | some i => c.fn.isSome && match s.purse, args[i]? with
    | some u, some [x] => x.same u.cell
    | _, _ => false

/-- The cut point applies to these arguments, with these values of its variables. -/
def Point.applies (c : Point) (s : State) (pc : Nat) (names : List Nat) (args : List Cells)
    (vals : List Term) : Bool :=
  let g := fun i => vals.getD i (.num 0)
  c.pc == pc && c.names == names && vals.all (Term.below s.ints) &&
    sameValues s.facts args (c.params.map fun x => x.map (Term.subst g)) &&
    (c.facts.all fun f => shows s.facts (f.subst g)) && sameSource s.facts g s.src c.fn &&
    c.takes s args

/-- The variables of an ending, seen from the caller. -/
def Point.names' (c : Point) (s : State) (vals : List Term) : Nat → Term :=
  fun i => if i < c.ints then vals.getD i (.num 0) else .var (s.ints + (i - c.ints))

/-- The source after the call. -/
def resumeAt (src : SCfg) (e : SEnd) : Option (Start × List SV) → SCfg
  | none => src
  | some _ => match e.focus with
    | .stop d => ⟨.stop d, [], []⟩
    | .out => ⟨.out, [], []⟩
    | f => ⟨f, src.stack, e.env⟩

/-- The counter after a call. A function without a counter leaves it alone. Its source must not run out of
gas, because the counter does not show that. -/
def State.purseBack (s : State) (c : Point) (g : Nat → Term) (a : Alt) : Option Purse :=
  match c.purse with
  | none => if c.fn.isSome && spentFocus a.ending.focus then none else s.purse.bind fun u => if u.cell.below s.ints then some u else none
  | some _ => match s.purse, a.purse with
    | some u, some (i, rise) => match a.outs[i]? with
      | some [x] => some ⟨x.subst g, u.rise + rise⟩
      | _ => none
    | _, _ => none

/-- The state after a call that ended like this. -/
def State.back (s : State) (c : Point) (vals : List Term) (args xs : List Nat) (a : Alt) : State :=
  let g := c.names' s vals
  let facts := novel s.facts (a.facts.map (Fact.subst g)) ++ s.facts
  let hints := a.hints.map fun d => ⟨d.by_.subst g, d.quot.subst g, d.rem.subst g, d.whole.subst g⟩
  { s with
    ints := s.ints + (a.ints - c.ints)
    facts := novel facts (callFacts facts hints s.hints) ++ facts
    heap := (a.heap.map fun h => ⟨h.start.subst g, h.cells.map (Term.subst g)⟩) ++ s.heap
    hints := hints ++ s.hints
    pc := s.pc + 1
    store := (s.store.drop args).setAll xs (a.outs.map fun x => x.map (Term.subst g))
    src := resumeAt s.src (a.ending.subst g) c.fn
    moved := s.moved || c.fn.isSome
    sites := 0
    purse := s.purseBack c g a }

/-- Untrusted choices: the values of the variables of a cut point, and a new cut point. -/
structure Guess where
  /-- Values for the variables. -/
  instantiate : Point → State → List Cells → List Term
  /-- A cut point for a call that the table does not cover. -/
  propose : Context → State → SFunc → Option Role → List Cells → Point

/-- Gas sites that the source may pass without a step of Sierra. It stops a search along a loop
that Sierra does not run. -/
def patience : Nat := 32

/-- The counter after a step of the source to `c`. A source without gas does not go on. -/
def State.kept (s : State) (c : SCfg) : Option Purse :=
  if spentFocus s.src.focus || spentFocus c.focus then none else s.purse

/-- A step of the source, with the states after it. -/
def State.source (cx : Context) (s : State) : Except Stop (List State) :=
  match s.src.step cx.P s.facts s.hints with
  | .go c => .ok [{ s with src := c, moved := true, purse := s.kept c }]
  | .tick c => if s.sites < patience then
      .ok [{ s with src := c, moved := true, sites := s.sites + 1, purse := s.kept c }]
    else .error (.refuse s.pc "a source loop that Sierra does not run")
  | .ask f => .ok [{ s with facts := novel s.facts (f.learn s.facts) ++ s.facts },
      { s with facts := novel s.facts (f.neg.learn s.facts) ++ s.facts }]
  | .refuse why => .error (.refuse s.pc why)

/-- The states after a call through the table. -/
def State.call (gs : Guess) (cx : Context) (T : List Point) (s : State) (f : SFunc)
    (args xs : List Nat) (g : Option Role) : Except Stop (List State) :=
  match s.store.get args with
  | none => .error (.refuse s.pc "a missing variable")
  | some cells =>
    let names := f.params.map (·.1)
    if s.within then
      match T.find? fun c => c.pc == f.entry &&
          c.applies s f.entry names cells (gs.instantiate c s cells) with
      | some c => .ok (c.alts.map (s.back c (gs.instantiate c s cells) args xs))
      | none => .error (.need (gs.propose cx s f g cells) s cells)
    else .error (.refuse s.pc "a variable out of scope")

/-- The states after a library function. One that returns tokens counts only if they are verified in the
same function. -/
def State.invoke (cx : Context) (s : State) (op : Impl) (args : List Nat) (brs : List SBranch) :
    Except Stop (List State) :=
  match s.store.get args with
  | none => .error (.refuse s.pc "a missing variable")
  | some cells =>
    if s.within && cells.all (fun c => c.all (Term.below s.ints)) then
      if unverified cx.p cx.md s.pc op then
        .error (.refuse s.pc s!"library function {repr op}")
      else match exits s op cells with
        | some es => .ok (es.filterMap fun e => s.after (branchTargets s.pc brs) args
            (s.purse.bind (·.step cx.price s.ints op cells e.outs)) e)
        | none => .error (.refuse s.pc s!"library function {repr op} on these arguments")
    else .error (.refuse s.pc "a variable out of scope")

/-- The library function is `withdraw_gas`. -/
def withdraws : Impl → Bool
  | .withdrawGas _ => true
  | _ => false

/-- The state after a `withdraw_gas`, at a gas site of the source. The site is passed on the path to
`paid`, the target of the successful exit. On the other path the source has no gas left. Either would
be right on each path, because the claim does not say when a withdrawal fails. This choice refuses a
program that goes on without gas and stops with it. -/
def State.paid (P : Cairo.Program) (paid : Option Nat) (s : State) : State :=
  if s.src.atSite P then
    if some s.pc = paid then match s.src.step P s.facts [] with
      | .tick c => { s with
          src := c, moved := true, sites := 0
          purse := (s.kept c).map fun u => { u with rise := u.rise - share } }
      | _ => { s with purse := none }
    else { s with src := ⟨.out, [], []⟩, moved := true, sites := 0 }
  else { s with purse := none }

/-- Results that are the lower limb of a product without an upper limb are written as the product.
The caller then sees them in terms of its arguments. -/
def State.results (s : State) (outs : List Cells) : List Cells :=
  let known := remainders s.facts (among s.hints outs.flatten)
  outs.map fun x => x.map (expand known)

/-- The source is about to do what the role says. -/
def Role.next : Role → SFocus → Bool
  | .fn f _, .enter g => f == g
  | .loop, .eval (.loop _ _) => true
  | _, _ => false

/-- **All endings from a state on.** -/
def explore (gs : Guess) (cx : Context) (T : List Point) : Nat → State → Except Stop (List Alt)
  | 0, s => .error (.refuse s.pc "too many steps")
  | n + 1, s =>
    let go := fun (r : Except Stop (List State)) => match r with
      | .ok ss => gather (explore gs cx T n) ss
      | .error e => .error e
    match cx.p.stmts[s.pc]? with
    | none => .error (.refuse s.pc "no such statement")
    | some (.ret args) => match s.src.ending? with
      | none => go (s.source cx)
      | some e => match s.store.get args with
        | some outs => .ok [⟨s.ints, s.facts, s.heap, s.results outs, e, s.hints,
            s.purse.bind fun u => (u.find outs).map (·, max 0 u.rise)⟩]
        | none => .error (.refuse s.pc "a missing variable")
    | some (.invoke ..) => match sourceAt cx.p cx.md s.pc with
      | some (op, args, brs) =>
        if withdraws op && !s.src.atSite cx.P then match s.src.ending? with
          | none => go (s.source cx)
          | some _ => .error (.refuse s.pc "a withdrawal that the source does not make")
        else if withdraws op then
          go ((s.invoke cx op args brs).map fun ss => ss.map
            (·.paid cx.P (((branchTargets s.pc brs)[0]?).map Prod.fst)))
        else go (s.invoke cx op args brs)
      | none => match directCallAt cx.p cx.md s.pc with
        | none => .error (.refuse s.pc "a library function without a meaning")
        | some (f, args, xs) => match cx.roles.lookup f.entry with
          | none => go (s.call gs cx T f args xs none)
          | some r =>
            if s.moved && r.next s.src.focus then go (s.call gs cx T f args xs (some r))
            else match s.src.ending? with
              | none => go (s.source cx)
              | some _ => .error (.refuse s.pc "a call that the source does not make")

end HairyCairoChecker.V1.SourceSierra
