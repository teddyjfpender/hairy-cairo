import HairyCairoChecker.SourceSierra.Recorded
import HairyCairoChecker.SourceSierra.Rule
import HairyCairoSpec.SourceSierra.CutPoint
import HairyCairoSpec.SourceSierra.Execute

/-!
# Source and Sierra side by side

`explore` follows every path of a Sierra function on symbolic cells and runs the source next to it.
The source moves only when Sierra returns or calls, because the facts of the path then decide most
tests. A test that stays open splits the path. A call uses a cut point of the table. The result is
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

/-- What holds in a world. -/
def Known (full : Prop) (H : RunContext) (w : World) (fs : List Fact) (hs : List Stored) : Prop :=
  Holds w fs ∧ ∀ h ∈ hs, h.holds full H.heap w

/-- The ending describes these results, for some values of the variables from `n` on. -/
def Alt.Of (full : Prop) (H : RunContext) (n : Nat) (w : World) (vs : List Refine.Value)
    (r : Cairo.Res Cairo.Opd) (a : Alt) : Prop :=
  ∃ (w' : World) (v : Nat), (∀ i < n, w i = w' i) ∧ Known full H w' a.facts a.heap ∧
    vs = a.outs.map (cellsDen w') ∧ r = a.ending.den w' v

/-- The claim that these are all endings from the state on. -/
noncomputable def State.goal (P : Cairo.Program) (full : Prop) (H : RunContext) (s : State)
    (as : List Alt) :
    Goal where
  W := World × Nat
  inv w := Known full H w.1 s.facts s.heap
  pc := s.pc
  store w := s.store.map (cellsDen w.1)
  visits w := w.2
  src w := fun cut => (s.src.den w.1 w.2).den P cut
  post w vs r := ∃ a ∈ as, a.Of full H s.ints w.1 vs r

/-- The state mentions only its own variables. -/
def State.within (s : State) : Bool :=
  (s.facts.all fun f => f.term.below s.ints) &&
  (s.heap.all fun h => h.start.below s.ints && h.cells.all (Term.below s.ints)) &&
  (s.store.all fun x => x.2.all (Term.below s.ints)) && s.src.within s.ints

/-! ## The table -/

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
  /-- The source function and its frame. A Sierra helper that the source does not have gets none. -/
  fn : Option (Nat × List SV)
  /-- All endings. -/
  alts : List Alt

/-- The source configuration at the start. A helper runs next to a source that does nothing. -/
def startCfg : Option (Nat × List SV) → SCfg
  | some (f, env) => ⟨.enter f, [], env⟩
  | none => ⟨.give (.val .unit), [], []⟩

/-- The state at the start. -/
def Point.start (c : Point) : State :=
  { ints := c.ints, facts := c.facts, pc := c.pc, store := Refine.Env.ofList c.names c.params,
    src := startCfg c.fn }

/-- The claim of a cut point. -/
noncomputable def Point.goal (P : Cairo.Program) (full : Prop) (H : RunContext) (c : Point) :
    Goal :=
  c.start.goal P full H c.alts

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

/-- What an exploration works on. -/
structure Context where
  /-- The Sierra program. -/
  p : V1.Sierra
  /-- Gas amounts. -/
  md : Meta
  /-- The source program. -/
  P : Cairo.Program
  /-- Source functions with the entry of their Sierra counterpart. Untrusted. -/
  links : List (Nat × Nat)

/-- Why an exploration stopped. -/
inductive Stop where
  /-- The table has no cut point for this call. The point has no endings yet. -/
  | need (c : Point)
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

/-- The state after one exit of a library function. -/
def State.after (s : State) (targets : List (Nat × List Nat)) (args : List Nat) (e : Exit) :
    Option State :=
  (targets[e.branch]?).map fun t =>
    let facts := novel s.facts e.facts ++ s.facts
    let more := uniteDivisions facts e.hints s.hints ++ sharpened (novel s.facts e.facts) s.facts
    { ints := s.ints + e.fresh, facts := novel facts more ++ facts,
      heap := e.stored ++ s.heap,
      hints := e.hints ++ s.hints, pc := t.1, store := (s.store.drop args).setAll t.2 e.outs,
      src := s.src }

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
  else if op = .mulWitness then productRule s.hints s.facts s.ints args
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
def sameSource (fs : List Fact) (g : Nat → Term) (src : SCfg) : Option (Nat × List SV) → Bool
  | none => true
  | some (f, env) => match src.focus with
    | .enter h => h == f && SV.agrees fs src.env (SV.substs g env)
    | _ => false

/-- The cut point applies to these arguments, with these values of its variables. -/
def Point.applies (c : Point) (s : State) (pc : Nat) (names : List Nat) (args : List Cells)
    (vals : List Term) : Bool :=
  let g := fun i => vals.getD i (.num 0)
  c.pc == pc && c.names == names && vals.all (Term.below s.ints) &&
    sameValues s.facts args (c.params.map fun x => x.map (Term.subst g)) &&
    (c.facts.all fun f => shows s.facts (f.subst g)) && sameSource s.facts g s.src c.fn

/-- The variables of an ending, seen from the caller. -/
def Point.names' (c : Point) (s : State) (vals : List Term) : Nat → Term :=
  fun i => if i < c.ints then vals.getD i (.num 0) else .var (s.ints + (i - c.ints))

/-- The source after the call. -/
def resumeAt (src : SCfg) (e : SEnd) : Option (Nat × List SV) → SCfg
  | none => src
  | some _ => match e.focus with
    | .stop d => ⟨.stop d, [], []⟩
    | f => ⟨f, src.stack, e.env⟩

/-- The state after a call that ended like this. -/
def State.back (s : State) (c : Point) (vals : List Term) (args xs : List Nat) (a : Alt) : State :=
  let g := c.names' s vals
  { s with
    ints := s.ints + (a.ints - c.ints)
    facts := novel s.facts (a.facts.map (Fact.subst g)) ++ s.facts
    heap := (a.heap.map fun h => ⟨h.start.subst g, h.cells.map (Term.subst g)⟩) ++ s.heap
    hints := (a.hints.map fun d =>
      ⟨d.by_.subst g, d.quot.subst g, d.rem.subst g, d.whole.subst g⟩) ++ s.hints
    pc := s.pc + 1
    store := (s.store.drop args).setAll xs (a.outs.map fun x => x.map (Term.subst g))
    src := resumeAt s.src (a.ending.subst g) c.fn }

/-- Untrusted choices: the values of the variables of a cut point, and a new cut point. -/
structure Guess where
  /-- Values for the variables. -/
  instantiate : Point → State → List Cells → List Term
  /-- A cut point for a call that the table does not cover. -/
  propose : Context → State → SFunc → Option Nat → List Cells → Point

/-- A step of the source, with the states after it. -/
def State.source (cx : Context) (s : State) : Except Stop (List State) :=
  match s.src.step cx.P s.facts s.hints with
  | .go c => .ok [{ s with src := c }]
  | .ask f => .ok [{ s with facts := novel s.facts (f.learn s.facts) ++ s.facts },
      { s with facts := novel s.facts (f.neg.learn s.facts) ++ s.facts }]
  | .refuse why => .error (.refuse s.pc why)

/-- The states after a call through the table. -/
def State.call (gs : Guess) (cx : Context) (T : List Point) (s : State) (f : SFunc)
    (args xs : List Nat) (g : Option Nat) : Except Stop (List State) :=
  match s.store.get args with
  | none => .error (.refuse s.pc "a missing variable")
  | some cells =>
    let names := f.params.map (·.1)
    if s.within then
      match T.find? fun c => (c.fn.map (·.1) == g) &&
          c.applies s f.entry names cells (gs.instantiate c s cells) with
      | some c => .ok (c.alts.map (s.back c (gs.instantiate c s cells) args xs))
      | none => .error (.need (gs.propose cx s f g cells))
    else .error (.refuse s.pc "a variable out of scope")

/-- The states after a library function. A product counts only if its token is verified in the same
function. The other deferred relations are refused. -/
def State.invoke (cx : Context) (s : State) (op : Impl) (args : List Nat) (brs : List SBranch) :
    Except Stop (List State) :=
  match s.store.get args with
  | none => .error (.refuse s.pc "a missing variable")
  | some cells =>
    if s.within && cells.all (fun c => c.all (Term.below s.ints)) then
      if op = .inverse || ((deferredAt cx.p cx.md s.pc).isSome &&
          !(op = .mulWitness && pairedAt cx.p cx.md s.pc)) then
        .error (.refuse s.pc s!"library function {repr op}")
      else match exits s op cells with
        | some es => .ok (es.filterMap (s.after (branchTargets s.pc brs) args))
        | none => .error (.refuse s.pc s!"library function {repr op} on these arguments")
    else .error (.refuse s.pc "a variable out of scope")

/-- Results that are the lower limb of a product without an upper limb are written as the product.
The caller then sees them in terms of its arguments. -/
def State.results (s : State) (outs : List Cells) : List Cells :=
  let known := remainders s.facts s.hints
  outs.map fun x => x.map (expand known)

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
        | some outs => .ok [⟨s.ints, s.facts, s.heap, s.results outs, e, s.hints⟩]
        | none => .error (.refuse s.pc "a missing variable")
    | some (.invoke ..) => match sourceAt cx.p cx.md s.pc with
      | some (op, args, brs) => go (s.invoke cx op args brs)
      | none => match directCallAt cx.p cx.md s.pc with
        | none => .error (.refuse s.pc "a library function without a meaning")
        | some (f, args, xs) => match cx.links.find? (·.2 == f.entry) with
          | none => go (s.call gs cx T f args xs none)
          | some (g, _) => match s.src.focus with
            | .enter h => if h = g then go (s.call gs cx T f args xs (some g)) else go (s.source cx)
            | _ => match s.src.ending? with
              | none => go (s.source cx)
              | some _ => .error (.refuse s.pc "a call that the source does not make")

end HairyCairoChecker.V1.SourceSierra
