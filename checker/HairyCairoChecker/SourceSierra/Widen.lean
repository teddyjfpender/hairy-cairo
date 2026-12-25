import HairyCairoChecker.SourceSierra.Fit
import HairyCairoChecker.Target.Artifact
import HairyCairoSpec.SourceSierra.Shape

/-!
# Finding invariants

The guesses that `solve` uses: cut points for calls, the values of their variables, and the
invariants of loops. Everything here is untrusted.

An invariant is found from two instances. `Merge.term` keeps what is equal in both. Different terms
get a variable, and the same pair of terms always gets the same one. So `i` and `sum` keep the
relations that hold in both rounds between the source frame and the Sierra arguments, up to a
constant. A fact is kept when both instances show it. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra

/-! ## Matching -/

/-- What the variable of a pattern stands for. -/
def bindTerm : Term → Term → List (Nat × Term)
  | .var i, t => [(i, t)]
  | .add (.var i) (.num k), t => [(i, .sub t (.num k))]
  | _, _ => []

/-- The same for cells. -/
def bindCells (c d : Cells) : List (Nat × Term) := (c.zip d).flatMap fun x => bindTerm x.1 x.2

mutual
/-- The same for a value. -/
def bindValue : SV → SV → List (Nat × Term)
  | .felt a, .felt b | .int _ a, .int _ b => bindTerm a b
  | .tup vs, .tup ws | .arr vs, .arr ws => bindValues vs ws
  | .enm _ v, .enm _ w => bindValue v w
  | _, _ => []
/-- `bindValue` for each value. -/
def bindValues : List SV → List SV → List (Nat × Term)
  | v :: vs, w :: ws => bindValue v w ++ bindValues vs ws
  | _, _ => []
end

mutual
/-- The same for an operand. -/
def bindOpd : SOpd → SOpd → List (Nat × Term)
  | .val a, .val b => bindValue a b
  | .tup as, .tup bs => bindOpds as bs
  | _, _ => []
/-- `bindOpd` for each operand. -/
def bindOpds : List SOpd → List SOpd → List (Nat × Term)
  | a :: as, b :: bs => bindOpd a b ++ bindOpds as bs
  | _, _ => []
end

/-- The values of the variables of a cut point: first from the source, then from the cells. -/
def matchPoint (c : Point) (s : State) (cells : List Cells) : List Term :=
  let source := match c.fn with | some (_, env) => bindValues env s.src.env | none => []
  let all := source ++ (c.params.zip cells).flatMap fun x => bindCells x.1 x.2
  (List.range c.ints).map fun i => (all.lookup i).getD (.num 0)

/-- The chunk of the heap that starts at this address. -/
def chunkAt (heap : List Stored) (t : Term) : Option Stored := heap.find? (·.start.same t)

/-- The values of the new variables of an assumed ending. -/
def matchAlt (n : Nat) (a c : Alt) : List Term :=
  let focus := match c.ending.focus, a.ending.focus with
    | .give x, .give y => bindOpd x y
    | .brk x, .brk y | .ret x, .ret y => bindValue x y
    | .stop x, .stop y => bindCells x y
    | _, _ => []
  let heap := (c.outs.flatten.zip a.outs.flatten).flatMap fun x =>
    match chunkAt c.heap x.1, chunkAt a.heap x.2 with
    | some h, some k => bindCells h.cells k.cells
    | _, _ => []
  let all := focus ++ bindValues c.ending.env a.ending.env ++
    ((c.outs.zip a.outs).flatMap fun x => bindCells x.1 x.2) ++ heap
  (List.range (c.ints - n)).map fun i => (all.lookup (n + i)).getD (.num 0)

/-! ## Merging two instances -/

/-- The pairs of terms that were met, each with its variable. -/
structure Merge where
  /-- Variables below this one mean the same in both instances. -/
  inputs : Nat
  /-- The next variable. -/
  next : Nat := inputs
  /-- The pairs. -/
  pairs : List (Term × Term × Nat) := []
  /-- Facts that may hold in both. -/
  facts : List Fact := []

/-- One term for both. A constant difference to an earlier pair is kept. -/
def Merge.term (m : Merge) (a b : Term) (range : Term → List Fact := fun _ => []) : Term × Merge :=
  if a.below m.inputs && a.same b then (a, m)
  else
    let found := m.pairs.findSome? fun (x, y, i) =>
      match constant? (.sub a x), constant? (.sub b y) with
      | some k, some l => if k = l then some (i, k) else none
      | _, _ => none
    match found with
    | some (i, k) =>
      let t : Term := if k = 0 then .var i else .add (.var i) (.num k)
      (t, { m with facts := range t ++ m.facts })
    | none =>
      let pairs := (a, b, m.next) :: m.pairs
      (.var m.next, { m with next := m.next + 1, pairs, facts := range (.var m.next) ++ m.facts })

/-- `Merge.term` for each cell. -/
def Merge.cells (m : Merge) (range : Term → List Fact := fun _ => []) : Cells → Cells →
    Option (Cells × Merge)
  | [], [] => some ([], m)
  | a :: as, b :: bs =>
    let r := m.term a b range
    (r.2.cells range as bs).map fun q => (r.1 :: q.1, q.2)
  | _, _ => none

mutual
/-- One value for both, if they have the same form. -/
def Merge.value (m : Merge) : SV → SV → Option (SV × Merge)
  | .felt a, .felt b => let r := m.term a b; some (.felt r.1, r.2)
  | .int s a, .int t b =>
    if s = t then let r := m.term a b (rangeOf t); some (.int t r.1, r.2) else none
  | .tup as, .tup bs => (m.values as bs).map fun r => (.tup r.1, r.2)
  | .arr as, .arr bs => (m.values as bs).map fun r => (.arr r.1, r.2)
  | .enm k a, .enm l b => if k = l then (m.value a b).map fun r => (.enm k r.1, r.2) else none
  | _, _ => none
/-- `Merge.value` for each value. -/
def Merge.values (m : Merge) : List SV → List SV → Option (List SV × Merge)
  | [], [] => some ([], m)
  | a :: as, b :: bs => match m.value a b with
    | none => none
    | some r => (r.2.values as bs).map fun q => (r.1 :: q.1, q.2)
  | _, _ => none
end

mutual
/-- One operand for both. -/
def Merge.opd (m : Merge) : SOpd → SOpd → Option (SOpd × Merge)
  | .val a, .val b => (m.value a b).map fun r => (.val r.1, r.2)
  | .place p, .place q => if p = q then some (.place p, m) else none
  | .tup as, .tup bs => (m.opds as bs).map fun r => (.tup r.1, r.2)
  | _, _ => none
/-- `Merge.opd` for each operand. -/
def Merge.opds (m : Merge) : List SOpd → List SOpd → Option (List SOpd × Merge)
  | [], [] => some ([], m)
  | a :: as, b :: bs => match m.opd a b with
    | none => none
    | some r => (r.2.opds as bs).map fun q => (r.1 :: q.1, q.2)
  | _, _ => none
end

/-- One ending for both. Panics with different words stay apart. -/
def Merge.ending (m : Merge) (a b : SEnd) : Option (SEnd × Merge) :=
  let env := fun (f : SFocus) (m : Merge) => (m.values a.env b.env).map fun r =>
    ((⟨f, r.1⟩ : SEnd), r.2)
  match a.focus, b.focus with
  | .give x, .give y => (m.opd x y).bind fun r => env (.give r.1) r.2
  | .brk x, .brk y => (m.value x y).bind fun r => env (.brk r.1) r.2
  | .ret x, .ret y => (m.value x y).bind fun r => env (.ret r.1) r.2
  | .cont, .cont => env .cont m
  | .stop c, .stop d =>
    if (c.zip d).any fun x => (constant? x.1).isSome && !x.1.same x.2 then none
    else (m.cells (fun _ => []) c d).map fun r => (⟨.stop r.1, []⟩, r.2)
  | .out, .out => some (⟨.out, []⟩, m)
  | _, _ => none

/-- The first or the second term of each pair. -/
def Merge.side (m : Merge) (second : Bool) : Nat → Term := fun i =>
  match m.pairs.find? (·.2.2 == i) with
  | some (a, b, _) => if second then b else a
  | none => .var i

/-- The facts that both instances show. -/
def Merge.shown (m : Merge) (old new : List Fact) : List Fact :=
  m.facts.eraseDups.filter fun f => !idle f &&
    shows old (f.subst (m.side false)) && shows new (f.subst (m.side true))

/-! ## Cut points for calls -/

/-- The range of a Sierra integer type, also under `NonZero`. -/
def typeFacts (p : V1.Sierra) (t : Nat) (c : Term) : Option (List Fact) :=
  let range := fun t => (p.rangeOf t).map fun (lo, hi) =>
    [Fact.nonneg (.sub c (.num lo)), .nonneg (.sub (.num (hi - 1)) c)]
  match p.types.lookup t with
  | some ⟨"NonZero", [a]⟩ => (typeArg a).bind fun t => (range t).map (.differ c :: ·)
  | _ => range t

/-- What `NonZero` says of a number with two limbs. -/
def pairFacts (p : V1.Sierra) (t : Nat) : Cells → List Fact
  | [x, y] => match p.types.lookup t with
    | some ⟨"NonZero", _⟩ => [.nonneg (.sub (.add x y) (.num 1))]
    | _ => []
  | _ => []

/-- `Merge.cells` for each parameter or result, with the ranges of the types. -/
def Merge.groups (m : Merge) (p : V1.Sierra) : List Nat → List Cells → List Cells →
    Option (List Cells × Merge)
  | t :: ts, a :: as, b :: bs =>
    let range := fun x : Term => if Target.isRc p t || a.length != 1 then [] else
      (typeFacts p t x).getD []
    match m.cells range a b with
    | none => none
    | some r =>
      let next : Merge := { r.2 with facts := pairFacts p t r.1 ++ r.2.facts }
      (next.groups p ts as bs).map fun q => (r.1 :: q.1, q.2)
  | _, [], [] => some ([], m)
  | _, _, _ => none

/-- A cut point for the earlier arguments and those of this call. -/
def widen (p : V1.Sierra) (types : List Nat) (c : Point) (s : State) (cells : List Cells) :
    Option Point :=
  let empty : Merge := { inputs := 0 }
  let source : Option (Option (Start × List SV) × Merge) := match c.fn with
    | none => some (none, empty)
    | some (b, env) => (empty.values env s.src.env).map fun r => (some (b, r.1), r.2)
  source.bind fun (fn, m) => (m.groups p types c.params cells).map fun (params, m) =>
    { c with ints := m.next, facts := m.shown c.facts s.facts, params, fn, alts := [] }

/-- One assumed ending for an earlier one and one that was found. `base` holds at the start. -/
def growAlt (p : V1.Sierra) (types : List Nat) (base : List Fact) (n : Nat) (c a : Alt) :
    Option Alt :=
  (({ inputs := n } : Merge).ending c.ending a.ending).bind fun (ending, m) =>
  (m.groups p types c.outs a.outs).map fun (outs, m) =>
    let r := (c.outs.flatten.zip a.outs.flatten).foldl (init := (([] : List Stored), m)) fun r x =>
      match chunkAt c.heap x.1, chunkAt a.heap x.2 with
      | some h, some k =>
        let start := r.2.term x.1 x.2
        match start.2.cells (fun _ => []) h.cells k.cells with
        | some q => (⟨start.1, q.1⟩ :: r.1, q.2)
        | none => r
      | _, _ => r
    { ints := r.2.next, facts := r.2.shown (c.facts ++ base) a.facts, heap := r.1, outs, ending,
      purse := match c.purse, a.purse with
        | some (i, x), some (j, y) => if i = j then some (i, max x y) else none
        | _, _ => none }

/-- The assumed endings with one more ending that was found. -/
def growOne (p : V1.Sierra) (types : List Nat) (base : List Fact) (n : Nat) (a : Alt) :
    List Alt → Option (List Alt)
  | [] => (growAlt p types base n a a).map ([·])
  | c :: cs => match growAlt p types base n c a with
    | some d => some (d :: cs)
    | none => (growOne p types base n a cs).map (c :: ·)

/-- An assumed ending that this one is an instance of. -/
def fitsOne (n : Nat) (cs : List Alt) (a : Alt) : Bool :=
  cs.any fun c => a.fits n c (matchAlt n a c)

/-- The assumed endings with everything that was found. The flag says whether they changed. -/
def grow (p : V1.Sierra) (types : List Nat) (base : List Fact) (n : Nat) :
    List Alt → List Alt → Bool → Option (List Alt × Bool)
  | cs, [], changed => some (cs, changed)
  | cs, a :: as, changed =>
    if fitsOne n cs a then grow p types base n cs as changed
    else match growOne p types base n a cs with
      | none => none
      | some ds => if fitsOne n ds a then grow p types base n ds as true else none

mutual
/-- The value with a new variable for each number. -/
def generalise : SV → Nat → SV × Nat × List Fact
  | .felt _, n => (.felt (.var n), n + 1, [])
  | .int t _, n => (.int t (.var n), n + 1, rangeOf t (.var n))
  | .tup vs, n => let r := generaliseAll vs n; (.tup r.1, r.2)
  | .arr vs, n => let r := generaliseAll vs n; (.arr r.1, r.2)
  | .enm k v, n => let r := generalise v n; (.enm k r.1, r.2)
/-- `generalise` for each value. -/
def generaliseAll : List SV → Nat → List SV × Nat × List Fact
  | [], n => ([], n, [])
  | v :: vs, n =>
    let r := generalise v n
    let q := generaliseAll vs r.2.1
    (r.1 :: q.1, q.2.1, r.2.2 ++ q.2.2)
end

mutual
/-- What `NonZero` in the type of a source value says. -/
def declared : Cairo.Ty → SV → List Fact
  | .nonzero _, v => notZeroFacts [v]
  | .tup ts, .tup vs => declaredAll ts vs
  | .enm ts, .enm k v => declaredAt ts k v
  | _, _ => []
/-- `declared` for each value. -/
def declaredAll : List Cairo.Ty → List SV → List Fact
  | t :: ts, v :: vs => declared t v ++ declaredAll ts vs
  | _, _ => []
/-- `declared` for a variant. -/
def declaredAt : List Cairo.Ty → Nat → SV → List Fact
  | t :: _, 0, v => declared t v
  | _ :: ts, k + 1, v => declaredAt ts k v
  | [], _, _ => []
end

/-- A new variable for a cell, with the range of its type or else the least range that the caller
can show. A constant tag of a larger value stays. -/
def generaliseCell (p : V1.Sierra) (fs : List Fact) (type : Nat) (single : Bool) (c : Term)
    (n : Nat) : Term × Nat × List Fact :=
  match (if single then (typeFacts p type c).filter fun r => r.all (shows fs) else none) with
  | some _ => (.var n, n + 1, (typeFacts p type (.var n)).getD [])
  | none => match c, single with
    | .num k, false => (.num k, n, [])
    | c, _ =>
      let bound := if atLeast fs c then
          [2, 2 ^ 8, 2 ^ 16, 2 ^ 32, 2 ^ 64, 2 ^ 128].find? fun b =>
            atLeast fs (.sub (.num (b - 1)) c)
        else none
      (.var n, n + 1, match bound with
        | some b => [.nonneg (.var n), .nonneg (.sub (.num (b - 1)) (.var n))]
        | none => [])

/-- `generaliseCell` for each cell. -/
def generaliseCells (p : V1.Sierra) (fs : List Fact) (type : Nat) (single : Bool) :
    Cells → Nat → Cells × Nat × List Fact
  | [], n => ([], n, [])
  | c :: cs, n =>
    let r := generaliseCell p fs type single c n
    let q := generaliseCells p fs type single cs r.2.1
    (r.1 :: q.1, q.2.1, r.2.2 ++ q.2.2)

/-- Cells of the Sierra parameters. A parameter that holds the next source argument gets its cells.
Every other one gets new variables. -/
def proposeCells (p : V1.Sierra) (fs : List Fact) : List Nat → List Cells →
    List (Cells × Cells) → Nat → List Cells × Nat × List Fact
  | t :: ts, c :: cs, known, n =>
    let fresh := fun (known : List (Cells × Cells)) =>
      let r := generaliseCells p fs t (c.length == 1) c n
      let q := proposeCells p fs ts cs known r.2.1
      let pair := if (pairFacts p t c).all (shows fs) then pairFacts p t r.1 else []
      (r.1 :: q.1, q.2.1, pair ++ r.2.2 ++ q.2.2)
    if Target.isRc p t then fresh known
    else match known with
      | (actual, pattern) :: known =>
        if sameCells fs c actual then
          let q := proposeCells p fs ts cs known n
          (pattern :: q.1, q.2)
        else fresh known
      | [] => fresh []
  | _, _, _, n => ([], n, [])

/-- Where the source of a call starts. -/
def startOf (s : State) : Option Role → Option Start
  | none => none
  | some _ => match s.src.focus with
    | .enter f => some (.fn f)
    | .eval e => some (.loop e)
    | _ => none

/-- A cut point for a call. A function on a cycle, a special copy and a loop keep the constants of
the call, because the Sierra program may have them built in. A loop then forgets those that change.
Every other function gets a cut point for all arguments. -/
def proposePoint (cx : Context) (s : State) (f : SFunc) (g : Option Role) (cells : List Cells) :
    Point :=
  let types := f.params.map (·.2)
  let names := f.params.map (·.1)
  let fn := (startOf s g).map fun b => (b, s.src.env)
  let own : Point :=
    { ints := s.ints, facts := s.facts, pc := f.entry, names, params := cells, fn, alts := [],
      purse := if fn.isSome then s.purse.bind (·.find cells) else none }
  let exact := (widen cx.p types own s cells).getD { own with facts := [], params := [] }
  if (cx.cycles.lookup f.entry).isSome then exact else match g with
  | some .loop | some (.fn _ true) => exact
  | none =>
    let r := proposeCells cx.p s.facts types cells [] 0
    { own with ints := r.2.1, facts := r.2.2, params := r.1 }
  | some (.fn g false) =>
    let env := generaliseAll s.src.env 0
    let types' := (cx.P[g]?.map fun d => d.args ++ d.refs).getD []
    let of := fun (vs : List SV) => (types'.zip vs).map fun (t, v) => SV.cells t v
    let r := proposeCells cx.p s.facts types cells ((of s.src.env).zip (of env.1)) env.2.1
    { own with
      ints := r.2.1, facts := declaredAll types' env.1 ++ env.2.2 ++ r.2.2, params := r.1
      fn := some (.fn g, env.1) }

/-- The guesses that the checker uses. -/
def guess : Guess := ⟨matchPoint, proposePoint⟩

/-! ## Call cycles -/

/-- The entries that a function calls. A function ends where the next one starts. -/
def calledFrom (p : V1.Sierra) (md : Meta) (entry : Nat) : List Nat :=
  let stop := p.funcs.foldl (init := p.stmts.size) fun e f =>
    if entry < f.entry then min e f.entry else e
  ((List.range (stop - entry)).filterMap fun i =>
    (directCallAt p md (entry + i)).map (·.1.entry)).eraseDups

/-- Everything reachable from the first list. -/
def reachable (edges : List (Nat × List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen | _, [], seen => seen
  | n + 1, e :: es, seen =>
    let new := ((edges.lookup e).getD []).filter fun x => !seen.contains x
    reachable edges n (new ++ es) (new ++ seen)

/-- The functions on a call cycle, each with the least entry of its cycle. -/
def cyclesOf (p : V1.Sierra) (md : Meta) : List (Nat × Nat) :=
  let edges := p.funcs.map fun f => (f.entry, calledFrom p md f.entry)
  let reach := edges.map fun (e, _) => (e, reachable edges (p.funcs.length + 1) [e] [])
  let sees := fun a b => ((reach.lookup a).getD []).contains b
  edges.filterMap fun (e, _) =>
    ((edges.map (·.1)).filter fun x => sees e x && sees x e).min?.map (e, ·)

end HairyCairoChecker.V1.SourceSierra
