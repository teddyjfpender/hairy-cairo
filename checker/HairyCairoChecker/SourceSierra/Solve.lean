import HairyCairoChecker.SourceSierra.Complete
import HairyCairoChecker.Target.Artifact
import HairyCairoSpec.SourceSierra.Shape

/-!
# Building the table of cut points

`solve` explores a cut point and first solves every callee that the exploration asks for. A proved
table holds only cut points whose list of endings is complete, so each new one is right as soon as
its exploration succeeds. The guesses in this file choose cut points and the values of their
variables. They are untrusted: `Point.applies` checks each one.

A recursive call would need its own cut point and is refused.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra
open HairyCairoSpec.Sierra (RunContext)

/-! ## Proved tables -/

variable {cx : Context}

/-- The endings of the cut point are complete, for all runs in all contexts. -/
def Point.Right (cx : Context) (c : Point) : Prop :=
  ∀ (full : Prop) (H : RunContext) (n : Nat),
    (c.goal cx.P full H).Upto (recorded full cx.p cx.md) H n

/-- A table of cut points that are right. -/
abbrev Table (cx : Context) := { T : List Point // ∀ c ∈ T, c.Right cx }

/-- What `solve` returns: a table, and the endings of the cut point. -/
structure Solved (cx : Context) (c : Point) where
  /-- The table with everything that was solved. -/
  table : Table cx
  /-- The endings. -/
  alts : List Alt
  /-- They are complete. -/
  right : Point.Right cx { c with alts }

/-- Adds a cut point. -/
def Table.add (T : Table cx) (c : Point) (h : c.Right cx) : Table cx :=
  ⟨c :: T.1, fun d m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (T.2 d)⟩

/-- **A successful exploration completes the cut point.** -/
theorem explored {gs : Guess} {T : Table cx} {c : Point} {n : Nat} {as : List Alt}
    (e : explore gs cx T.1 n c.start = .ok as) : Point.Right cx { c with alts := as } :=
  fun full H _ => explore_sound (fun d m k _ => T.2 d m full H k) e

/-- Explores a cut point and everything that it calls. `open_` lists the entries that wait. -/
def solve (gs : Guess) (cx : Context) (steps : Nat) : Nat → List Nat → Table cx → (c : Point) →
    Except String (Solved cx c)
  | 0, _, _, _ => .error "too many cut points"
  | n + 1, open_, T, c => match e : explore gs cx T.1 steps c.start with
    | .ok as => .ok ⟨T.add _ (explored e), as, explored e⟩
    | .error (.refuse pc why) => .error s!"at Sierra statement {pc}: {why}"
    | .error (.need d) =>
      if d.pc = c.pc || open_.contains d.pc then
        .error s!"at Sierra entry {d.pc}: a recursive call"
      else match solve gs cx steps n (c.pc :: open_) T d with
        | .error e => .error e
        | .ok s => solve gs cx steps n open_ s.table c

/-! ## Untrusted guesses -/

mutual
/-- What the variables of a value stand for in another value. -/
def bindValue : SV → SV → List (Nat × Term)
  | .felt (.var i), .felt t | .int _ (.var i), .int _ t => [(i, t)]
  | .tup vs, .tup ws | .arr vs, .arr ws => bindValues vs ws
  | .enm _ v, .enm _ w => bindValue v w
  | _, _ => []
/-- `bindValue` for each value. -/
def bindValues : List SV → List SV → List (Nat × Term)
  | v :: vs, w :: ws => bindValue v w ++ bindValues vs ws
  | _, _ => []
end

/-- The same for cells. -/
def bindCells (c d : Cells) : List (Nat × Term) :=
  (c.zip d).filterMap fun | (.var i, t) => some (i, t) | _ => none

/-- The values of the variables of a cut point: first from the source, then from the cells. -/
def matchPoint (c : Point) (s : State) (cells : List Cells) : List Term :=
  let source := match c.fn with | some (_, env) => bindValues env s.src.env | none => []
  let all := source ++ (c.params.zip cells).flatMap fun x => bindCells x.1 x.2
  (List.range c.ints).map fun i => (all.lookup i).getD (.num 0)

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

/-- The range of a Sierra integer type, also under `NonZero`. -/
def typeFacts (p : V1.Sierra) (t : Nat) (c : Term) : Option (List Fact) :=
  let range := fun t => (p.rangeOf t).map fun (lo, hi) =>
    [Fact.nonneg (.sub c (.num lo)), .nonneg (.sub (.num (hi - 1)) c)]
  match p.types.lookup t with
  | some ⟨"NonZero", [a]⟩ => (typeArg a).bind fun t => (range t).map (.differ c :: ·)
  | _ => range t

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
      (r.1 :: q.1, q.2.1, r.2.2 ++ q.2.2)
    if Target.isRc p t then fresh known
    else match known with
      | (actual, pattern) :: known =>
        if sameCells fs c actual then
          let q := proposeCells p fs ts cs known n
          (pattern :: q.1, q.2)
        else fresh known
      | [] => fresh []
  | _, _, _, n => ([], n, [])

/-- A cut point for a call. -/
def proposePoint (cx : Context) (s : State) (f : SFunc) (g : Option Nat) (cells : List Cells) :
    Point :=
  let types := f.params.map (·.2)
  let names := f.params.map (·.1)
  match g with
  | none =>
    let r := proposeCells cx.p s.facts types cells [] 0
    { ints := r.2.1, facts := r.2.2, pc := f.entry, names, params := r.1, fn := none, alts := [] }
  | some g =>
    let env := generaliseAll s.src.env 0
    let of := fun (vs : List SV) => (match cx.P[g]? with
      | some d => ((d.args ++ d.refs).zip vs).map fun (t, v) => SV.cells t v
      | none => [] : List Cells)
    let r := proposeCells cx.p s.facts types cells ((of s.src.env).zip (of env.1)) env.2.1
    { ints := r.2.1, facts := env.2.2 ++ r.2.2, pc := f.entry, names, params := r.1,
      fn := some (g, env.1), alts := [] }

/-- The guesses that the checker uses. -/
def guess : Guess := ⟨matchPoint, proposePoint⟩

end HairyCairoChecker.V1.SourceSierra
