import HairyCairoChecker.SierraCasm.Closed
import HairyCairoChecker.SierraCasm.DictionaryRun
import HairyCairoChecker.SierraCasm.VmRecording

/-! Apply the dictionary theorem to recorded runs of the Cairo VM.

`hc-oracle vm-run --executable` records a run of a compiled program behind
upstream's executable wrapper, which checks the segment arena after the program
returned. This program relocates the run as the VM does and applies
`Dictionaries.Recorded.clauses`. If every clause holds, `Dictionaries.enforced`
gives for that run `Automatic.Run`, `ArenaCondition` and `Consistent` together.

The wrapper is not part of the certified artifact. Its words are compared here:
the header must contain `arenaCheck k` once, and the recorded run must enter it
at its first word.

Then it forges, and every forgery must be refused:

* *executions*: `dictionaries apart` gives every dictionary after the first a
  segment of its own, as a run without the wrapper's check has it. Every step up
  to the return of the program still holds, which is tested, so the program
  alone accepts this run. Only the wrapper's check refuses it.
* *memory*: one changed cell, in the last arena record, in the arena table, in
  the first dictionary record, and in the first arena record.
* *states and positions*: a changed register, a check that is said to start one
  step late or to end one step early, a check left out, the arena pointer read
  from the next cell, a changed argument, a function that returns one step early
  or one step late, another load address, and a frame above `2 ^ 64`.
* *tables*: an empty table of statements.

The `#guard` lines test single conditions that no run of the corpus breaks.

It reads a manifest, `[[name, run, sierra, casm, certificate, gas metadata],
...]`, and prints one JSON object for each entry. `check_dictionary_runs.py`
decides what an outcome means. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.DictFlow
open HairyCairoSpec.Refine.WriteOnce (arenaCheck)
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Dictionaries HairyCairoChecker.V1.VmRecording

/-! ## Single conditions -/

private def big : Felt := Felt.ofNat' (2 ^ 128)
private def far : Felt := Felt.ofNat' (2 ^ 64)
private def cells (x : Felt) : Memory := fun _ => some x
private def squashed (gas out : Felt) (H : Memory) : Bool :=
  realB H .squash [[10], [gas], [20], [30]] [[12], [0], [0], [out, 40]]

#guard squashed 5 40 (cells 7)
#guard !squashed big 40 (cells 7)
#guard !squashed 5 far (cells 7)
#guard !squashed 5 40 (cells big)
#guard realB (cells 0) .get [[5], [1]] []
#guard !realB (cells 0) .get [[far], [1]] []
#guard realB (cells 0) .new [[5]] [[8], [9]]
#guard !realB (cells 0) .new [[5]] [[8], [far]]
#guard openedB (fun a => some (if a = 7 then 3 else 0)) 10
#guard !openedB (fun a => some (if a = 7 then far else 0)) 10
#guard !openedB (cells 1) 10
#guard typedB (.sub (2 ^ 128)) ⟨cells 0, 0⟩ [[0], [1], [2]]
#guard !typedB (.sub (2 ^ 128)) ⟨cells 0, 0⟩ [[0], [big], [2]]
#guard !typedB (.enumMatch 1 1 1) ⟨cells 0, 0⟩ [[2, 0]]

private def load (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

private def gas (j : Lean.Json) : Except String Meta := do
  let rows ← j.getObjValAs? (Array Lean.Json) "gas"
  let gas ← rows.toList.mapM fun r => return (← r.getObjValAs? Nat "statement", ← r.getObjValAs? Nat "amount")
  let usages ← match j.getObjVal? "token_usages" with
    | .error _ => pure []
    | .ok rows => (← rows.getArr?).toList.mapM fun r =>
      return (← r.getObjValAs? Nat "statement", (← r.getObjValAs? (Array Nat) "usages").toList)
  return { gas, usages }

/-- The one position of `arenaCheck k` in the header, with its `k`. -/
private def checkIn (r : Raw) : Except String (Nat × Nat) := do
  let header := (r.segments[0]!.extract 0 r.header).toList.map (value #[])
  let found := (List.range 64).flatMap fun k : Nat =>
    let words := (wordsOf (arenaCheck k)).map fun w => some (Felt.ofInt w)
    ((List.range (header.length + 1 - words.length)).filter fun i => (header.drop i).take words.length == words).map
      fun i => (k, i)
  match found with
  | [x] => return x
  | _ => throw "the header has no single arena check"

/-- The recording behind a run. -/
private def record (r : Raw) (p : V1.Sierra) (cert : Cert) : Except String (SFunc × Nat × Recorded) := do
  let bases := vmBases r
  let some image := relocate r bases | throw "the VM's own relocation is inconsistent"
  let rows := r.trace.map fun s => (⟨bases[0]! + s.pc, bases[1]! + s.ap, bases[1]! + s.fp⟩ : Registers)
  let base := bases[0]! + r.header
  let some first := r.trace.findIdx? (·.pc ≥ r.header) | throw "the program never ran"
  let some inside := (r.trace.extract first r.trace.size).findIdx? (·.pc < r.header) | throw "the program never returned"
  if (r.trace.extract (first + inside) r.trace.size).any (·.pc ≥ r.header) then throw "the program ran twice"
  let (k, at') ← checkIn r
  let some checked := r.trace.findIdx? (·.pc == at') | throw "the run never reached the arena check"
  let some checkSteps := (r.trace.extract checked r.trace.size).findIdx? (fun s => s.pc < at' || at' + 24 ≤ s.pc)
    | throw "the run never left the arena check"
  let s := rows[first]!
  let some (f, some e) := (p.funcs.zip cert.entries).find? fun (f, e) =>
      (entries p).any (·.id == f.id) && e.any fun e => s.pc == base + e
    | throw "the run does not start at an entry of the dictionary theorem"
  let sizes ← (p.sizesOf (f.params.map (·.2))).mapError fun ty => s!"type {ty} has no size"
  let cells := (image.extract (s.fp - 2 - sizes.sum) (s.fp - 2)).toList
  return (f, e, ⟨image, rows, base, first, inside - 1, checked, checkSteps, k, group sizes cells⟩)

/-- The dictionary starts in the arena table of a run, with the segments of the table and the dictionaries. -/
private def table (r : Raw) (x : Recorded) : Except String (Nat × Nat × Array Nat) := do
  let ap := (r.trace[x.checked]!).ap
  let .pointer a o := r.segments[1]![ap - x.k]! | throw "no arena pointer"
  let .felt count := r.segments[a]![o - 2]! | throw "no arena counter"
  let .pointer infos 0 := r.segments[a]![o - 3]! | throw "no arena table"
  let mut starts := #[]
  let mut home := none
  for i in [0:count.val] do
    let .pointer d start := r.segments[infos]![3 * i]! | throw "no dictionary start"
    unless home.all (· == d) do throw "the dictionaries are not joined"
    home := some d
    starts := starts.push start
  let some d := home | throw "no dictionary"
  return (infos, d, starts)

/-- Give each dictionary after the first a segment of its own again. -/
private def apart (r : Raw) (d : Nat) (starts : Array Nat) : Raw :=
  let segments := r.segments
  let split : Cell → Cell
    | .pointer g o =>
      let i := (starts.filter (· ≤ o)).size - 1
      if g == d && 0 < i then .pointer (segments.size + i - 1) (o - starts[i]!) else .pointer g o
    | x => x
  let old := segments[d]!
  let own := (List.range (starts.size - 1)).toArray.map fun i =>
    (old.extract starts[i + 1]! ((starts[i + 2]?).getD (old.size + 1) - 1)).push .hole
  { r with segments := (segments.set! d (old.extract 0 (starts[1]! - 1)) ++ own).map (·.map split) }

private def bump (x : Recorded) (a : Nat) : Recorded := { x with image := x.image.set! a (x.image[a]! + 1) }

private def bools (xs : List (String × Bool)) : Lean.Json := .mkObj (xs.map fun (k, v) => (k, .bool v))

private def examine (r : Raw) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) : Except String Lean.Json := do
  let ⟨rep, accepted⟩ ← Automatic.attach (V1.check p c cert md)
  let (f, e, x) ← record r p cert
  let T := places (annot p c cert md rep.envs)
  let some ⟨f, inside⟩ := (entries p).attach.find? (·.val.id == f.id) | throw "not an entry"
  let some ⟨e', offset⟩ := Automatic.entryOf p cert f | throw "no entry offset"
  unless e' == e do throw "another entry offset"
  let F := propose p c cert md rep.envs
  let failing (y : Recorded) (T := T) : List String :=
    ((y.clauses p c cert md rep.envs f e' F T).filter (!·.2)).map (·.1)
  let sites := List.range p.stmts.size
  let count (o : Op) : Nat := (sites.filter fun i => ops p c cert md i == some o).foldl (init := 0) fun n i =>
    n + ((List.range (x.steps + 1)).filter fun j => (x.at j).pc == x.base + pcOfCert cert i).length
  let (infos, d, starts) ← table r x
  let shared := [("steps", Lean.toJson x.steps), ("check_steps", Lean.toJson x.checkSteps),
    ("rows", Lean.toJson starts.size), ("calls", .mkObj ([("new", Op.new), ("get", .get),
      ("finalize", .finalize), ("squash", .squash)].map fun (k, o) => (k, Lean.toJson (count o))))]
  if h : verify p c cert md rep.envs = true ∧
      x.passes p c cert md rep.envs f e' (propose p c cert md rep.envs) T = true then
    -- The theorem, instantiated for this run.
    have _ : Automatic.Run p c cert md rep f x.args x.memory x.base (x.at 0) (x.at x.steps) ∧
        ∃ vs es a q, Traced (program p c cert md rep.envs) ⟨x.memory, x.base + c.bytecode.toList.length⟩ f.entry
            (Refine.Env.ofList (f.params.map (·.1)) x.args) vs es ∧
          (stackRef vs.flatten.length).eval x.memory (x.at x.steps) = some vs.flatten ∧
          Trust.ArenaCondition (ops p c cert md) x.memory es a q ∧ Consistent (ops p c cert md) x.memory es a q :=
      enforced accepted h.1 inside offset h.2
    let bases := vmBases r
    let some q := CellRef.read x.memory (x.late 0) ⟨.ap, -(x.k : Int)⟩ | throw "no arena pointer"
    let some opened := arenaOf (slotsOf p (shapes p) (f.params.map (·.2))) x.args | throw "no arena argument"
    let half := x.first + x.steps / 2
    let mut forged := [
      ("changed final counter", failing (bump x (q.val - 1))),
      ("changed first counter", failing (bump x (opened.val - 1))),
      ("changed table end", failing (bump x (bases[infos]! + 1))),
      ("changed dictionary record", failing (bump x (bases[d]! + 2))),
      ("changed register", failing { x with rows := x.rows.modify half fun s => ⟨s.pc, s.ap + 1, s.fp⟩ }),
      ("check entered late", failing { x with checked := x.checked + 1, checkSteps := x.checkSteps - 1 }),
      ("check left early", failing { x with checkSteps := x.checkSteps - 1 }),
      ("no check", failing { x with checked := x.checked + x.checkSteps, checkSteps := 0 }),
      ("another arena cell", failing { x with k := x.k + 1 }),
      ("changed argument", failing { x with args := x.args.map (·.map (· + 1)) }),
      ("early return", failing { x with steps := x.steps - 1 }),
      ("late return", failing { x with steps := x.steps + 1 }),
      ("another load address", failing { x with base := x.base + 1 }),
      ("frame above 2^64", failing { x with rows := x.rows.modify half fun s => ⟨s.pc, s.ap + 2 ^ 64, s.fp⟩ }),
      ("no statements", failing x #[])]
    if 1 < starts.size then
      let split := apart r d starts
      let some image := relocate split (vmBases split) | throw "the split run is inconsistent"
      let y := { x with image }
      unless Traced.traceB y.memory (Traced.rowsAt y.rows) (y.first + y.steps) do
        throw "the program does not accept the split run"
      forged := forged ++ [("dictionaries apart", failing y)]
    return .mkObj (shared ++ [("holds", .bool true), ("forged", .mkObj (forged.map fun (k, v) => (k, Lean.toJson v)))])
  else
    return .mkObj (shared ++ [("holds", .bool false), ("failing", Lean.toJson (failing x))])

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected a manifest")
  let entries ← IO.ofExcept (Lean.fromJson? (α := Array (Array String)) (← load manifest))
  for entry in entries do
    let #[name, run, sierra, casm, cert, md] := entry | throw (IO.userError "invalid manifest")
    let (run, sierra, casm, cert, md) := (← load run, ← load sierra, ← load casm, ← load cert, ← load md)
    match (do examine (← readRaw run) (← V1.Sierra.parse sierra) (← V1.Casm.parse casm) (← Cert.parse cert) (← gas md)) with
    | .ok result => IO.println (Lean.Json.mkObj [("name", .str name), ("result", result)]).compress
    | .error why => throw (IO.userError s!"{name}: {why}")
    (← IO.getStdout).flush
