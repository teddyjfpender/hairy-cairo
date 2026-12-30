import HairyCairoChecker.Starknet.OsCircuitVisit
import HairyCairoChecker.SierraCasm.Sierra
import Std.Data.HashMap

/-! Replay the projected success fragments from check_os_circuits.py.
Use the Sierra parser and graph layout of the normal checker. Reassemble
the whole fragment before comparing its words with the recorded memory.
The input reader, relocation, oracle and isolation of the parent call are
external to the local execution proof.
-/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Trust.OsBatchVisit
open HairyCairoSpec.Sierra.Circuit (Layout Query)
open HairyCairoChecker.V1 (typeArg)
open HairyCairoChecker.V1.OsTrace (mismatch)
open HairyCairoChecker.V1.OsCircuitVisit (visit)
open HairyCairoChecker.V1.Sierra (parse)
open Lean (Json)

private abbrev Program := HairyCairoChecker.V1.Sierra

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def integer (word : String) : IO Nat := do
  let some x := word.toNat? | throw (IO.userError "invalid unsigned cell")
  return x

private def projection (path : String) : IO (Memory × Nat × Nat × Nat × Nat) := do
  let f ← IO.FS.Handle.mk path .read
  let [a,b,c,d] ← ((← f.getLine).trimAscii.toString.splitOn " ").mapM integer
    | throw (IO.userError "missing segment extent")
  ensure (a < b && b ≤ c && c < d && d < 2^64) "unordered modular segments"
  let mut cells : Std.HashMap Nat Felt := {}
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let [i,x] ← (line.trimAscii.toString.splitOn " ").mapM integer
      | throw (IO.userError "malformed projected cell")
    ensure (i < 2^64 && x < PRIME && !cells.contains i) "invalid or duplicate cell"
    cells := cells.insert i (Felt.ofNat' x)
  ensure (b-a + (d-c) ≤ cells.size) "missing headers"
  let m : Memory := fun i => cells[i]?
  ensure (OsBatch.check .add m a b && OsBatch.check .mul m c d) "modular equation or header"
  return (m,a,b,c,d)

private def row (xs : List Nat) : Except String Registers := do
  let [pc,ap,fp] := xs | throw "bad trace state"
  unless pc < 2^64 && ap < 2^64 && fp < 2^64 do throw "unbounded trace state"
  return ⟨pc,ap,fp⟩

private def inputs (refs : List (Bool × Int)) : Except String (List RefExpr) := do
  let mk (r : Bool × Int) : CellExpr := .deref ⟨if r.1 then .fp else .ap,r.2⟩
  let [a,m,ao,na,mo,nm,last,w,x,y,z,zero,one] := refs.map mk
    | throw "bad evaluator references"
  return [[a],[m],[ao,na,mo,nm],[last],[w,x,y,z],[zero],[one]]

private def layoutAt (p : Program) (j ty : Nat) : Except String Layout := do
  let some (.invoke id _ _) := p.stmts[j]? | throw "expected invoke"
  let some decl := p.libfuncs.lookup id | throw "missing libfunc"
  let [arg] := decl.args | throw "missing circuit type"
  unless decl.generic == "eval_circuit" && typeArg arg == some ty do
    throw "expected evaluation of the named circuit"
  let some l := p.circuitLayout ty | throw "invalid circuit graph"
  return l

-- Probe the first real fragment. Even the untaken immediate and each
-- individual header must be present before completion with zero.
private def controls (m : Memory) (tr : Nat → Registers) (a b : Span)
    (c : Compiled) (ins : List RefExpr) (l : Layout) (q : Query) : Except String Unit := do
  let test (h : Memory) (x y : Span) :=
    visit h (OsBatch.fill h (fun _ => 0)) tr 0 22 x y c ins l q
  for addr in [(tr 0).pc,(tr 0).pc+24,q.add.val+6,q.mul.val+6,q.adds.val,
      q.muls.val,(q.base l).val] do
    if test (fun i => if i = addr then none else m i) a b then
      throw s!"missing observation accepted at {addr}"
  if test m { a with last := q.add.val } b || test m a { b with last := q.mul.val } then
    throw "empty advances accepted"
  let changed (k : Nat) := if k = 22 then { tr k with pc := (tr k).pc+1 } else tr k
  if (mismatch m changed 0 22).isNone then throw "changed exit accepted"

private def fragment (p : Program) (m : Memory) (a b : Span) (j : Json)
    (prev x y : Nat) : Except String (Nat × Nat × Nat) := do
  let step ← j.getObjValAs? Nat "step"
  unless prev ≤ step do throw "overlapping fragments"
  let l ← layoutAt p (← j.getObjValAs? Nat "statement") (← j.getObjValAs? Nat "ty")
  let ins ← inputs (← j.getObjValAs? (List (Bool × Int)) "refs")
  let target ← j.getObjValAs? Int "jump"
  let some c := circuitEvalImpl l target ins | throw "unrecognized evaluator"
  let states := (← (← j.getObjValAs? (List (List Nat)) "rows").mapM row).toArray
  unless states.size == 23 && c.size == 25 do throw "different evaluator size"
  let tr := fun i => states[i]?.getD (⟨0,0,0⟩ : Registers)
  let s := tr 0
  let some [[add],[mul],[ao,na,mo,nm],[last],modulus,[zero],[one]] := evalRefs m s ins
    | throw "missing input value"
  let q : Query := ⟨add,mul,ao,na,mo,nm,last,modulus⟩
  unless zero == 0 && one == 1 && add.val == x && mul.val == y && na != 0 && nm != 0 do
    throw "empty table, different constants or prior pointer"
  let H := OsBatch.fill m (fun _ => 0)
  unless visit m H tr 0 22 a b c ins l q do
    throw "different descriptor, batch, evaluator code, inputs or exit"
  if let some k := mismatch m tr 0 22 then throw s!"sparse evaluator transition {k}"
  if let some k := mismatch H tr 0 22 then throw s!"completed evaluator transition {k}"
  if prev == 0 then controls m tr a b c ins l q
  return (step+22,x+7*na.val,y+7*nm.val)

/-- Validate all supplied fragments and their complete call advances. -/
def main (args : List String) : IO Unit := do
  let [source,projectionFile,windows] := args
    | throw (IO.userError "usage: check_os_circuits.lean sierra.json projection.txt windows.json")
  let p ← IO.ofExcept (parse (← IO.ofExcept (Json.parse (← IO.FS.readFile source))))
  let (m,a,b,c,d) ← projection projectionFile
  let calls ← IO.ofExcept (← IO.ofExcept (Json.parse (← IO.FS.readFile windows))).getArr?
  ensure (!calls.isEmpty) "empty sample"
  let mut n := 0
  let mut next := 0
  let mut step := 0
  let mut lastA := a
  let mut lastM := c
  let mut totalA := 0
  let mut totalM := 0
  for call in calls do
    let i ← IO.ofExcept (call.getObjValAs? Nat "call")
    let [x,y] ← IO.ofExcept (call.getObjValAs? (List Nat) "add")
      | throw (IO.userError "missing AddMod slice")
    let [z,w] ← IO.ofExcept (call.getObjValAs? (List Nat) "mul")
      | throw (IO.userError "missing MulMod slice")
    ensure (next ≤ i && lastA ≤ x && x < y && lastM ≤ z && z < w) "overlap or empty slice"
    let samples ← IO.ofExcept (call.getObjValAs? (List Json) "samples")
    ensure (!samples.isEmpty) "empty call"
    let mut add := x
    let mut mul := z
    for sample in samples do
      match fragment p m ⟨a,b,x,y⟩ ⟨c,d,z,w⟩ sample step add mul with
      | .error reason => throw (IO.userError s!"fragment {n}: {reason}")
      | .ok (u,v,r) =>
        step := u
        add := v
        mul := r
        n := n+1
    ensure (add == y && mul == w) "different return pointers"
    next := i+1
    lastA := y
    lastM := w
    totalA := totalA + (y-x)/7
    totalM := totalM + (w-z)/7
  IO.println (s!"Checked {n} successful evaluations, {calls.size} call(s), {22*n} steps, " ++
    s!"{totalA} AddMod and {totalM} MulMod rows.")
