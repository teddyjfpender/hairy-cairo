import HairyCairoChecker.Target.Sierra
import HairyCairoChecker.Math.Redeposit
import HairyCairoChecker.Sha256

/-! # The target semantics on corpus programs

For each program: does the semantic gate accept it, do the signatures read, and does the view give
back the outcome of the entry? The values are compared with the pinned 2.22.0 run. Each
accepted reading is then altered and must change.

  cd checker && lake env lean --run ../tools/check_target.lean SIERRA CASM CERT COSTS RUN

One result line per program. This is a test of definitions, not a proof about a program.
-/

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Target

/-- The outcome of a call. -/
def call (p : V1.Sierra) (md : Meta) (mode : Semantic.Mode) (f : SFunc) (args : List Sierra.Value) :
    Except String Outcome :=
  match mode with
  | .deterministic => (Automatic.evaluate p md f args).map .success
  | .family => AutomaticOutcome.evaluate p md f args

/-- The function that the runner called. Names are used here only, to find its declaration. -/
def entry (p : V1.Sierra) (sierra run : Json) : Except String SFunc := do
  let name ← run.getObjValAs? String "entry"
  for f in ← sierra.getObjValAs? (List Json) "funcs" do
    let id ← f.getObjVal? "id"
    if (id.getObjValAs? String "debug_name").toOption == some name then
      let n ← id.getObjValAs? Nat "id"
      let some f := p.funcs.find? (·.id == n) | throw "entry"
      return f
  throw "no entry"

/-- Cells that must not be read as `o`. -/
def alterations (o : Outcome) (cells : List Felt) : List (List Felt) :=
  let last := cells.length - 1
  let change := fun k => cells.modify k (· + 1)
  let longer := [cells ++ [0], cells.dropLast]
  match o with
  | .success _ => longer ++ (List.range cells.length).map change
  | _ => change last :: change (last - 1) :: longer

/-- Compare one call with the recorded run. -/
def compare (p : V1.Sierra) (md : Meta) (mode : Semantic.Mode) (f : SFunc) (run : Json) :
    Except String String := do
  -- The recorded entry takes at most a range-check pointer.
  unless f.params.all fun x => isRc p x.2 do return "not-compared"
  let o ← call p md mode f (f.params.map fun _ => [Felt.ofNat' 1000])
  for x in [0, 1, 77, Felt.ofInt (-1)] do
    let cells := (o.render x).flatten
    unless decode p mode f (some cells) == .outcome o do throw "outcome not read back"
    unless (alterations o cells).filter (· != cells) |>.all
        (fun c => decode p mode f (some c) != .outcome o) do throw "altered cells read as the outcome"
  unless decode p mode f none == .absent do throw "absent cells were read"
  let status ← run.getObjValAs? String "status"
  let values ← (← run.getObjValAs? (List String) "values").mapM fun v =>
    match v.toNat? with
    | some n => pure (Felt.ofNat' n)
    | none => throw s!"value {v}"
  match o with
  | .success vs =>
    unless status == "success" do throw s!"runner reports {status}"
    unless values.isSuffixOf vs.flatten do throw "the runner returned other values"
    return "agrees"
  | _ =>
    if status == "success" then throw "the runner returned normally"
    return "panics"

/-- All checks for one program on one route. -/
def one (s c t k r : String) : Except String String := do
  let p ← V1.Sierra.parse (← Json.parse s)
  let c ← V1.Casm.parse (← Json.parse c)
  let t ← V1.Cert.parse (← Json.parse t)
  let table ← Gas.Costs.parse (← Json.parse k) t.upstream
  let ⟨md, _⟩ ← Math.Redeposit.price p table (Sha256.hexDigest s.toUTF8)
  match Semantic.check p c t md with
  | .error e => return s!"refused {e.take 100}"
  | .ok ⟨(mode, _), _⟩ =>
    unless signaturesOk p mode do return "signatures"
    let name := if mode = .deterministic then "deterministic" else "family"
    let run ← Json.parse r
    return s!"accepted {name} {← compare p md mode (← entry p (← Json.parse s) run) run}"

/-- Print one line. -/
def main (args : List String) : IO Unit := do
  let [s, c, t, k, r] := args | throw (IO.userError "expected SIERRA CASM CERT COSTS RUN")
  let read := fun (f : String) => IO.FS.readFile f
  match one (← read s) (← read c) (← read t) (← read k) (← read r) with
  | .ok line => IO.println line
  | .error e => throw (IO.userError s!"FAILED {e.take 200}")
