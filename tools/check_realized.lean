import HairyCairoChecker.Improve.Repeat

/-! Can a property of all accepted runs of the CASM of an original go over to the CASM of an optimized program?

    check_realized.lean OWN NEXT...

OWN is a folder with the original as its own successor, and NEXT has the optimized program as a successor of the original. The
files are those that `hc-check optimized-casm` reads. For each NEXT this prints one JSON object. `carries` says that Lean has
the theorem `Accepted.carries` for these files, or else `error` says what is missing. `tools/check_realized.py` runs this. -/

open Lean HairyCairoChecker HairyCairoChecker.Improve

private def judge (own next : Accepted) (costs : Gas.Costs) : Except String Unit := do
  let ⟨T, h⟩ ← repeats next.pair own.pair own.casm own.cert costs
  if settled : own.pair.join.settledBy T = true then
    have _ : own.Carries next := Accepted.carries h settled
    return ()
  else throw "OBL-REPEAT: a prover can choose a result"

private def answer : Except String Unit → Json
  | .ok _ => .mkObj [("carries", true), ("theorem", toString ``Accepted.carries)]
  | .error why => .mkObj [("carries", false), ("error", why)]

def main : List String → IO UInt32
  | dir :: dirs => do
    let own ← IO.ofExcept (← readPair dir)
    let text ← IO.FS.readFile (dir ++ "/costs.json")
    let costs ← IO.ofExcept do Gas.Costs.parse (← Json.parse text) .cairo222
    for d in dirs do
      let result := match ← readPair d with
        | .error why => .error why
        | .ok next => judge own next costs
      IO.println (answer result).compress
    return 0
  | _ => do
    IO.eprintln "usage: check_realized.lean OWN NEXT..."
    return 2
