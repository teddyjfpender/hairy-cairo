import MyToken.Compiled
import HairyCairoChecker.Improve.Excerpt

/-! Does `announced_by_original` hold for this class?

    lake env lean --run Check.lean EVIDENCE

EVIDENCE is the folder that `hc certify NEW --original OLD -o EVIDENCE` wrote. The program checks the pair again and does not
believe the report. It ends with 0 only if it has a proof for this class. -/

open Lean HairyCairoChecker.Improve HairyCairoChecker.Improve.OpenZeppelin

/-- The table of the class: selector, function and offset of each entry point. -/
def readDoors (dir : String) : IO Doors := do
  let table ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir ++ "/class-entries.json")))
  IO.ofExcept do
    (← (← table.getObjVal? "external").getArr?).toList.mapM fun row => do
      let some selector := (← (← row.getArrVal? 0).getStr?).toNat? | throw "a selector is no number"
      return (selector, ← (← row.getArrVal? 1).getNat?, ← (← row.getArrVal? 2).getNat?)

/-- The answer for one folder: a sentence, and whether the theorem holds. -/
def judge (dir : String) : IO (Bool × String) := do
  let r ← match ← readPair dir with
    | .ok r => pure r
    | .error why => return (false, s!"refused: {why}")
  let doors ← readDoors dir
  if reads : r.pair.join.reads transferCode = true then
    if leads : r.pair.leads r.cert doors transferSelector transferCode.entry = true then
      -- This line compiles only because the theorem applies to this class.
      have _ : r.pair.Answers r.casm r.cert doors transferSelector MyToken.Announced :=
        MyToken.announced_by_original r.valid reads leads
      return (true, "MyToken.announced_by_original holds for transfer of this class")
    else return (false, "refused: the selector of transfer does not lead to the function of the theorem")
  else return (false, "refused: the original is another class than the one of the theorem")

def main : List String → IO UInt32
  | [dir] => do
    let (holds, text) ← judge dir
    IO.println text
    return if holds then 0 else 1
  | _ => do
    IO.eprintln "usage: lake env lean --run Check.lean EVIDENCE"
    return 2
