import HairyCairoChecker.Improve.Excerpt
import HairyCairoChecker.Improve.Erc20

/-! Do the premises of `Improve.Erc20.transfer_kept` hold for these pairs of classes?

    check_property.lean FUNCTION EVIDENCE...

EVIDENCE is a folder that `hc certify NEW --original OLD -o` wrote. For each of them this prints one JSON object. `accepted`
says that `accept` accepts the pair, or else `error` says why not. `reads` says that the literal of the library is about this
original. `checks` says that all paths of the original are good, whatever its statements are.
`tools/check_property.py` runs this. -/

open Lean HairyCairoChecker HairyCairoChecker.Improve

/-- What the theorem says about the CASM of this pair. The type of `kept` shows that `accept` and `reads` are all that
it needs from here. -/
private def Kept (r : Accepted) : Prop := r.pair.join.EveryRun r.pair.types r.casm r.cert r.pair.report
  fun F R _ decode i y => Erc20.Transfer.at Erc20.transferCode Erc20.arguments F R decode i (HairyCairoSpec.Improve.observed y)

private theorem kept (r : Accepted) (reads : r.pair.join.reads Erc20.transferCode = true) : Kept r :=
  Erc20.transfer_kept r.valid reads

private def judge (func dir : String) : IO Json := do
  match ← readPair dir with
  | .error why => return .mkObj [("accepted", false), ("error", why)]
  | .ok r =>
    let some f := r.old.funcs.find? (some ·.id == func.toNat?) | throw (IO.userError "no function with this id")
    let excerpt ← IO.ofExcept (r.pair.join.excerpt f.entry)
    let checks := r.pair.join.reads excerpt && Erc20.checks excerpt
    if reads : r.pair.join.reads Erc20.transferCode = true then
      have _ : Kept r := kept r reads
      return .mkObj [("accepted", true), ("reads", true), ("checks", checks), ("theorem", toString ``Erc20.transfer_kept)]
    else return .mkObj [("accepted", true), ("reads", false), ("checks", checks)]

def main : List String → IO UInt32
  | func :: dirs => do
    for dir in dirs do IO.println (← judge func dir).compress
    return 0
  | _ => do
    IO.eprintln "usage: check_property.lean FUNCTION EVIDENCE..."
    return 2
