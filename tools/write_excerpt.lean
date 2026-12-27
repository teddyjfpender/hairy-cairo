import HairyCairoChecker.Improve.Excerpt

/-! Write the statements that one entry point of a contract can reach as a Lean literal (`Improve.Paths.Excerpt`).

    write_excerpt.lean NAME FUNCTION EVIDENCE

FUNCTION is the id of the Sierra function, and EVIDENCE is a folder that `hc certify NEW --original OLD -o` wrote.
`tools/check_property.py --write` runs this. No proof trusts it. -/

open HairyCairoChecker HairyCairoChecker.Improve

def main : List String → IO UInt32
  | [name, func, dir] => do
    let r ← IO.ofExcept (← readPair dir)
    let some f := r.old.funcs.find? (some ·.id == func.toNat?) | throw (IO.userError "no function with this id")
    IO.print ((← IO.ofExcept (r.pair.join.excerpt f.entry)).source name)
    return 0
  | _ => do
    IO.eprintln "usage: write_excerpt.lean NAME FUNCTION EVIDENCE"
    return 2
