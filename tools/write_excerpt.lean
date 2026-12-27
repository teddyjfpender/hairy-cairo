import HairyCairoChecker.Improve.Excerpt

/-! Write the statements that one entry point of a contract can reach as a Lean literal (`Improve.Paths.Excerpt`).

    write_excerpt.lean NAME FUNCTION EVIDENCE ENTRY

ENTRY is the name of the entry point, for the comment. FUNCTION is the id of the Sierra function, and EVIDENCE is a folder
that `hc certify NEW --original OLD -o` wrote.
`--write` of `tools/check_property.py` and of `tools/check_openzeppelin.py` runs this. No proof trusts it. -/

open HairyCairoChecker HairyCairoChecker.Improve

def main : List String → IO UInt32
  | [name, func, dir, entry] => do
    let r ← IO.ofExcept (← readPair dir)
    let some f := r.old.funcs.find? (some ·.id == func.toNat?) | throw (IO.userError "no function with this id")
    IO.print ((← IO.ofExcept (r.pair.join.excerpt f.entry)).source name
      s!"The statements that `{entry}` can reach, and their libfuncs.")
    return 0
  | _ => do
    IO.eprintln "usage: write_excerpt.lean NAME FUNCTION EVIDENCE ENTRY"
    return 2
