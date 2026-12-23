import HairyCairoChecker.Source.Derive

/-! Measure synthesis and proof checking separately. Replay intentionally
sees bad proposals that cannot be obtained through ordinary synthesis. -/

open HairyCairoChecker HairyCairoChecker.V1 Source.Infer
open HairyCairoSpec.Source.FieldProgram (read)

private def required {α : Type} (x : Except String α) := IO.ofExcept x

private def load (root file : String) : IO Lean.Json := do
  required (Lean.Json.parse (← IO.FS.readFile (root ++ "/" ++ file)))

private def measureDerivation (root : String) : IO Unit := do
  let src ← IO.FS.readBinFile (root ++ "/input.cairo")
  let fn ← required (read src "main")
  let p ← required (Sierra.parse (← load root "s.json"))
  let c ← required (Casm.parse (← load root "c.json"))
  let t ← required (Cert.parse (← load root "t.json"))
  let id ← required ((← load root "proof.json").getObjValAs? Nat "function_id")
  let [f] := p.funcs.filter (·.id == id) | throw (IO.userError "entry")
  let some ⟨o,_⟩ := Automatic.entryOf p t f | throw (IO.userError "offset")
  let args := inputs 0 (List.replicate fn.arity 1)
  let rejected := propose c o args { multiply := false }
  let .error reason := rejected | throw (IO.userError "unexercised missing rule")
  unless reason.contains "missing rule assert_eq.mul" && reason.contains "PC " do
    throw (IO.userError reason)
  let start ← IO.monoNanosNow
  let (tree,n) ← required (propose c o args)
  let splitAt ← IO.monoNanosNow
  let ⟨_,accepted⟩ ← required (Automatic.attach (Automatic.check p c t {}))
  let ⟨_allInputs⟩ ← required (checkCover accepted f fn o tree)
  let stop ← IO.monoNanosNow
  let .branch x a b := tree | throw (IO.userError "expected both arms")
  for bad in [a,b,.branch x a a,.branch x b b,.branch x b a,.leaf [] 0] do
    if let .ok _ := checkCover accepted f fn o bad then
      throw (IO.userError "incomplete, swapped or empty cover accepted")
  IO.println (Lean.Json.mkObj [("nodes",.num n),("generation_ns",.num (splitAt-start)),
    ("verification_ns",.num (stop-splitAt)),("withheld",.str reason)]).compress

def main (args : List String) : IO Unit := args.forM measureDerivation
