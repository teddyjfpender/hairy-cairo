import HairyCairoChecker

/-! A byte-identical metered contract with the conditional rule switched off
must still refuse the intermediate obligation, even with well-shaped returns. -/

open HairyCairoChecker
open Lean (Json)

#print axioms HairyCairoSpec.Refine.TypedFlow.Safe.storageCall
#print axioms V1.AutomaticSafe.soundUnder
#print axioms V1.AutomaticSafe.machineUnder
#print axioms V1.AutomaticSafe.nonvacuous

private def read (dir : System.FilePath) (name : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (dir / name)))

def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected the Sizes certificate directory")
  let dir := System.FilePath.mk folder
  let p ← IO.ofExcept (V1.Sierra.parse (← read dir "sierra.json"))
  let c ← IO.ofExcept (V1.Casm.parse (← read dir "casm.json"))
  let t ← IO.ofExcept (V1.Cert.parse (← read dir "cert.json"))
  let table ← IO.ofExcept (Gas.Costs.parse (← read dir "costs.json") t.upstream)
  let digest := Sha256.hexDigest (← IO.FS.readBinFile (dir / "sierra.json"))
  let ⟨md, _⟩ ← IO.ofExcept (Math.Redeposit.price p table digest)
  let _ ← IO.ofExcept (V1.AutomaticSafe.checkUnder true p c t md)
  match V1.AutomaticSafe.check p c t md with
  | .ok _ => throw (IO.userError "unconditional check accepted unrestricted reply gas")
  | .error why =>
    unless why.contains "redeposit_gas" || why.contains "incorrect return types" do
      throw (IO.userError s!"unexpected obligation {why}")
    IO.println why
