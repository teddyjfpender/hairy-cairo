import HairyCairoChecker.SierraCasm.Glue

/-! LN-2 specialization inventory. The same Sierra and gas metadata that were
independently checked for the strict receipt determine each local relation.
No CASM or prover-chosen implementation enters this lookup. The omitted
layout fields are irrelevant to these semantics by Sierra.implFor_sem.
This is a reporting path. It does not itself verify a certificate. -/

open Lean (Json toJson)
open HairyCairoChecker

private def rows (sj mj : Json) : Except String Json := do
  let p ← V1.Sierra.parse sj
  let gas ← (← mj.getObjValAs? (Array Json) "gas").toList.mapM fun r => do
    return (← r.getObjValAs? Nat "statement", ← r.getObjValAs? Nat "amount")
  let usages ← match mj.getObjVal? "token_usages" with
    | .error _ => pure []
    | .ok ts => do
      let tokens ← ts.getArr?
      tokens.toList.mapM fun r => do
        let u ← r.getObjValAs? (Array Nat) "usages"
        return (← r.getObjValAs? Nat "statement", u.toList)
  let md : V1.Meta := {gas, usages}
  let mut result : Array Json := #[]
  for i in [:p.stmts.size] do
    match V1.sourceAt p md i with
    | none => result := result.push Json.null
    | some (op, _, _) =>
      let scope := V1.proofScope op
      let runtime := op.helper.any (fun site => site.kind == .runtime)
      let exported := op == .wordWitness && !V1.pairedAt p md i
      result := result.push <| Json.mkObj [
        ("claim", .str op.certName),
        ("implementation", .str (reprStr op)),
        ("lemma", .str (toString op.lemmaName)),
        ("scope", toJson scope),
        ("runtime_return", toJson runtime),
        ("exported_word_guarantee", toJson exported)]
  return .arr result

private def readData (path : String) : IO Json := do
  IO.ofExcept <| Json.parse (← IO.FS.readFile path)

/-- The request contains pairs of verifier inputs. Print one compact result
per line so that only one input pair and one output need to be live at once. -/
def main (argv : List String) : IO UInt32 := do
  let [path] := argv | throw (IO.userError "expected one file listing the inputs")
  let inputs ← IO.ofExcept (← readData path).getArr?
  for input in inputs do
    let source ← IO.ofExcept (input.getObjValAs? String "source")
    let metadata ← IO.ofExcept (input.getObjValAs? String "meta")
    let report ← IO.ofExcept (rows (← readData source) (← readData metadata))
    IO.println report.compress
  return 0
