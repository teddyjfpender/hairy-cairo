import HairyCairoChecker.SierraCasm.ArrayContents
import HairyCairoChecker.SierraCasm.Closed

/-! Run the array analysis on compiled programs.

`ArrayContents.verify` must accept each program with a complete certificate.
Then `ArrayContents.run_sound` applies to it. For each program the output has
the array statements the analysis reaches, those whose input list it knows, the
functions that return an array or a box by their signature, and those for which
all of them are claimed. A changed return claim must be refused wherever a
function returns something without an array. -/

open HairyCairoSpec.Refine.ArrayFlow
open HairyCairoChecker.V1

private def require (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def load (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

private def gas (j : Lean.Json) : Except String Meta := do
  let rows ← j.getObjValAs? (Array Lean.Json) "gas"
  let gas ← rows.toList.mapM fun r => return (← r.getObjValAs? Nat "statement", ← r.getObjValAs? Nat "amount")
  let usages ← match j.getObjVal? "token_usages" with
    | .error _ => pure []
    | .ok rows => (← rows.getArr?).toList.mapM fun r =>
      return (← r.getObjValAs? Nat "statement", (← r.getObjValAs? (Array Nat) "usages").toList)
  return { gas, usages }

/-- One program: its name and its Sierra, CASM, certificate and gas metadata. -/
private def report : List String → IO String
  | [name, sierra, casm, cert, md] => do
    let p ← IO.ofExcept (Sierra.parse (← load sierra))
    let c ← IO.ofExcept (Casm.parse (← load casm))
    let t ← IO.ofExcept (Cert.parse (← load cert))
    let md ← IO.ofExcept (gas (← load md))
    let r ← IO.ofExcept (checkComplete p c t md)
    require (ArrayContents.verify p c t md r.envs) s!"{name}: refused"
    let sites := ArrayContents.sites p c t md r.envs
    let F := ArrayContents.propose p c t md r.envs
    let declared := p.funcs.map fun f =>
      (F.ret f.entry, ArrayContents.slotsOf p (ArrayContents.contentTable p) f.rets)
    let arrays := declared.filter fun (_, ss) => ss.any fun s => s.2 != .plain
    let wrong := { F with ret := fun i => (F.ret i).map fun s => (s.1, .array 1 .plain) }
    let returns := p.funcs.any fun f => (F.ret f.entry).any fun s => s.2 == .plain
    require (!returns || !ArrayContents.verifyFlow p c t md r.envs wrong) s!"{name}: accepted a false claim"
    return s!"{name} {sites.length} {(sites.filter (·.2)).length} {arrays.length} \
      {(arrays.filter fun (a, b) => a == b).length}"
  | _ => throw (IO.userError "expected name, Sierra, CASM, certificate and metadata")

private partial def chunks (k : Nat) (xs : List String) : List (List String) :=
  if xs.isEmpty then [] else xs.take k :: chunks k (xs.drop k)

def main (args : List String) : IO Unit := do
  for x in chunks 5 args do IO.println (← report x)
