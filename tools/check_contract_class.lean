import HairyCairoChecker.Starknet.Check
import HairyCairoChecker.Gas.Solve
import Lean.Data.Json

/-! Run `HairyCairoChecker.V1.Starknet.certify` on contract classes.

Arguments: groups of five files, namely Sierra, CASM, certificate, gas costs and entry points. The last
is `{"external": [[selector, function, offset], ...], "constructor": [...]}` with decimal strings for
selectors. One JSON line is printed for each group. `ok` means that Lean built the proof. -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

private def point (j : Json) : Except String Starknet.Point := do
  match ← j.getArr? with
  | #[s, k, e] =>
    let some n := (← s.getStr?).toNat? | throw "expected a decimal selector"
    unless n < PRIME do throw "selector outside the field"
    return (Felt.ofNat' n, ← k.getNat?, ← e.getNat?)
  | _ => throw "expected selector, function and offset"

private def points (j : Json) (key : String) : Except String (List Starknet.Point) := do
  (← (← j.getObjVal? key).getArr?).toList.mapM point

private def run (sierra casm cert costs entries : Json) : Except String (Nat × Nat) := do
  let p ← V1.Sierra.parse sierra
  let c ← V1.Casm.parse casm
  let t ← V1.Cert.parse cert
  let table ← Gas.Costs.parse costs t.upstream
  let ⟨pair, _⟩ ← Starknet.certify p c t table (← points entries "external") (← points entries "constructor")
  return (p.stmts.size, pair.target.external.length + pair.target.constructor.length)

private def all : List String → IO Unit
  | s :: c :: t :: k :: e :: rest => do
    let read := fun (path : String) => do IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let line := match run (← read s) (← read c) (← read t) (← read k) (← read e) with
      | .ok (n, d) => Json.mkObj [("ok", true), ("statements", n), ("entries", d)]
      | .error why => Json.mkObj [("ok", false), ("reason", why)]
    IO.println line.compress
    all rest
  | [] => return
  | _ => throw (IO.userError "expected groups of five files")

def main (args : List String) : IO Unit := all args
