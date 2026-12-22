import HairyCairoChecker.SierraCasm.AutomaticSafe
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! What keeps a program from safe typed returns.

Some Sierra relations return cells without a range. For each such group the survey
assumes the declared result types, and then withdraws one assumption at a time. A
group is listed when the program fails without it and all the others. Refusals that
remain under every assumption are listed as they are. Paths behind a remaining
refusal are not visited, so the list of such a program can be incomplete. The
output is a diagnostic. It accepts nothing. -/

open HairyCairoSpec HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def word (bits : Nat) : Shape := .ty (scalar (.word bits))

private def argument (p : Sierra) (d : Decl) : Option Shape := do
  AutomaticSafe.shape p (← typeArg (← d.args.head?))

/-- The four 96-bit limbs of a circuit output. -/
private def limbs (p : Sierra) : Option Shape := do
  let (n, _) ← p.types.find? fun (n, d) => d.generic == "Struct" && p.typeSize n == some 4 &&
    ((Automatic.members d "Struct").getD []).length == 4 &&
    ((Automatic.members d "Struct").getD []).all fun m => (p.types.lookup m).any fun t =>
      t.generic == "BoundedInt" && t.args.mapM valueArg == some [0, 2^96 - 1]
  AutomaticSafe.shape p n

private def groups (p : Sierra) : List (String × AutomaticSafe.Assumed) := [
  ("memory contents", fun d _ => do
    if d.generic == "unbox" then return [[← argument p d]]
    if d.generic == "felt252_dict_entry_get" then return [[.cells 1, ← argument p d]]
    none),
  ("array length", fun d _ => if d.generic == "array_len" then some [[word 32]] else none),
  ("builtin contract", fun d _ => do
    if d.generic == "u128_byte_reverse" then return [[.cells 1, word 128]]
    if d.generic == "get_circuit_output" then return [[← limbs p, .cells 8]]
    let b ← [("bitwise", 128), ("u8_bitwise", 8), ("u16_bitwise", 16), ("u32_bitwise", 32),
      ("u64_bitwise", 64)].lookup d.generic
    return [[.cells 1, word b, word b, word b]]),
  ("squash refund", fun d ss => match d.generic, ss with
    | "felt252_dict_squash", [_, .gas a, _, _] => some [[.cells 1, .gas a, .cells 1, .cells 2]]
    | _, _ => none),
  ("price table", fun d ss => match d.generic, ss with
    | "withdraw_gas", [_, .gas a] | "withdraw_gas_all", [_, .gas a, _] =>
      some [[.cells 1, .gas (a + 2^64)], [.cells 1, .gas a]]
    | "redeposit_gas", [.gas a] => some [[.gas a]]
    | "get_unspent_gas", [.gas a] => some [[.gas a, word 128]]
    | _, _ => none)]

private def together (gs : List (String × AutomaticSafe.Assumed)) : AutomaticSafe.Assumed :=
  fun d ss => gs.findSome? fun g => g.2 d ss

private def survey (dir sierra : System.FilePath) : IO Json := do
  let (sj,sh) ← load sierra
  let (k,_) ← load (dir / "costs.json")
  let (tj,_) ← load (dir / "cert.json")
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  let cert ← IO.ofExcept (Cert.parse tj)
  let table ← IO.ofExcept (Gas.Costs.parse k cert.upstream)
  let gas ← IO.ofExcept (Gas.solveMeta p table sh)
  let md : Meta := {gas, usages := table.usages.filter fun row => row.2.any (· != 0)}
  let plain := AutomaticSafe.refusals p md fun _ _ => none
  let gs := groups p
  let rest := AutomaticSafe.refusals p md (together gs)
  let needed := gs.filter fun g =>
    (AutomaticSafe.refusals p md (together (gs.filter (·.1 != g.1)))).any (!rest.contains ·)
  return .mkObj [("dir", .str dir.toString), ("safe", .bool plain.isEmpty),
    ("needs", Lean.toJson (needed.map (·.1))), ("rest", Lean.toJson rest),
    ("refusals", Lean.toJson plain)]

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw (IO.userError "usage: safe_blockers WORK_DIR=SIERRA ...")
  for arg in args do
    let [dir, sierra] := arg.splitOn "=" | throw (IO.userError s!"expected WORK_DIR=SIERRA, got {arg}")
    IO.println (← survey dir sierra).compress
  return 0
