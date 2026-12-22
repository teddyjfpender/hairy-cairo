import HairyCairoChecker.SierraCasm.Semantic
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Every obstacle to semantic typing in a program, not only the first refusal.

For each case directory, read the Sierra program and its certified cost table,
then ask the checker's own functions about every declared type, every function
signature and every statement. The output is a diagnostic. It accepts nothing. -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

/-- A readable type: the generic name and its type or value arguments. -/
private def typeName (p : Sierra) : Nat → Nat → String
  | 0, _ => "…"
  | depth + 1, n => match p.types.lookup n with
    | none => "?"
    | some d =>
      let user := do
        let u ← ((← d.args.head?).getObjVal? "UserType").toOption
        (u.getObjValAs? String "debug_name").toOption
      match user with
      | some name => name
      | none =>
        let args := d.args.map fun a =>
          match typeArg a, valueArg a with
          | some t, _ => typeName p depth t
          | _, some v => toString v
          | _, _ => "_"
        if args.isEmpty then d.generic else s!"{d.generic}<{", ".intercalate args}>"

private def libName (p : Sierra) (d : Decl) : String :=
  let args := d.args.map fun a =>
    match typeArg a, valueArg a with
    | some t, _ => typeName p 4 t
    | _, some v => toString v
    | _, _ => "_"
  if args.isEmpty then d.generic else s!"{d.generic}<{", ".intercalate args}>"

/-- Why a type has no domain: the smallest constructs below it that the decoder
refuses. `result` is the panic result ABI, `enum` an enum that is not an option. -/
private def blockers (p : Sierra) : Nat → Nat → List String
  | 0, _ => ["deep type"]
  | depth + 1, n =>
    if (Automatic.resultDomain p n).isSome || (Automatic.orderedRange p n).isSome ||
      (Automatic.slotType p n).isSome then [] else
    match p.types.lookup n with
    | none => ["unknown type"]
    | some d =>
      let ids := d.args.filterMap typeArg
      let below := (ids.flatMap (blockers p depth)).eraseDups
      let panics := match ids with
        | [_, e] => (Automatic.members d "Enum").isSome &&
          ((p.types.lookup e).bind (Automatic.members · "Struct")).any fun ms =>
            ms.length == 2 && ms.any fun a => (p.types.lookup a).any (·.generic == "Array")
        | _ => false
      if d.generic == "Enum" && panics then
        ("type result" :: (ids.take 1).flatMap (blockers p depth)).eraseDups
      else if d.generic == "Enum" then ("type enum" :: below).eraseDups
      else if d.generic == "Struct" || d.generic == "Snapshot" || d.generic == "Const" then
        if below.isEmpty then ["type " ++ d.generic] else below
      else if d.generic == "Array" then ("type Array" :: below).eraseDups
      else if d.generic == "Uninitialized" then if below.isEmpty then ["locals"] else below
      else if below.isEmpty then ["type " ++ d.generic] else (("type " ++ d.generic) :: below).eraseDups

/-- Operations that only move a value: what they lack is a domain for the type. -/
private def moves := ["store_temp", "rename", "drop", "dup", "snapshot_take", "struct_construct",
  "struct_deconstruct", "struct_snapshot_deconstruct", "enum_init", "enum_match_v2", "enum_match",
  "enum_snapshot_match"]

/-- The capabilities one refused statement is waiting for. -/
private def needs (p : Sierra) (d : Decl) : List String :=
  let locals := ["alloc_local", "store_local", "finalize_locals"].contains d.generic
  if locals || moves.contains d.generic then
    let b := (d.args.filterMap typeArg |>.flatMap (blockers p 12)).eraseDups
    if b.isEmpty then [if locals then "locals" else d.generic] else b
  else [d.generic]

/-- Successors and callee of a statement. -/
private def edges (p : Sierra) (md : Meta) (i : Nat) : List Nat × Option Nat :=
  match p.stmts[i]? with
  | some (.invoke _ _ brs) =>
    (brs.map fun b => b.target.getD (i+1), (directCallAt p md i).map fun x => x.1.entry)
  | _ => ([], none)

private partial def body (p : Sierra) (md : Meta) (todo seen : List Nat) : List Nat :=
  match todo with
  | [] => seen
  | i :: rest => if seen.contains i then body p md rest seen else body p md ((edges p md i).1 ++ rest) (i :: seen)

private partial def callees (g : List (Nat × List Nat)) (todo seen : List Nat) : List Nat :=
  match todo with
  | [] => seen
  | f :: rest => if seen.contains f then callees g rest seen
    else callees g ((g.lookup f).getD [] ++ rest) (f :: seen)

private def survey (dir : System.FilePath) (sierra : System.FilePath) : IO Json := do
  let (sj,sh) ← load sierra
  let (k,_) ← load (dir / "costs.json")
  let (tj,_) ← load (dir / "cert.json")
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  let cert ← IO.ofExcept (Cert.parse tj)
  let table ← IO.ofExcept (Gas.Costs.parse k cert.upstream)
  let gas ← IO.ofExcept (Gas.solveMeta p table sh)
  let md : Meta := {gas, usages := table.usages}
  let types := p.types.filterMap fun (n,_) =>
    if Automatic.propertiesMatch p n then none else some (typeName p 4 n)
  let mut rules : List (String × String × Nat) := []
  let mut wants : List String := []
  for i in List.range p.stmts.size do
    let some (.invoke lf _ _) := p.stmts[i]? | continue
    let some d := p.libfuncs.lookup lf | continue
    match sourceAt p md i with
    | none =>
      if (directCallAt p md i).isNone then
        rules := (d.generic, libName p d, i) :: rules
        wants := needs p d ++ wants
    | some (op,_,_) =>
      let paired := pairedAt p md i &&
        (op == .wordWitness || op == .mulWitness || op == .doubleDiv || op == .quadDiv)
      let measured := match op with | .withdrawGas _ | .redepositGas _ => true | _ => false
      let inverted := op == .inverse && (Automatic.inverseStep p d).isSome
      unless paired || measured || inverted || (Automatic.stepFor p d op).isSome ||
          (Automatic.ruleFor p d op).isSome do
        rules := (d.generic, libName p d, i) :: rules
        wants := needs p d ++ wants
  let params := (p.funcs.flatMap fun f => f.params.map Prod.snd).eraseDups.filter fun n =>
    (Automatic.domain p n).isNone && (Automatic.orderedRange p n).isNone
  let returns := (p.funcs.flatMap (·.rets)).eraseDups.filter fun n => (Automatic.resultDomain p n).isNone
  let graph := p.funcs.map fun f =>
    (f.entry, (body p md [f.entry] []).filterMap fun i => (edges p md i).2)
  let recursive := p.funcs.filter fun f =>
    (callees graph ((graph.lookup f.entry).getD []) []).contains f.entry
  -- Types used only in signatures count as well.
  wants := (params ++ returns).flatMap (blockers p 12) ++ wants
  -- Every loop needs a gas measure, on whichever traversal types it.
  let metered := p.libfuncs.any fun (_, d) => d.generic == "withdraw_gas" || d.generic == "withdraw_gas_all"
  if metered then wants := "gas measure" :: wants
  let names := (rules.map fun (_,n,_) => n).eraseDups.reverse
  return .mkObj [
    ("dir", .str dir.toString),
    ("needs", Lean.toJson wants.eraseDups),
    ("types", Lean.toJson types.eraseDups), ("params", Lean.toJson (params.map (typeName p 4))),
    ("returns", Lean.toJson (returns.map (typeName p 4))),
    ("rules", Lean.toJson names),
    ("uses", .mkObj (names.map fun n =>
      (n, Lean.toJson (rules.filter (·.2.1 == n)).length))),
    ("recursive", Lean.toJson recursive.length),
    ("mutual", Lean.toJson (recursive.any fun f =>
      !((graph.lookup f.entry).getD []).contains f.entry))]

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => throw (IO.userError "usage: semantic_needs WORK_DIR=SIERRA ...")
  | _ => for arg in args do
      let [dir, sierra] := arg.splitOn "=" | throw (IO.userError s!"expected WORK_DIR=SIERRA, got {arg}")
      IO.println (← survey dir sierra).compress
  return 0
