import HairyCairoChecker.Opt.O2
import HairyCairoChecker.SierraCasm.Sierra

/-! Validation shared by unmetered loop rewrites. The certificate never
chooses its input programs. A block is identified by the actual functions
and every unmodified instruction and branch is checked. -/

namespace HairyCairoChecker.Opt.Rewrite

open Lean (Json)

/-- Equality on all executable fields. -/
def same (a b : Ins) : Bool :=
  a.body == b.body && a.incAp == b.incAp && a.hints == b.hints

/-- Compare two code streams. -/
def sameCode (a b : List Ins) : Bool :=
  a.length == b.length && (a.zip b).all fun p => same p.1 p.2

/-- Size of a sequence in CASM words. -/
def words (xs : List Ins) : Nat := (xs.map Ins.size).sum

private def block (d : Doc) (f : Fn) : List (Nat × Ins) :=
  let (_, last) := d.range f
  d.code.toList.filter (fun (pc,_) => f.entry ≤ pc && pc < last)

private def checkKept (a b : Doc) (f g : Fn) : Except String Unit := do
  let (_, stop) := a.range f
  let old := block a f
  let new := block b g
  unless old.length == new.length do throw "instruction count changed"
  for ((pc,i),(pc',i')) in old.zip new do
    let expected ← match i.body with
      | .call (.imm k) true => do
        let t := (pc : Int) + k
        if t < 0 then throw "negative call target"
        let some callee := a.fnAt? t.toNat | throw "call enters a function body"
        let some dest := b.fnNamed? callee.name | throw "missing callee"
        pure { i with body := .call (.imm ((dest.entry : Int) - pc')) true }
      | .jnz (.imm k) _ | .jump (.imm k) true => do
        let t := (pc : Int) + k
        unless (f.entry : Int) ≤ t && t < (stop : Int) && (a.at? t.toNat).isSome do
          throw "branch across functions or into an immediate"
        pure i
      | .call .. | .jnz .. | .jump .. => throw "unknown control transfer"
      | _ => pure i
    unless same expected i' do throw s!"undeclared instruction change at {pc}"

private def validateDoc (p : V1.Sierra) (s j : Json) (d : Doc) : Except String Unit := do
  if let .ok gas := j.getObjVal? "gas" then
    unless gas == Lean.toJson false do throw "metered CASM or invalid gas flag"
  let names := d.fns.map (·.name)
  let entries := d.fns.map (·.entry)
  unless names.eraseDups == names && entries.eraseDups == entries && entries.contains 0 do
    throw "duplicate name, duplicate entry or missing initial function"
  unless (← j.getObjValAs? Nat "code_size") == d.size do throw "code size differs"
  for (row,(pc,_)) in (← j.getObjValAs? (Array Json) "instructions").toList.zip d.code.toList do
    unless (← row.getObjValAs? Nat "pc") == pc do throw "bad program counter"
  let funcs ← s.getObjValAs? (Array Json) "funcs"
  unless funcs.size == d.fns.length && p.funcs.length == d.fns.length do throw "function count differs"
  let rows ← j.getObjValAs? (Array Json) "functions"
  for (f,row) in d.fns.zip rows.toList do
    let entry ← row.getObjValAs? Nat "entry_statement"
    let [sf] := funcs.toList.filter fun v => (v.getObjValAs? Nat "entry_point").toOption == some entry
      | throw "missing or ambiguous Sierra entry"
    let name ← (← sf.getObjVal? "id").getObjValAs? String "debug_name"
    unless name == f.name && (d.at? f.entry).isSome do throw "invalid CASM function entry"

/-- Apply a per-function rule after validating metadata and all relocations.
The function is given its source entry, original block and replacement. -/
def check (fmt : String) (rule : V1.Sierra → Nat → Fn → List Ins → List Ins → Json → Except String Unit)
    (s old new cert : Json) : Except String Nat := do
  unless (← cert.getObjValAs? String "format") == fmt do throw s!"expected {fmt}"
  unless (← s.getObjValAs? Nat "version") == 1 && (s.getObjVal? "sierra_program").isOk == false do
    throw "expected Sierra v1"
  let p ← V1.Sierra.parse s
  if p.types.any (fun (_,d) => d.generic == "GasBuiltin") then throw "metered Sierra"
  let a ← parseDoc old
  let b ← parseDoc new
  validateDoc p s old a
  validateDoc p s new b
  let order := fun (d : Doc) => (d.fns.mergeSort (fun f g => f.entry ≤ g.entry)).map (·.name)
  unless order a == order b do throw "physical function order changed"
  let loops ← (← cert.getObjValAs? (Array Json) "loops").toList.mapM fun j => do
    pure (← j.getObjValAs? String "function", j)
  let changed := loops.map (·.1)
  unless !changed.isEmpty && changed.eraseDups == changed &&
      changed.all (fun name => (a.fnNamed? name).isSome) do throw "empty, duplicate or unknown rewrite target"
  let rows ← old.getObjValAs? (Array Json) "functions"
  for ((f,g),row) in (a.fns.zip b.fns).zip rows.toList do
    unless f.name == g.name && f.params == g.params && f.returns == g.returns do
      throw "signature or function order changed"
    match loops.lookup f.name with
    | some witness =>
      (rule p (← row.getObjValAs? Nat "entry_statement") f ((block a f).map (·.2)) ((block b g).map (·.2)) witness).mapError
        (fun msg => s!"{f.name}: {msg}")
    | none => checkKept a b f g
  pure changed.length

end HairyCairoChecker.Opt.Rewrite
