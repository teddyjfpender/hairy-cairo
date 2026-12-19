import HairyCairoChecker.Opt.SierraWidths
import HairyCairoChecker.Opt.MulBodies
import HairyCairoSpec.Opt.Limbs

/-! # Replay typed two-limb product specialization

Recompute width facts over the original control flow. Match the complete
callee, including its type arguments, return order and all guarantee
consumers. Reconstruct the entire output from fresh declarations and
the selected helper bodies. Original functions, types, entry points,
unrelated calls and all existing declarations retain their identities.
A separate lowering check is needed for execution and fresh gas charges.
-/

namespace HairyCairoChecker.Opt.SierraNarrow

open Lean (Json toJson)
open HairyCairoChecker.Opt.SierraInline

private abbrev Defs := Std.HashMap Nat Json

private def definitions (ds : Array Json) : Except String Defs := do
  let mut m : Defs := {}
  for d in ds do
    let id ← identifier (← d.getObjVal? "id")
    if m.contains id then throw "sierra-narrow: repeated declaration"
    m := m.insert id (← d.getObjVal? "long_id")
  return m

private def arguments (defs : Defs) (id : Nat) (name : String) : Except String (Array Json) := do
  let some d := defs[id]? | throw s!"sierra-narrow: unknown declaration {id}"
  unless (← d.getObjVal? "generic_id") == .str name do
    throw s!"sierra-narrow: expected {name} at declaration {id}"
  array d "generic_args"

private def ty (item : Json) : Except String Nat := do
  fields item ["Type"]
  identifier (← item.getObjVal? "Type")

private structure Roles where
  rc : Nat
  limb : Nat
  wide : Nat
  unit : Nat
  flag : Nat
  pair : Nat

private def roles (defs : Defs) (f : Fn) : Except String Roles := do
  let #[rc, w, w'] := f.types | throw "sierra-narrow: parameters"
  let #[rc', pair] := f.returns | throw "sierra-narrow: result"
  unless rc == rc' && w == w' && f.params == #[0, 1, 2] &&
    (← arguments defs rc "RangeCheck").isEmpty do throw "sierra-narrow: signature"
  let #[_, lo, hi] ← arguments defs w "Struct" | throw "sierra-narrow: limbs"
  let a ← ty lo
  unless (← ty hi) == a && (← arguments defs a "u128").isEmpty do
    throw "sierra-narrow: expected u128 limbs"
  let #[tag, word, flag] ← arguments defs pair "Struct" | throw "sierra-narrow: pair"
  let b ← ty flag
  let #[_, no, yes] ← arguments defs b "Enum" | throw "sierra-narrow: bool"
  let u ← ty no
  let #[tuple] ← arguments defs u "Struct" | throw "sierra-narrow: unit"
  fields tuple ["UserType"]
  unless (← ty yes) == u && (← ty word) == w && tag == tuple do
    throw "sierra-narrow: incorrect result layout"
  return ⟨rc, a, w, u, b, pair⟩

private def number (arg : Json) (n : Nat) : Bool :=
  let limbs : Array Nat := if n == 0 then #[] else #[n]
  arg == Json.mkObj [("Value", .arr #[toJson n, toJson limbs])]

private def argument (defs : Defs) (r : Roles) (arg : Json) (role : String) :
    Except String Bool := do
  if role == "0" then return number arg 0
  if role == "1" then return number arg 1
  let id ← ty arg
  match role with
  | "rc" => return id == r.rc
  | "u128" => return id == r.limb
  | "u256" => return id == r.wide
  | "unit" => return id == r.unit
  | "bool" => return id == r.flag
  | "pair" => return id == r.pair
  | "nz" =>
    let #[a] ← arguments defs id "NonZero" | return false
    return (← ty a) == r.limb
  | "zero" =>
    let #[a, n] ← arguments defs id "Const" | return false
    return (← ty a) == r.limb && number n 0
  | _ => return false

private def binding (p : Program) (pc : Nat) : Except String Nat := do
  let inv ← (← SierraInline.get p.raw pc).getObjVal? "Invocation"
  identifier (← inv.getObjVal? "libfunc_id")

private def matchSource (p : Program) (defs lib : Defs) (f : Fn) : Except String IdMap := do
  let r ← roles defs f
  unless f.stop == f.start + MulBodies.original.size do throw "sierra-narrow: wrong body size"
  let mut ops : IdMap := {}
  for (i, name, required) in MulBodies.bindings do
    let id ← binding p (f.start + i)
    let args ← arguments lib id name
    unless args.size == required.length do throw s!"sierra-narrow: wrong arity for {name}"
    for arg in args, role in required do
      unless ← argument defs r arg role do throw s!"sierra-narrow: expected {role} in {name}"
    ops := ops.insert i id
  for (slot, inputs, branches) in MulBodies.original, i in [:MulBodies.original.size] do
    let pc := f.start + i
    let row ← SierraInline.get p.rows pc
    unless row.args == inputs && row.edges.size == branches.size &&
      row.op.isNone == branches.isEmpty do throw s!"sierra-narrow: original row {pc} differs"
    if !branches.isEmpty then
      unless ops[slot]? == some (← binding p pc) do throw s!"sierra-narrow: wrong operator at {pc}"
    for e in row.edges, (label, outputs) in branches do
      let dest := if label == 0 then none else some (f.start + label)
      unless e.target == dest && e.results == outputs do
        throw s!"sierra-narrow: wrong branch at {pc}"
  return ops

private def ident (n : Nat) : Json := Json.mkObj [("id", toJson n), ("debug_name", .null)]

private def ids (xs : Array Nat) : Json := .arr (xs.map ident)

private def emit (start : Nat) (ops : IdMap) (step : MulBodies.Step) : Except String Json := do
  let (slot, inputs, branches) := step
  if branches.isEmpty then return Json.mkObj [("Return", ids inputs)]
  let some id := ops[slot]? | throw "sierra-narrow: unknown template binding"
  let edges := branches.map fun (label, outputs) =>
    let dest := if label == 0 then Json.str "Fallthrough"
      else Json.mkObj [("Statement", toJson (start + label))]
    Json.mkObj [("target", dest), ("results", ids outputs)]
  return Json.mkObj [("Invocation", Json.mkObj [("libfunc_id", ident id), ("args", ids inputs),
    ("branches", .arr edges)])]

private def helperFn (f : Fn) (n base : Nat) : Json :=
  let sig := Json.mkObj [("param_types", ids f.types), ("ret_types", ids f.returns)]
  let ps := (f.params.zip f.types).map fun (v, t) => Json.mkObj [("id", ident v), ("ty", ident t)]
  Json.mkObj [("id", ident n), ("entry_point", toJson base), ("signature", sig), ("params", .arr ps)]

private def callDecl (lib fn : Nat) : Json :=
  let t := Json.mkObj [("UserFunc", ident fn)]
  let op := Json.mkObj [("generic_id", .str "function_call"), ("generic_args", .arr #[t])]
  Json.mkObj [("id", ident lib), ("long_id", op)]

private def choose (facts : Bool × Bool × Bool) : Except String (String × Array MulBodies.Step) :=
  match facts with
  | (true, true, _) => .ok ("both", MulBodies.both)
  | (true, false, _) => .ok ("left", MulBodies.left)
  | (false, true, _) => .ok ("right", MulBodies.right)
  | (false, false, true) => .ok ("square", MulBodies.square)
  | _ => .error "sierra-narrow: no sufficient width or equality fact"

/-- Check each specialization against the unmodified call and require exactly
the canonical appended bodies. Unmentioned rows stay byte-for-byte identical
as parsed JSON. Numeric IDs must be fresh even for sparse input tables. -/
def check (old new cert : Json) : Except String String := do
  fields cert ["format", "sites"]
  unless (← cert.getObjVal? "format") == .str "hc-narrow/v1" do throw "sierra-narrow: format"
  let sites ← array cert "sites"
  unless !sites.isEmpty do throw "sierra-narrow: empty witness"
  let p ← parse old
  let facts ← SierraWidths.analyze old
  let defs ← definitions (← array old "type_declarations")
  let mut calls ← array old "libfunc_declarations"
  let lib ← definitions calls
  let mut fs ← array old "funcs"
  let mut stmts := p.raw
  let mut topFn := p.funcs.toList.foldl (fun m e => max m e.1) 0
  let mut topLib := lib.toList.foldl (fun m e => max m e.1) 0
  let mut pairs : Std.HashMap (Nat × String) (Nat × Nat) := {}
  let mut next := 0
  for site in sites do
    fields site ["call", "callee", "helper", "kind"]
    let pc ← nat site "call"
    unless pc ≥ next do throw "sierra-narrow: repeated or unsorted sites"
    next := pc + 1
    let some flags := facts[pc]? | throw s!"sierra-narrow: no call facts at {pc}"
    let (kind, body) ← choose flags
    let row ← SierraInline.get p.rows pc
    let some target := row.op.bind (·.call) | throw "sierra-narrow: expected a call"
    let _ ← fallthrough row
    unless (← nat site "callee") == target && (← site.getObjVal? "kind") == .str kind do
      throw "sierra-narrow: wrong callee or variant"
    let some f := p.funcs[target]? | throw "sierra-narrow: unknown function"
    if !pairs.contains (target, kind) then
      let ops ← matchSource p defs lib f
      topFn := topFn + 1
      topLib := topLib + 1
      unless topFn < 2 ^ 64 && topLib < 2 ^ 64 do throw "sierra-narrow: exhausted ids"
      fs := fs.push (helperFn f topFn stmts.size)
      calls := calls.push (callDecl topLib topFn)
      let start := stmts.size
      for step in body do stmts := stmts.push (← emit start ops step)
      pairs := pairs.insert (target, kind) (topFn, topLib)
    let some (helper, op) := pairs[(target, kind)]? | throw "sierra-narrow: missing helper"
    unless (← nat site "helper") == helper do throw "sierra-narrow: helper differs"
    let original ← SierraInline.get p.raw pc
    let inv ← original.getObjVal? "Invocation"
    let revised ← replace inv "libfunc_id" (ident op)
    stmts := stmts.setIfInBounds pc (← replace original "Invocation" revised)
  let v ← replace old "funcs" (.arr fs)
  let v ← replace v "libfunc_declarations" (.arr calls)
  unless new == (← replace v "statements" (.arr stmts)) do
    throw "sierra-narrow: changed output, signature or helper body"
  return s!"accepted: sierra-narrow, {sites.size} calls, {pairs.size} internal helpers"

end HairyCairoChecker.Opt.SierraNarrow
