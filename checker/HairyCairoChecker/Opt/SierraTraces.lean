import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Structural check of a Sierra trace layout

The certificate names one original statement for each output row. Rebuild every
retained row from the source, including its exact variable identities, and check
the implicit successor of every fallthrough. A missing row must be a transparent
jump with no incoming explicit edge. The check covers all statements, including
unreachable ones, without executing Sierra.

Both inputs use the bare version 1 format. Source statement annotations would
need their own relocation and are rejected. Identifier debug names are preserved.
This mode permits repricing. It does not certify unchanged gas balances, identical
panic thresholds, source typing, or the subsequent lowering to CASM.
-/

namespace HairyCairoChecker.Opt.SierraTraces

open Lean (Json toJson)

private abbrev Image := Std.HashMap Nat Nat
private abbrev Declarations := Std.HashMap Nat Bool

private def fields (j : Json) (required : List String) (optional : List String := []) :
    Except String Unit := do
  let obj ← j.getObj?
  unless required.all (fun k => (obj.get? k).isSome) &&
      obj.all (fun k _ => required.contains k || optional.contains k) do
    throw s!"sierra-traces: unexpected object shape, expected {required}"

private def array (j : Json) (key : String) : Except String (Array Json) := do
  (← j.getObjVal? key).getArr?

private def replace (j : Json) (key : String) (value : Json) : Except String Json := do
  let obj ← j.getObj?
  return .obj (obj.insert key value)

private def identifier (j : Json) : Except String Nat := do
  fields j ["id"] ["debug_name"]
  let n ← (← j.getObjVal? "id").getNat?
  unless n < 2 ^ 64 do throw "sierra-traces: identifier exceeds u64"
  let name := j.getObjValD "debug_name"
  unless name == .null || name.getStr?.isOk do
    throw "sierra-traces: invalid identifier debug name"
  return n

private def checkVariables (xs : Array Json) : Except String Unit := do
  for x in xs do
    let _ ← identifier x

private structure Program where
  types : Array Json
  libfuncs : Array Json
  rows : Array Json
  funcs : Array Json

private def program (j : Json) : Except String Program := do
  fields j ["version", "type_declarations", "libfunc_declarations", "statements", "funcs"]
  unless (← (← j.getObjVal? "version").getNat?) == 1 do
    throw "sierra-traces: expected a bare version 1 Sierra program"
  return ⟨← array j "type_declarations", ← array j "libfunc_declarations",
    ← array j "statements", ← array j "funcs"⟩

private def longId (decl : Json) : Except String (String × Array Json) := do
  let long ← decl.getObjVal? "long_id"
  fields long ["generic_id", "generic_args"]
  let name ← (← long.getObjVal? "generic_id").getStr?
  if name.isEmpty then throw "sierra-traces: empty generic id"
  return (name, ← array long "generic_args")

-- Only the exact declaration jump<> may authorize removing an invocation.
-- Duplicate numeric IDs would make this decision ambiguous.
private def declarations (src dst : Program) : Except String Declarations := do
  unless src.types == dst.types && src.libfuncs == dst.libfuncs do
    throw "sierra-traces: changed type or libfunc declarations"
  let mut types : Std.HashSet Nat := {}
  for decl in src.types do
    fields decl ["id", "long_id"] ["declared_type_info"]
    let id ← identifier (← decl.getObjVal? "id")
    if types.contains id then throw s!"sierra-traces: duplicate type {id}"
    types := types.insert id
    let _ ← longId decl
    let info := decl.getObjValD "declared_type_info"
    unless info == .null do
      let flags := ["storable", "droppable", "duplicatable", "zero_sized"]
      fields info flags
      for key in flags do
        let _ ← (← info.getObjVal? key).getBool?
  let mut decls : Declarations := {}
  for decl in src.libfuncs do
    fields decl ["id", "long_id"]
    let id ← identifier (← decl.getObjVal? "id")
    if decls.contains id then throw s!"sierra-traces: duplicate libfunc {id}"
    let (name, args) ← longId decl
    if name.contains "gas" then
      unless ["withdraw_gas", "withdraw_gas_all", "redeposit_gas"].contains name &&
          args.isEmpty do
        throw s!"sierra-traces: unsupported gas observation or operation {name}"
    decls := decls.insert id (name == "jump" && args.isEmpty)
  return decls

-- A total injection from output rows to input rows. Store its inverse so
-- both explicit labels and fallthroughs can be checked in source order.
private def imageOf (cert : Json) (srcSize dstSize : Nat) : Except String Image := do
  fields cert ["format", "order"]
  unless (← cert.getObjVal? "format") == .str "hc-cert/sierra-traces/v1" do
    throw "sierra-traces: unsupported certificate format"
  let order ← array cert "order"
  unless order.size == dstSize && dstSize ≤ srcSize do
    throw "sierra-traces: order length or statement count mismatch"
  let mut image : Image := {}
  for item in order do
    let i ← item.getNat?
    if i ≥ srcSize || image.contains i then
      throw s!"sierra-traces: duplicate or out-of-range source row {i}"
    image := image.insert i image.size
  return image

private def signature (f : Json) : Except String Unit := do
  let sig ← f.getObjVal? "signature"
  fields sig ["param_types", "ret_types"]
  checkVariables (← array sig "ret_types")
  let tys ← array sig "param_types"
  let params ← array f "params"
  unless tys.size == params.size do throw "sierra-traces: parameter count mismatch"
  let mut seen : Std.HashSet Nat := {}
  for p in params, ty in tys do
    fields p ["id", "ty"]
    let id ← identifier (← p.getObjVal? "id")
    if seen.contains id then throw "sierra-traces: duplicate parameter"
    seen := seen.insert id
    unless (← identifier (← p.getObjVal? "ty")) == (← identifier ty) do
      throw "sierra-traces: parameter and signature type disagree"

-- Both partitions start at zero. The extra end pair makes each interval
-- half-open and also handles the last function without a special case.
private def boundaries (src dst : Program) (image : Image) :
    Except String (Array (Nat × Nat)) := do
  unless !src.funcs.isEmpty && src.funcs.size == dst.funcs.size do
    throw "sierra-traces: missing or changed functions"
  let mut seen : Std.HashSet Nat := {}
  let mut bounds : Array (Nat × Nat) := #[]
  let mut lastSrc := 0
  let mut lastDst := 0
  for f in src.funcs, g in dst.funcs do
    fields f ["id", "signature", "params", "entry_point"]
    let id ← identifier (← f.getObjVal? "id")
    if seen.contains id then throw s!"sierra-traces: duplicate function {id}"
    seen := seen.insert id
    signature f
    let i ← (← f.getObjVal? "entry_point").getNat?
    let some j := image[i]? | throw s!"sierra-traces: missing entry {i}"
    if bounds.isEmpty then
      unless i == 0 && j == 0 do throw "sierra-traces: first function must start at zero"
    else
      unless lastSrc < i && lastDst < j do
        throw "sierra-traces: function entry order changed"
    unless g == (← replace f "entry_point" (toJson j)) do
      throw s!"sierra-traces: function {id} or its relocated entry differs"
    bounds := bounds.push (i, j)
    lastSrc := i
    lastDst := j
  return bounds.push (src.rows.size, dst.rows.size)

private structure Row where
  json : Json
  falls : Bool
  -- New index of the explicit target of a removable jump, if any.
  bypass : Option Nat

-- This runs even on omitted rows. Requiring an image for every explicit
-- target proves that none of the omissions carries an incoming label.
private def relocate (decls : Declarations) (image : Image) (start stop i : Nat) (row : Json) :
    Except String Row := do
  if let .ok vals := row.getObjVal? "Return" then
    fields row ["Return"]
    checkVariables (← vals.getArr?)
    return ⟨row, false, none⟩
  fields row ["Invocation"]
  let inv ← row.getObjVal? "Invocation"
  fields inv ["libfunc_id", "args", "branches"]
  let id ← identifier (← inv.getObjVal? "libfunc_id")
  let some isJump := decls[id]? | throw s!"sierra-traces: undeclared libfunc at {i}"
  let args ← array inv "args"
  checkVariables args
  let branches ← array inv "branches"
  let mut moved : Array Json := #[]
  let mut falls := false
  let mut bypass : Option Nat := none
  for branch in branches do
    fields branch ["target", "results"]
    let results ← array branch "results"
    checkVariables results
    let target ← branch.getObjVal? "target"
    if target == .str "Fallthrough" then
      if falls then throw s!"sierra-traces: multiple fallthroughs at {i}"
      falls := true
      moved := moved.push branch
    else
      fields target ["Statement"]
      let j ← (← target.getObjVal? "Statement").getNat?
      unless start ≤ j && j < stop do
        throw s!"sierra-traces: branch from {i} outside its function"
      let some k := image[j]? | throw s!"sierra-traces: removed explicit target {j}"
      let label := Json.mkObj [("Statement", toJson k)]
      moved := moved.push (← replace branch "target" label)
      if isJump && args.isEmpty && branches.size == 1 && results.isEmpty then
        bypass := some k
  let expected ← replace inv "branches" (.arr moved)
  return ⟨Json.mkObj [("Invocation", expected)], falls, bypass⟩

-- A pending fallthrough must be satisfied by this row, or by the
-- destination of this row if it is a single eligible jump. Clearing the
-- pending edge after a cut forbids consecutive deletions.
private def checkFunction (src dst : Program) (decls : Declarations) (image : Image)
    (start stop first limit : Nat) : Except String Unit := do
  let mut pending : Option Nat := none
  for i in [start:stop] do
    let some row := src.rows[i]? | throw "sierra-traces: source row out of range"
    let expected ← relocate decls image start stop i row
    match image[i]? with
    | some j =>
      unless first ≤ j && j < limit do
        throw s!"sierra-traces: row {i} moved across a function boundary"
      if let some next := pending then
        unless next == j do throw s!"sierra-traces: changed fallthrough into row {i}"
      unless dst.rows[j]? == some expected.json do
        throw s!"sierra-traces: rewritten statement {i} differs at {j}"
      pending := if expected.falls then some (j+1) else none
    | none =>
      let some next := pending | throw s!"sierra-traces: no fallthrough into omitted row {i}"
      let some target := expected.bypass | throw s!"sierra-traces: row {i} is not a plain jump"
      unless next == target do throw s!"sierra-traces: jump {i} does not lead to the next row"
      pending := none
  if pending.isSome then throw s!"sierra-traces: fallthrough out of function at {stop}"

/-- Check the exact statement permutation, allowed jump deletions, explicit
branches and implicit successors. The resulting program needs its own gas computation. -/
def check (old new cert : Json) : Except String String := do
  let src ← program old
  let dst ← program new
  let image ← imageOf cert src.rows.size dst.rows.size
  let decls ← declarations src dst
  let bounds ← boundaries src dst image
  for i in [:src.funcs.size] do
    let some (start, first) := bounds[i]? | throw "sierra-traces: missing function start"
    let some (stop, limit) := bounds[i+1]? | throw "sierra-traces: missing function end"
    checkFunction src dst decls image start stop first limit
  return s!"accepted: sierra-traces, {src.funcs.size} functions, {dst.rows.size} retained, " ++
    s!"{src.rows.size - dst.rows.size} jumps removed, structural check only, " ++
    "gas balances and panic thresholds may change"

end HairyCairoChecker.Opt.SierraTraces
