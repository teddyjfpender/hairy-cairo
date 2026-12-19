import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Structural validation of repriced Sierra inlining

All original functions remain callable. Reconstruct the replacement at
each certified source index using the unique direct callee's actual rows,
the call argument and result bindings, and freshly numbered temporaries.
Only a contiguous suffix of identity stores into those arguments may be
elided. Other instructions, including all side effects, are retained.

This checks a transformation of an upstream Sierra program. It does not
check source typing, new gas prices, or the subsequent CASM lowering.
-/

namespace HairyCairoChecker.Opt.SierraInline

open Lean (Json toJson)

/-- Set of numeric identifiers. -/
abbrev IdSet := Std.HashSet Nat
/-- Map between numeric identifiers or statement positions. -/
abbrev IdMap := Std.HashMap Nat Nat

/-- Check an array lookup from a source or certificate index. -/
def get {α : Type} (xs : Array α) (i : Nat) : Except String α := do
  let some x := xs[i]? | throw s!"sierra-inline: invalid index {i}"
  return x

/-- Reject unknown or missing fields on a JSON object. -/
def fields (j : Json) (required : List String) (optional : List String := []) :
    Except String Unit := do
  let obj ← j.getObj?
  unless required.all (fun k => (obj.get? k).isSome) &&
      obj.all (fun k _ => required.contains k || optional.contains k) do
    throw s!"sierra-inline: unexpected object shape, expected {required}"

/-- Read an array field. -/
def array (j : Json) (key : String) : Except String (Array Json) := do
  (← j.getObjVal? key).getArr?

/-- Preserve every other field in the original JSON object. -/
def replace (j : Json) (key : String) (value : Json) : Except String Json := do
  return .obj ((← j.getObj?).insert key value)

/-- Read a nonnegative JSON integer field. -/
def nat (j : Json) (key : String) : Except String Nat := do
  (← j.getObjVal? key).getNat?

/-- A numeric Sierra identifier with an optional debug name. -/
def identifier (j : Json) : Except String Nat := do
  fields j ["id"] ["debug_name"]
  let n ← nat j "id"
  let name := j.getObjValD "debug_name"
  unless n < 2 ^ 64 && (name == .null || name.getStr?.isOk) do
    throw "sierra-inline: malformed identifier"
  return n

/-- Require a bare version 1 program without statement debug annotations. -/
def header (j : Json) : Except String Unit := do
  fields j ["version", "type_declarations", "libfunc_declarations", "statements", "funcs"]
  unless (← nat j "version") == 1 do throw "sierra-inline: expected bare version 1 Sierra"

/-- Source-derived libfunc classification. -/
structure Decl where
  /-- Generic libfunc name. -/
  name : String
  /-- Exact function_call target. -/
  call : Option Nat := none
  /-- Exact store_temp type. -/
  store : Option Nat := none
  /-- Exact dup type. -/
  dup : Option Nat := none

private abbrev Libfuncs := Std.HashMap Nat Decl

-- A hidden function or libfunc reference would invalidate the call census.
private def declaration (j : Json) (isType : Bool) : Except String Decl := do
  let long ← j.getObjVal? "long_id"
  fields long ["generic_id", "generic_args"]
  let name ← (← long.getObjVal? "generic_id").getStr?
  let args ← array long "generic_args"
  if name.isEmpty then throw "sierra-inline: missing generic name"
  if !isType && name == "function_call" then
    let #[arg] := args | throw "sierra-inline: malformed function_call"
    fields arg ["UserFunc"]
    return { name, call := some (← identifier (← arg.getObjVal? "UserFunc")) }
  for arg in args do
    if (arg.getObjVal? "UserFunc").isOk || (arg.getObjVal? "Libfunc").isOk then
      throw "sierra-inline: indirect or non-call function reference"
  if !isType && name.contains "gas" then
    unless ["withdraw_gas", "withdraw_gas_all", "redeposit_gas"].contains name &&
        args.isEmpty do throw s!"sierra-inline: unsupported gas observation {name}"
  if !isType && (name == "store_temp" || name == "dup") then
    let #[arg] := args | throw s!"sierra-inline: malformed {name}"
    fields arg ["Type"]
    let ty ← identifier (← arg.getObjVal? "Type")
    if name == "dup" then return { name, dup := some ty }
    return { name, store := some ty }
  return { name }

private def declarations (j : Json) : Except String Libfuncs := do
  let mut types : IdSet := {}
  for d in ← array j "type_declarations" do
    fields d ["id", "long_id"] ["declared_type_info"]
    let id ← identifier (← d.getObjVal? "id")
    if types.contains id then throw "sierra-inline: duplicate type id"
    types := types.insert id
    let _ ← declaration d true
  let mut libfuncs : Libfuncs := {}
  for d in ← array j "libfunc_declarations" do
    fields d ["id", "long_id"]
    let id ← identifier (← d.getObjVal? "id")
    if libfuncs.contains id then throw "sierra-inline: duplicate libfunc id"
    libfuncs := libfuncs.insert id (← declaration d false)
  return libfuncs

/-- A function and its half-open interval in the source stream. -/
structure Fn where
  /-- First original statement. -/
  start : Nat
  /-- First statement after the function. -/
  stop : Nat
  /-- Parameter variables, in order. -/
  params : Array Nat
  /-- Parameter type IDs. -/
  types : Array Nat
  /-- Result type IDs. -/
  returns : Array Nat

/-- An invocation branch. -/
structure Edge where
  /-- Explicit target, or none for fallthrough. -/
  target : Option Nat
  /-- Result variable IDs. -/
  results : Array Nat

/-- The data needed for checking a single statement. -/
structure Row where
  /-- Function ID of this statement. -/
  owner : Nat
  /-- Invocation declaration, or none for a return. -/
  op : Option Decl
  /-- Input or return variable IDs. -/
  args : Array Nat
  /-- Branch targets and result binders. -/
  edges : Array Edge

/-- Information reconstructed from all source declarations and statements. -/
structure Program where
  /-- Original statement JSON. -/
  raw : Array Json
  /-- Parsed statements. -/
  rows : Array Row
  /-- Declarations by function ID. -/
  funcs : Std.HashMap Nat Fn
  /-- Original statement indices targeted by explicit branches. -/
  incoming : IdSet
  /-- Callees by caller ID. -/
  calls : Std.HashMap Nat (List Nat)
  /-- Invocation counts by callee ID. -/
  uses : IdMap
  /-- First globally fresh variable number. -/
  fresh : Nat

private def readFunction (f : Json) (start stop : Nat) : Except String Fn := do
  fields f ["id", "params", "signature", "entry_point"]
  let sig ← f.getObjVal? "signature"
  fields sig ["param_types", "ret_types"]
  let types ← (← array sig "param_types").mapM identifier
  let returns ← (← array sig "ret_types").mapM identifier
  let params ← array f "params"
  unless params.size == types.size do throw "sierra-inline: signature arity mismatch"
  let mut ids : Array Nat := #[]
  let mut seen : IdSet := {}
  for p in params, ty in types do
    fields p ["id", "ty"]
    let id ← identifier (← p.getObjVal? "id")
    unless !seen.contains id && ty == (← identifier (← p.getObjVal? "ty")) do
      throw "sierra-inline: invalid function parameter"
    seen := seen.insert id
    ids := ids.push id
  return ⟨start, stop, ids, types, returns⟩

private def statement (libfuncs : Libfuncs) (owner : Nat) (j : Json) : Except String Row := do
  if let .ok ret := j.getObjVal? "Return" then
    fields j ["Return"]
    return ⟨owner, none, ← (← ret.getArr?).mapM identifier, #[]⟩
  fields j ["Invocation"]
  let inv ← j.getObjVal? "Invocation"
  fields inv ["libfunc_id", "args", "branches"]
  let id ← identifier (← inv.getObjVal? "libfunc_id")
  let some op := libfuncs[id]? | throw s!"sierra-inline: undeclared libfunc {id}"
  let args ← (← array inv "args").mapM identifier
  let mut edges : Array Edge := #[]
  let mut falls := false
  for branch in ← array inv "branches" do
    fields branch ["target", "results"]
    let results ← (← array branch "results").mapM identifier
    let target ← branch.getObjVal? "target"
    if target == .str "Fallthrough" then
      if falls then throw "sierra-inline: repeated fallthrough"
      falls := true
      edges := edges.push ⟨none, results⟩
    else
      fields target ["Statement"]
      edges := edges.push ⟨some (← nat target "Statement"), results⟩
  return ⟨owner, some op, args, edges⟩

-- Summarize every row, including unreachable code. A call in a different
-- function or a target on a discarded store cannot hide outside the sites.
/-- Build the call graph and statement ownership table from the original rows. -/
def parse (j : Json) : Except String Program := do
  header j
  let libfuncs ← declarations j
  let raw ← array j "statements"
  let fs ← array j "funcs"
  if fs.isEmpty then throw "sierra-inline: missing functions"
  let mut rows : Array Row := #[]
  let mut funcs : Std.HashMap Nat Fn := {}
  let mut incoming : IdSet := {}
  let mut calls : Std.HashMap Nat (List Nat) := {}
  let mut uses : IdMap := {}
  let mut fresh := 1
  for index in [:fs.size] do
    let f ← get fs index
    let id ← identifier (← f.getObjVal? "id")
    if funcs.contains id then throw s!"sierra-inline: duplicate function {id}"
    let start ← nat f "entry_point"
    let stop ← match fs[index+1]? with
      | some next => nat next "entry_point"
      | none => pure raw.size
    unless start == rows.size && start < stop && stop ≤ raw.size do
      throw "sierra-inline: functions must partition statements in entry order"
    let fn ← readFunction f start stop
    funcs := funcs.insert id fn
    for v in fn.params do fresh := max fresh (v+1)
    for i in [start:stop] do
      let row ← statement libfuncs id (← get raw i)
      for v in row.args do fresh := max fresh (v+1)
      for edge in row.edges do
        for v in edge.results do fresh := max fresh (v+1)
        if let some dest := edge.target then
          unless start ≤ dest && dest < stop do throw "sierra-inline: branch crosses function"
          incoming := incoming.insert dest
        else
          unless i+1 < stop do throw "sierra-inline: fallthrough crosses function"
      if let some op := row.op then
        if let some target := op.call then
          calls := calls.insert id (target :: calls[id]?.getD [])
          uses := uses.insert target (uses[target]?.getD 0 + 1)
      else
        unless row.args.size == fn.returns.size do throw "sierra-inline: bad return arity"
      rows := rows.push row
  for (_, op) in libfuncs.toList do
    if let some id := op.call then
      unless funcs.contains id do throw s!"sierra-inline: missing callee {id}"
  return ⟨raw, rows, funcs, incoming, calls, uses, fresh⟩

/-- Is there a nonempty path of calls back to this function? -/
def hasCycle (p : Program) (root : Nat) : Bool := Id.run do
  let mut seen : IdSet := {}
  seen := seen.insert root
  let mut pending := [root]
  for _ in [:p.funcs.size] do
    let current :: tail := pending | break
    pending := tail
    for called in p.calls[current]?.getD [] do
      if called == root then return true
      if !seen.contains called then
        seen := seen.insert called
        pending := called :: pending
  return !pending.isEmpty

/-- The results on an invocation with a single, implicit successor. -/
def fallthrough (row : Row) : Except String (Array Nat) := do
  let #[⟨none, out⟩] := row.edges | throw "sierra-inline: expected exactly one fallthrough"
  return out

/-- Recognize a typed single-fallthrough store. Return type ID, input variable and output variable. -/
def tempStore? (row : Row) : Option (Nat × Nat × Nat) := do
  let op ← row.op
  let ty ← op.store
  let #[arg] := row.args | none
  let #[⟨none, #[out]⟩] := row.edges | none
  return (ty, arg, out)

/-- Recognize a typed temporary store preserving its variable. Return the type and variable IDs. -/
def identityStore? (row : Row) : Option (Nat × Nat) := do
  let (ty, arg, out) ← tempStore? row
  guard (arg == out)
  return (ty, arg)

/-- Operations excluded from a straight-line inline body. -/
def forbidden (name : String) : Bool :=
  name.contains "gas" || name.contains "syscall" ||
  ["alloc_local", "store_local", "finalize_locals", "enable_ap_tracking", "disable_ap_tracking",
   "revoke_ap_tracking", "branch_align", "get_builtin_costs", "local_into_box", "cheatcode",
   "print", "debug_print"].contains name

private structure Copy where
  start : Nat
  stop : Nat
  names : IdMap

-- All inputs must already be bound and linear. A producer may rebind
-- a consumed variable, but cannot overwrite a still-live binding.
private def body (p : Program) (f : Fn) (args results : Array Nat) (fresh : Nat) :
    Except String (Copy × Nat) := do
  unless f.start + 1 < f.stop && args.size == f.params.size && results.size == f.returns.size do
    throw "sierra-inline: empty helper or argument/result arity mismatch"
  let exit ← get p.rows (f.stop-1)
  if exit.op.isSome then throw "sierra-inline: expected a final return"
  let mut live : IdSet := {}
  for v in f.params do live := live.insert v
  let mut locals := live
  for i in [f.start:f.stop-1] do
    let row ← get p.rows i
    let some op := row.op | throw "sierra-inline: early return in helper"
    if forbidden op.name then throw s!"sierra-inline: cannot clone {op.name}"
    let out ← fallthrough row
    for v in row.args do
      unless live.contains v do throw s!"sierra-inline: missing live argument at {i}"
      live := live.erase v
    for v in out do
      if live.contains v then throw s!"sierra-inline: overwriting a live value at {i}"
      live := live.insert v
      locals := locals.insert v
  for v in exit.args do
    unless live.contains v do throw "sierra-inline: missing return value"
    live := live.erase v
  unless live.isEmpty do throw "sierra-inline: live variables escape the callee"
  let mut names : IdMap := {}
  let mut used : IdSet := {}
  for v in (f.params ++ exit.args), w in (args ++ results) do
    if names.contains v || used.contains w then throw "sierra-inline: aliased call boundary"
    names := names.insert v w
    used := used.insert w
  let mut next := fresh
  for v in locals.toList.mergeSort (fun x y => decide (x < y)) do
    unless names.contains v do
      unless next < 2 ^ 64 do throw "sierra-inline: exhausted variable identifiers"
      names := names.insert v next
      next := next + 1
  return (⟨f.start, f.stop-1, names⟩, next)

-- The omitted stores must form a contiguous suffix immediately before
-- the call. They write the very same variable and its declared type.
private def stores (p : Program) (call : Nat) (row : Row) (f : Fn) (cuts : Array Nat) :
    Except String Unit := do
  let some caller := p.funcs[row.owner]? | throw "sierra-inline: missing caller"
  unless cuts.size ≤ call do throw "sierra-inline: invalid store count"
  let mut types : IdMap := {}
  for id in row.args, ty in f.types do types := types.insert id ty
  let mut seen : IdSet := {}
  let mut next := call - cuts.size
  for idx in cuts do
    unless idx == next && caller.start < idx && !p.incoming.contains idx do
      throw "sierra-inline: store is labelled, an entry, or not in the call suffix"
    let some (ty, arg) := identityStore? (← get p.rows idx)
      | throw "sierra-inline: can only erase an identity store_temp"
    unless types[arg]? == some ty && !seen.contains arg do
      throw "sierra-inline: store must preserve a distinct typed call argument"
    seen := seen.insert arg
    next := next + 1

private structure Plan where
  copies : Std.HashMap Nat Copy
  removed : IdSet

private def plan (p : Program) (cert : Json) : Except String Plan := do
  fields cert ["format", "sites"]
  unless (← cert.getObjVal? "format") == .str "hc-inline/v1" do
    throw "sierra-inline: unsupported certificate format"
  let mut copies : Std.HashMap Nat Copy := {}
  let mut removed : IdSet := {}
  let mut callees : IdSet := {}
  let mut callers : IdSet := {}
  let mut fresh := p.fresh
  let mut lower := 0
  for site in ← array cert "sites" do
    fields site ["call", "callee", "removed_stores"]
    let call ← nat site "call"
    let id ← nat site "callee"
    let cuts ← (← array site "removed_stores").mapM Json.getNat?
    unless lower + cuts.size ≤ call && !p.incoming.contains call do
      throw "sierra-inline: overlapping, unordered, or explicitly targeted call"
    let row ← get p.rows call
    let some op := row.op | throw "sierra-inline: site is a return"
    unless op.call == some id && p.uses[id]? == some 1 do
      throw "sierra-inline: site must be the unique direct call of this callee"
    if callees.contains row.owner || callers.contains id || hasCycle p id then
      throw "sierra-inline: nested or recursive inline site"
    let some f := p.funcs[id]? | throw "sierra-inline: unknown callee"
    let results ← fallthrough row
    let (copy, next) ← body p f row.args results fresh
    stores p call row f cuts
    for idx in cuts do removed := removed.insert idx
    copies := copies.insert call copy
    callers := callers.insert row.owner
    callees := callees.insert id
    fresh := next
    lower := call + 1
  return ⟨copies, removed⟩

-- Every retained source statement has an image, including the first
-- instruction of a replacement at an old call entry. Erased stores do not.
private def positions (p : Program) (layout : Plan) (size : Nat) : Except String IdMap := do
  let mut image : IdMap := {}
  let mut pos := 0
  for i in [:p.rows.size] do
    unless layout.removed.contains i do
      image := image.insert i pos
      if let some block := layout.copies[i]? then
        pos := pos + (block.stop - block.start)
      else
        pos := pos + 1
  unless pos == size do throw "sierra-inline: wrong output statement count"
  return image

/-- Rename just the numeric part of each variable, preserving its debug name. -/
def renameVars (xs : Array Json) (names : IdMap) : Except String Json := do
  let mut renamed : Array Json := #[]
  for v in xs do
    let id ← identifier v
    let some n := names[id]? | throw "sierra-inline: unmapped variable"
    renamed := renamed.push (← replace v "id" (toJson n))
  return .arr renamed

-- The source body was checked to consist solely of single-fallthrough
-- invocations. Keep every field except the numeric variable identifiers.
private def cloneRow (row : Json) (names : IdMap) : Except String Json := do
  let inv ← row.getObjVal? "Invocation"
  let args ← renameVars (← array inv "args") names
  let #[edge] ← array inv "branches" | throw "sierra-inline: branching cloned statement"
  let results ← renameVars (← array edge "results") names
  let branch ← replace edge "results" results
  let renamed ← replace inv "args" args
  replace row "Invocation" (← replace renamed "branches" (.arr #[branch]))

/-- Relocate only explicit statement labels, requiring an image for each. -/
def relocate (row : Json) (image : IdMap) : Except String Json := do
  let .ok inv := row.getObjVal? "Invocation" | return row
  let mut moved : Array Json := #[]
  for branch in ← array inv "branches" do
    let t ← branch.getObjVal? "target"
    if t == .str "Fallthrough" then
      moved := moved.push branch
    else
      let dest ← nat t "Statement"
      let some pos := image[dest]? | throw "sierra-inline: branch to missing row"
      let target ← replace t "Statement" (toJson pos)
      moved := moved.push (← replace branch "target" target)
  replace row "Invocation" (← replace inv "branches" (.arr moved))

private def checkRows (p : Program) (layout : Plan) (image : IdMap) (output : Array Json) :
    Except String Unit := do
  for i in [:p.raw.size] do
    if let some pos := image[i]? then
      if let some block := layout.copies[i]? then
        for src in [block.start:block.stop] do
          let expected ← cloneRow (← get p.raw src) block.names
          unless output[pos + (src - block.start)]? == some expected do
            throw s!"sierra-inline: body or variable mapping differs at call {i}, source {src}"
      else
        let expected ← relocate (← get p.raw i) image
        unless output[pos]? == some expected do
          throw s!"sierra-inline: retained statement {i} changed"

/-- The function table is immutable except for relocated entry indices. -/
def checkFunctions (old new : Json) (image : IdMap) : Except String Unit := do
  let fs ← array old "funcs"
  let gs ← array new "funcs"
  unless fs.size == gs.size do throw "sierra-inline: function table length changed"
  for f in fs, g in gs do
    let entry ← nat f "entry_point"
    let some pos := image[entry]? | throw "sierra-inline: function entry removed"
    unless g == (← replace f "entry_point" (toJson pos)) do
      throw s!"sierra-inline: function or relocated entry differs at {entry}"

/-- Reconstruct every selected inline site and all surviving entries and
edges. The certificate provides no trusted variable, label or effect map. -/
def check (old new cert : Json) : Except String String := do
  header new
  for key in ["type_declarations", "libfunc_declarations"] do
    unless (← old.getObjVal? key) == (← new.getObjVal? key) do
      throw s!"sierra-inline: changed {key}"
  let p ← parse old
  let layout ← plan p cert
  let output ← array new "statements"
  let image ← positions p layout output.size
  checkFunctions old new image
  checkRows p layout image output
  return s!"accepted: sierra-inline, {layout.copies.size} sites, " ++
    s!"{layout.removed.size} argument stores removed, {p.funcs.size} functions retained, " ++
    "structural check only, gas balances and panic thresholds may change"

end HairyCairoChecker.Opt.SierraInline
