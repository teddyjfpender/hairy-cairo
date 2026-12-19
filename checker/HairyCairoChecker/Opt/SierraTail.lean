import HairyCairoChecker.Opt.SierraInline

/-! # Replay a metered tail call as a backedge

A parameter may remain FP-relative only if its value at the recursive
call is exactly the incoming parameter. Check freshness throughout the
whole body. Every other parameter is materialized once at entry and
rebound via the original argument store at the backedge. The backedge
targets the original gas withdrawal. There is no fuel exemption.
-/

namespace HairyCairoChecker.Opt.SierraTail

open Lean (Json toJson)
open HairyCairoChecker.Opt.SierraInline

private def jumpDecl (old : Json) (id : Nat) : Except String Unit := do
  for d in ← array old "libfunc_declarations" do
    if (← identifier (← d.getObjVal? "id")) == id then
      let spec ← d.getObjVal? "long_id"
      unless (← spec.getObjVal? "generic_id") == .str "jump" &&
          (← array spec "generic_args").isEmpty do throw "sierra-tail: wrong jump"
      return
  throw "sierra-tail: missing jump declaration"

private def jumpRow (id target : Nat) : Json :=
  let op := Json.mkObj [("id", toJson id), ("debug_name", .null)]
  let target := Json.mkObj [("Statement", toJson target)]
  let edge := Json.mkObj [("results", .arr #[]), ("target", target)]
  Json.mkObj [("Invocation", Json.mkObj [("libfunc_id", op),
    ("args", .arr #[]), ("branches", .arr #[edge])])]

private def update (items : Array Json) (x : Nat) : Except String Json := do
  let #[v] := items | throw "sierra-tail: expected one variable"
  return .arr #[← replace v "id" (toJson x)]

private def stores (raw : Json) (x : Nat) : Except String (Json × Json) := do
  let inv ← raw.getObjVal? "Invocation"
  let #[b] ← array inv "branches" | throw "sierra-tail: invalid store"
  let b ← replace b "results" (← update (← array b "results") x)
  let back ← replace inv "branches" (.arr #[b])
  let init ← replace back "args" (← update (← array back "args") x)
  return (← replace raw "Invocation" init, ← replace raw "Invocation" back)

private def survives (row : Row) (v : Nat) : Bool := Id.run do
  let some op := row.op | return false
  let #[⟨none, #[a,b]⟩] := row.edges | return false
  return op.dup.isSome && row.args == #[v] && a != b && (a == v || b == v)

private abbrev Changes := Std.HashMap Nat (Array Json)

private def plan (p : Program) (jump : Nat) (sites : Array Json) : Except String Changes := do
  let mut next := 0
  let mut edits : Changes := {}
  for site in sites do
    fields site ["entry", "call", "fixed"]
    let entry ← nat site "entry"
    let call ← nat site "call"
    let before ← SierraInline.get p.rows entry
    let some f := p.funcs[before.owner]? | throw "sierra-tail: missing function"
    let n := f.params.size
    unless entry ≥ next && entry == f.start && entry+2+n ≤ call && call+1 < f.stop do
      throw "sierra-tail: invalid site bounds"
    next := f.stop
    unless (before.op.map (·.name)) == some "disable_ap_tracking" &&
        before.args.isEmpty && (← fallthrough before).isEmpty do
      throw "sierra-tail: bad prologue"
    let header ← SierraInline.get p.rows (entry+1)
    unless (header.op.map (·.name)) == some "withdraw_gas" do
      throw "sierra-tail: missing gas withdrawal"
    let invoke ← SierraInline.get p.rows call
    let ret ← SierraInline.get p.rows (call+1)
    unless (invoke.op.bind (·.call)) == some before.owner && invoke.args.size == n &&
        ret.op.isNone && (← fallthrough invoke) == ret.args do
      throw "sierra-tail: call must be a self call returning all results directly"
    let mut init := #[← SierraInline.get p.raw entry]
    let mut fixed : IdSet := {}
    let mut args : IdSet := {}
    let mut expected : Array Nat := #[]
    for i in [:n] do
      let x ← SierraInline.get f.params i
      let y ← SierraInline.get invoke.args i
      unless !args.contains y do throw "sierra-tail: repeated argument"
      args := args.insert y
      let pc := call-n+i
      let row ← SierraInline.get p.rows pc
      unless identityStore? row == some (← SierraInline.get f.types i, y) do
        throw "sierra-tail: argument store does not match"
      if x == y then
        fixed := fixed.insert x
        expected := expected.push i
        edits := edits.insert pc #[]
      else
        unless !f.params.contains y do throw "sierra-tail: changing formal is a parameter"
        let (first, back) ← stores (← SierraInline.get p.raw pc) x
        init := init.push first
        edits := edits.insert pc #[back]
    unless !expected.isEmpty && (← site.getObjVal? "fixed") == toJson expected do
      throw "sierra-tail: wrong invariant positions"
    for pc in [entry:f.stop] do
      let r ← SierraInline.get p.rows pc
      if pc != call && (r.op.bind (·.call)) == some before.owner then
        throw "sierra-tail: multiple self calls"
      if call-n ≤ pc && pc ≤ call+1 && p.incoming.contains pc then
        throw "sierra-tail: labelled argument or return"
      for edge in r.edges do
        if let some dest := edge.target then
          unless pc < dest do throw "sierra-tail: preexisting backward edge"
        unless call-n ≤ pc && pc < call do
          for v in edge.results do
            if fixed.contains v && !survives r v then
              throw "sierra-tail: overwritten invariant"
    edits := ((edits.insert entry init).insert call #[jumpRow jump (entry+1)]).insert (call+1) #[]
  return edits

/-- Reconstruct the entire candidate in two passes, including each
explicit label, every retained row and all function entries. -/
def check (old new cert : Json) : Except String String := do
  header new
  fields cert ["format","sites","jump"]
  let sites ← array cert "sites"
  unless (← cert.getObjVal? "format") == .str "hc-tail/v1" && !sites.isEmpty do
    throw "sierra-tail: incompatible format or empty certificate"
  for key in ["type_declarations", "libfunc_declarations"] do
    unless (← old.getObjVal? key) == (← new.getObjVal? key) do throw s!"sierra-tail: changed {key}"
  let p ← parse old
  let jump ← nat cert "jump"
  jumpDecl old jump
  let edits ← plan p jump sites
  let mut image : IdMap := {}
  let mut rows : Array Json := #[]
  for pc in [:p.raw.size] do
    let part := edits[pc]?.getD #[← SierraInline.get p.raw pc]
    unless part.isEmpty do
      image := image.insert pc rows.size
      rows := rows ++ part
  checkFunctions old new image
  let output ← array new "statements"
  unless output.size == rows.size do throw "sierra-tail: wrong output size"
  for row in rows, i in [:rows.size] do
    unless output[i]? == some (← relocate row image) do throw s!"sierra-tail: wrong statement {i}"
  return s!"accepted: sierra-tail, {sites.size} tail calls with paid backedges"

end HairyCairoChecker.Opt.SierraTail
