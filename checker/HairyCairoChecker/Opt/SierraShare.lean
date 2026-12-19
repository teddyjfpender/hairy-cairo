import HairyCairoChecker.Opt.SierraInline

/-! # Reuse a typed divisor after materialization

Swapping a dup with the first store materializes both aliases. Only
the latter's numeric binder changes. Track all copies, stopping at
branches and entry points. Delete identity stores only at uses of
these aliases as division operands. Reconstruct all rows and labels.
The source and result must also type-check and lower under their own
metered costs. This check does not promise identical gas balances.
-/

namespace HairyCairoChecker.Opt.SierraShare

open Lean (Json toJson)
open HairyCairoChecker.Opt.SierraInline

private def copies (row : Row) : Option (Nat × Nat × Nat) := do
  let t ← (← row.op).dup
  let #[a] := row.args | none
  let #[⟨none, #[x, y]⟩] := row.edges | none
  guard (x == a && x != y)
  return (t, x, y)

private def divisor (p : Program) (pc v : Nat) : Except String Unit := do
  let row ← SierraInline.get p.rows pc
  let _ ← fallthrough row
  let some op := row.op | throw "sierra-share: expected a division"
  let #[rc, x, d] := row.args | throw "sierra-share: expected three operands"
  unless (op.name == "bounded_int_div_rem" || op.name == "u128_safe_divmod") &&
      d == v && d != rc && d != x do
    throw "sierra-share: wrong divisor"

private def rootStore (raw : Json) (x : Nat) : Except String Json := do
  let inv ← raw.getObjVal? "Invocation"
  let #[branch] ← array inv "branches" | throw "sierra-share: malformed store"
  let rename := fun (xs : Array Json) => do
    let id ← identifier (← SierraInline.get xs 0)
    let mapping : IdMap := {}
    renameVars xs (mapping.insert id x)
  let branch ← replace branch "results" (← rename (← array branch "results"))
  let inv ← replace inv "args" (← rename (← array inv "args"))
  replace raw "Invocation" (← replace inv "branches" (.arr #[branch]))

private structure Plan where
  rows : Array Json
  cuts : IdSet := {}
  next : Nat := 0

private def applySite (p : Program) (plan : Plan) (site : Json) : Except String Plan := do
  fields site ["first", "pivot", "cuts"]
  let first ← nat site "first"
  let pivot ← nat site "pivot"
  let cuts ← (← array site "cuts").mapM Json.getNat?
  let some last := cuts.back? | throw "sierra-share: empty site"
  unless first ≥ plan.next && first < pivot && pivot ≤ first+8 && pivot < last &&
      last ≤ pivot+512 && last+1 < p.rows.size do throw "sierra-share: invalid bounds"
  let row ← SierraInline.get p.rows first
  let some (t, x, y) := copies row | throw "sierra-share: missing typed dup"
  for pc in [first+1:pivot+1] do
    let other ← SierraInline.get p.rows pc
    unless other.owner == row.owner && !p.incoming.contains pc do
      throw "sierra-share: alternate entry"
    let some (u, v) := identityStore? other | throw "sierra-share: expected an identity store"
    if pc == pivot then
      unless u == t && v == y do throw "sierra-share: wrong first store"
    else
      unless v != x && v != y do throw "sierra-share: dependent intervening store"
  divisor p (pivot+1) y
  let mut removed := plan.cuts
  let mut aliases : IdSet := {x}
  let mut cursor := 0
  for pc in [pivot+1:last+1] do
    let r ← SierraInline.get p.rows pc
    unless r.owner == row.owner && !p.incoming.contains pc do throw "sierra-share: crossed a label"
    let out ← fallthrough r
    if cuts[cursor]? == some pc then
      let some (u, v) := identityStore? r | throw "sierra-share: expected a store"
      unless u == t && aliases.contains v do throw "sierra-share: unbound store"
      divisor p (pc+1) v
      removed := removed.insert pc
      cursor := cursor + 1
    let prior := aliases
    for v in r.args do aliases := aliases.erase v
    for v in out do aliases := aliases.erase v
    if let some (u, a, b) := copies r then
      if t == u && prior.contains a then aliases := (aliases.insert a).insert b
  unless cursor == cuts.size do throw "sierra-share: repeated or unordered cut"
  let moved ← rootStore (← SierraInline.get p.raw pivot) x
  let rows := plan.rows.setIfInBounds first moved
  return ⟨rows.setIfInBounds pivot (← SierraInline.get p.raw first), removed, last+2⟩

/-- Check every shared cell, surviving statement and relocated entry. -/
def check (old new cert : Json) : Except String String := do
  header new
  fields cert ["format", "sites"]
  let sites ← array cert "sites"
  unless (← cert.getObjVal? "format") == .str "hc-share/v1" && !sites.isEmpty do
    throw "sierra-share: empty or incompatible certificate"
  for key in ["type_declarations", "libfunc_declarations"] do
    unless (← old.getObjVal? key) == (← new.getObjVal? key) do
      throw s!"sierra-share: changed {key}"
  let p ← parse old
  let mut plan : Plan := { rows := p.raw }
  for site in sites do plan ← applySite p plan site
  let output ← array new "statements"
  let mut image : IdMap := {}
  for pc in [:p.rows.size] do
    unless plan.cuts.contains pc do image := image.insert pc image.size
  unless output.size == image.size do throw "sierra-share: wrong output size"
  checkFunctions old new image
  for pc in [:p.rows.size] do
    if let some pos := image[pc]? then
      let expected ← relocate (← SierraInline.get plan.rows pc) image
      unless output[pos]? == some expected do throw s!"sierra-share: changed row {pc}"
  return s!"accepted: sierra-share, {sites.size} shared values, {plan.cuts.size} removed stores"

end HairyCairoChecker.Opt.SierraShare
