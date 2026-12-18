import HairyCairoChecker.Opt.Product.Transport

/-! # Verify a local multiplication specialization in the original unmetered lowering

The trusted lift assumes a correct original Sierra lowering, immutable operands
and typed function boundaries. Replay reconstructs the verifier, liveness,
hint cells and all displacements. A proposed certificate has no choice over
the checked inputs. -/

namespace HairyCairoChecker.Opt.Product

open Lean (Json toJson)
open Rewrite

private structure Plan where
  site : Site
  post : List (Nat × Distance)
  code : List Ins

private def Plan.json (p : Plan) : Json :=
  let v := p.site
  Json.mkObj [("format", Json.str "hc-cert/casm-product/v1"),
    ("function",Json.str v.fn.name), ("statement",toJson v.statement),
    ("start",toJson v.start), ("stop",toJson v.stop), ("rc",cell v.rc),
    ("index",toJson v.first), ("lhs",cell v.lhs), ("rhs",cell v.rhs),
    ("post",toJson (p.post.map fun (pc,dist) => (pc,dist.depth)))]

private def find (p : V1.Sierra) (a : Doc) (old : Json) : Except String Plan := do
  unless (← old.getObjValAs? Bool "gas") == false &&
      !p.libfuncs.any (fun (_,d) => ["withdraw_gas", "withdraw_gas_all", "get_builtin_costs"].contains d.generic)
      do throw "metered program or runtime gas access"
  let starts ← old.getObjValAs? (Array Nat) "statements"
  unless starts.size == p.stmts.size do throw "missing statement offsets"
  for row in (← old.getObjValAs? (Array Json) "functions") do
    let entry ← row.getObjValAs? Nat "entry_statement"
    unless starts[entry]? == some (← row.getObjValAs? Nat "entry") do throw "misplaced function"
  let mut reason := "no immediately verified multiplication with a narrow factor"
  for i in [:p.stmts.size] do
    let some (.invoke id ..) := p.stmts[i]? | continue
    unless (p.libfuncs.lookup id).any (·.generic == "u128_guarantee_mul") do continue
    match site p a starts i with
    | .error _ => continue
    | .ok v =>
      match distances v a with
      | .error msg => reason := msg
      | .ok ds =>
        match rebuild a v ds with
        | .error msg => reason := msg
        | .ok code => return ⟨v, ds, code⟩
  throw reason

private def input (s old : Json) : Except String (V1.Sierra × Doc × Plan) := do
  unless (← s.getObjValAs? Nat "version") == 1 && !(s.getObjVal? "sierra_program").isOk do
    throw "expected Sierra v1"
  let p ← V1.Sierra.parse s
  let a ← parseDoc old
  validateDoc p s old a
  return (p, a, ← find p a old)

/-- Emit a proposal for the Haskell code generator. This is not a verdict. -/
def plan (s old : Json) : Except String Json := do
  let (_,_,proposal) ← input s old
  return proposal.json

/-- Validate the certificate and compare the entire reconstructed stream. -/
def check (s old new cert : Json) : Except String String := do
  let (p,a,proposal) ← input s old
  unless cert == proposal.json do throw "unmatched product certificate"
  let b ← parseDoc new
  validateDoc p s new b
  sameFunctions a b
  let v := proposal.site
  for (f,g) in a.fns.zip b.fns do
    unless v.relocate f.entry == g.entry do throw "incorrect function relocation"
  unless sameCode proposal.code (b.code.toList.map (·.2)) do throw "unexpected product or transport"
  return s!"accepted: casm-product, {v.fn.name}, statement {v.statement}"

end HairyCairoChecker.Opt.Product
