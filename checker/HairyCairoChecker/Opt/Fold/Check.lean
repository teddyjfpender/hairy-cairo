import HairyCairoChecker.Opt.Fold.Code

/-! # Check a guarded entry against the actual Sierra, old CASM and proposal

As with the other unmetered rewriters, the caller separately establishes
the origin of the old CASM. We reconstruct the entry, its assumptions and
both exit routes here. The arithmetic specification does not prove the
correctness of this executable lift or of the CASM templates. -/

namespace HairyCairoChecker.Opt.Fold

open Lean (Json)
open Rewrite

private def relative (i : Ins) : Bool :=
  match i.body with
  | .call (.imm _) true | .jump (.imm _) true | .jnz (.imm _) _ => true
  | .call .. | .jump .. | .jnz .. => false
  | _ => true

/-- Exact comparison includes the original fallback code, guards, offsets,
return layout, hints and AP increments. No unmentioned code is allowed. -/
def check (s old new cert : Json) : Except String String := do
  let p ← plan s
  unless p.json == cert do throw "fold certificate differs from Sierra"
  let prog ← V1.Sierra.parse s
  let a ← parseDoc old
  let b ← parseDoc new
  validateDoc prog s old a
  validateDoc prog s new b
  let some f := a.fnNamed? p.name | throw "no original entry"
  let returns ← match p.rule with
    | .secondOrder .. => do
      unless (← old.getObjValAs? Bool "gas") == false do throw "require an unmetered base"
      pure 1
    | .ledger .. => do
      unless (← old.getObjValAs? Bool "gas") == false do throw "require an unmetered base"
      pure 7
    | _ => pure 4
  unless f.params == p.params && f.returns == returns do throw "fold ABI differs"
  let code ← Code.entryCode p f.entry
  let delta := words code
  for (x,y) in a.fns.zip b.fns do
    let dest := if x.name == p.name then 0 else x.entry + delta
    unless x.name == y.name && x.params == y.params && x.returns == y.returns && y.entry == dest do
      throw "incorrect function relocation"
  let suffix := a.code.toList.map fun (pc,i) => match p.rule with
    | .merge .. => Merge.redirect f.entry delta pc i
    | _ => i
  unless suffix.all relative do throw "relocation of an indirect or absolute target"
  unless sameCode (code ++ suffix) (b.code.toList.map (·.2)) do throw "guarded entry or fallback differs"
  return s!"accepted: casm-fold, {p.name}, {delta} guard and fast-path words"

end HairyCairoChecker.Opt.Fold
