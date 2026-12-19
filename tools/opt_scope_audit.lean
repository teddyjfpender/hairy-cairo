import HairyCairoSpec
import HairyCairoSpec.Opt.MergeCost
import HairyCairoSpec.Opt.SquareCost
import HairyCairoChecker
import Lean

/-! # Executable anchors for the LN-4 review

Invoked by check_opt_scopes.py after a fresh build. Export only public
theorem names from the loaded environment and examples computed by the
actual checker entry generator, including raw operands, hints and PCs.
No proof or checker decision ever depends on this tool. -/

open Lean Elab Command
open HairyCairoChecker.Opt

private def cell (c : CellR) : Json :=
  Json.mkObj [("register",if c.reg == .ap then "AP" else "FP"),("offset",toJson c.off)]

private def operand : DoI → Json
  | .imm k => toJson k
  | .cell c => cell c

private def value : ResO → Json
  | .imm k => toJson k
  | .cell c => cell c
  | .dd c k => toJson [Json.str "indirect",cell c,toJson k]
  | .bin mul a b => toJson [Json.str (if mul then "mul" else "add"),cell a,operand b]

private def body : Body → List Json
  | .assert d r => [.str "assert",cell d,value r]
  | .jump (.imm k) true => [.str "jump",toJson k]
  | .jnz (.imm k) c => [.str "jnz",toJson k,cell c]
  | .call (.imm k) true => [.str "call",toJson k]
  | .ret => [.str "ret"]
  | .addAp r => [.str "advance",value r]
  | _ => [.str "unsupported"]

private def emit (name : String) (entry : Nat) (p : Fold.Plan) : Except String Json := do
  let mut rows := #[]
  let mut pc := 0
  for i in ← Fold.Code.entryCode p entry do
    rows := rows.push (Json.mkObj [("pc",toJson pc), ("size",toJson i.size),
      ("op",toJson (body i.body)), ("inc",toJson i.incAp), ("hints",toJson i.hints)])
    pc := pc + i.size
  return Json.mkObj [("name",.str name), ("original",toJson (entry+pc)), ("code",.arr rows)]

private def templates : Except String (List Json) := do
  return [
    ← emit "merge" 17 ⟨"sort",0,3,2,.merge 1 "u128"⟩,
    ← emit "square" 37 ⟨"quadratic",0,4,1,.square (.param 2) (.param 3) 17 3⟩,
    ← emit "constant" 0 ⟨"constant",0,2,1,.square (.constant 0) (.constant 7) (2^32-1) 1⟩]

run_cmd do
  let env ← getEnv
  let mut declarations := #[]
  for (name, info) in env.constants.toList do
    let .thmInfo _ := info | continue
    unless (`HairyCairoSpec.Opt).isPrefixOf name || (`HairyCairoSpec.Refine).isPrefixOf name ||
        (`HairyCairoChecker.Opt).isPrefixOf name do continue
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := env.header.moduleNames[idx.toNat]? | continue
    declarations := declarations.push (toJson [owner.toString, name.toString])
  match templates with
  | .error e => throwError "cannot reconstruct optimization templates: {e}"
  | .ok rows =>
    let doc := Json.mkObj [("theorems", .arr declarations), ("templates",toJson rows)]
    liftIO <| IO.println ("hc-opt-scope " ++ doc.compress)
