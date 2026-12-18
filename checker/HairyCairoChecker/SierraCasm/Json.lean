import Lean.Data.Json
import HairyCairoChecker.Check
import HairyCairoSpec.Refine.Reference

/-! # JSON readers shared by the `sierra-casm` parsers

Integers as numbers or decimal strings, `num-bigint`'s serde form, and reference expressions
(`docs/spec/04-certificates.md` §4.2). -/

namespace HairyCairoChecker.V1

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-! ## JSON helpers -/

/-- Exact compiler profiles. Sierra JSON itself carries no version. -/
inductive Upstream where
  /-- Legacy Cairo 2.19.6. -/
  | cairo219
  /-- Cairo 2.22.0 with Sierra 1.10. -/
  | cairo222
  deriving DecidableEq, BEq

/-- Canonical v1 label. -/
def Upstream.marker : Upstream → String
  | .cairo219 => "cairo-lang-2.19.6"
  | .cairo222 => "cairo-lang-2.22.0"

/-- Parse only pinned upstream versions. -/
def Upstream.parse (j : Json) : Except String Upstream := do
  match ← j.getObjValAs? String "upstream" with
  | "cairo-lang-2.19.6" => pure .cairo219
  | "cairo-lang-2.22.0" => pure .cairo222
  | version => throw s!"unsupported upstream {version}"

/-- A gas or cost table is a verifier input, never selected by the certificate. -/
def Upstream.require (expected : Upstream) (j : Json) (obligation : String) : Except String Unit := do
  let .ok actual := Upstream.parse j
    | throw s!"{obligation}: missing or unsupported upstream, expected {expected.marker}"
  unless actual == expected do
    throw s!"{obligation}: upstream {actual.marker} differs from certificate {expected.marker}"

/-- Parses a signed decimal integer. -/
def parseInt? (s : String) : Option Int :=
  if s.startsWith "-" then (parseNat? (s.drop 1).toString).map fun n => -(n : Int)
  else (parseNat? s).map fun n => (n : Int)

/-- A JSON integer given as a number or as a decimal string. -/
def getIntish (j : Json) : Except String Int :=
  match j.getInt? with
  | .ok i => pure i
  | .error _ => do
    let s ← j.getStr?
    match parseInt? s with
    | some i => pure i
    | none => throw s!"`{s}` is not an integer"

/-- A list field. -/
def getList (j : Json) (k : String) : Except String (List Json) := do
  pure (← j.getObjValAs? (Array Json) k).toList

/-- `num-bigint`'s serde form `[sign, [u32 digits, little endian]]`. -/
def bigIntOfJson (j : Json) : Except String Int := do
  let parts ← j.getArr?
  let some sj := parts[0]? | throw "big integer: missing sign"
  let some dj := parts[1]? | throw "big integer: missing digits"
  let sign ← sj.getInt?
  let digits ← dj.getArr?
  let mut mag : Nat := 0
  for d in digits.toList.reverse do
    mag := mag * 2 ^ 32 + (← d.getNat?)
  pure (if sign < 0 then -(mag : Int) else (mag : Int))

/-! ## Reference expressions -/

/-- `{"reg": "ap"|"fp", "off": n}`. -/
def cellRefOfJson (j : Json) : Except String CellRef := do
  let reg ← j.getObjValAs? String "reg"
  let off ← j.getObjValAs? Int "off"
  match reg with
  | "ap" => pure ⟨.ap, off⟩
  | "fp" => pure ⟨.fp, off⟩
  | r => throw s!"unknown register `{r}`"

/-- `{"deref": cell}` or `{"imm": "n"}`. -/
def derefOrImmOfJson (j : Json) : Except String DerefOrImm :=
  match j.getObjVal? "deref" with
  | .ok c => return .deref (← cellRefOfJson c)
  | .error _ => do return .imm (← getIntish (← j.getObjVal? "imm"))

/-- One cell expression. -/
def cellExprOfJson (j : Json) : Except String CellExpr := do
  if let .ok c := j.getObjVal? "deref" then return .deref (← cellRefOfJson c)
  if let .ok v := j.getObjVal? "imm" then return .imm (← getIntish v)
  if let .ok d := j.getObjVal? "double_deref" then
    let parts ← d.getArr?
    let some c := parts[0]? | throw "double_deref: missing cell"
    let some k := parts[1]? | throw "double_deref: missing offset"
    return .doubleDeref (← cellRefOfJson c) (← getIntish k)
  if let .ok b := j.getObjVal? "binop" then
    let op ← match ← b.getObjValAs? String "op" with
      | "add" => pure CellOp.add
      | "sub" => pure CellOp.sub
      | "mul" => pure CellOp.mul
      | "div" => pure CellOp.div
      | o => throw s!"unknown operator `{o}`"
    return .binOp op (← cellRefOfJson (← b.getObjVal? "a")) (← derefOrImmOfJson (← b.getObjVal? "b"))
  throw s!"not a cell expression: {j.compress}"

/-- A reference: a list of cell expressions. -/
def refExprOfJson (j : Json) : Except String RefExpr := do
  (← j.getArr?).toList.mapM cellExprOfJson

/-- Does the reference mention `ap`? (Such references die at an unknown `ap` change.) -/
def RefExpr.usesAp (r : RefExpr) : Bool :=
  r.any fun
    | .deref c | .doubleDeref c _ => c.register == .ap
    | .imm _ => false
    | .binOp _ a b => a.register == .ap || match b with
      | .deref c => c.register == .ap
      | .imm _ => false

end HairyCairoChecker.V1
