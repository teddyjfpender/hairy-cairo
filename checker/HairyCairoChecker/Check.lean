import HairyCairoSpec.Casm.Encoding
import HairyCairoChecker.Certificate

/-! # Certificate checking

The only certificate body implemented so far is `casm-encoding` for the `sierra-to-casm` stage:
it lists instruction words and sizes, and the checker confirms each word is the spec encoding of
some instruction (`decode` then `encode` gives the word back) whose size matches. This is the
first, smallest piece of the Sierra→CASM refinement certificate. Every other body is rejected:
a certificate that claims nothing is not accepted.
-/

namespace HairyCairoChecker

open Lean (Json)
open HairyCairoSpec.Casm

/-- Parses a decimal natural number. -/
def parseNat? (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else s.toNat?

/-- Checks one `{ "word": "<decimal>", "size": n }` entry. -/
def checkInstruction (index : Nat) (j : Json) : Except String Unit := do
  let wordText ← j.getObjValAs? String "word"
  let size ← j.getObjValAs? Nat "size"
  let some word := parseNat? wordText
    | throw s!"instruction {index}: word `{wordText}` is not a decimal natural"
  let some instruction := decode word
    | throw s!"instruction {index}: word {word} is not a valid instruction encoding"
  unless encode instruction == word do
    throw s!"instruction {index}: word {word} is not canonical"
  unless instruction.size == size do
    throw s!"instruction {index}: size {size} but the encoding implies {instruction.size}"

/-- Checks a `casm-encoding` body. -/
def checkCasmEncoding (body : Json) : Except String Nat := do
  let instructions ← body.getObjValAs? (Array Json) "instructions"
  if instructions.isEmpty then throw "casm-encoding certificate lists no instructions"
  for h : i in [0:instructions.size] do
    checkInstruction i instructions[i]
  pure instructions.size

/-- Checks a parsed envelope. On success, returns a one-line summary. -/
def checkEnvelope (env : Envelope) : Except String String := do
  let kind ← env.body.getObjValAs? String "kind"
  match env.stage, kind with
  | .sierraToCasm, "casm-encoding" =>
    let n ← checkCasmEncoding env.body
    pure s!"accepted: sierra-to-casm casm-encoding, {n} instructions"
  | _, _ => throw s!"no checker for body kind `{kind}` at this stage"

/-- Parses and checks a certificate given as text. -/
def checkText (text : String) : Except String String := do
  let json ← Json.parse text
  checkEnvelope (← Envelope.parse json)

end HairyCairoChecker
