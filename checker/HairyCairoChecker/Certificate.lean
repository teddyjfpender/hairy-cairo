import Lean.Data.Json

/-! # Certificate envelope

The JSON envelope every stage certificate shares (documented in
`docs/spec/04-certificates.md`; producers: `rs/hc-core` and `hs/hc-cert`). Parsing is total:
any malformed input becomes an error message, never a crash.
-/

namespace HairyCairoChecker

open Lean (Json)

/-- The envelope format version this checker accepts. -/
def formatVersion : Nat := 0

/-- Compiler stages that emit certificates. -/
inductive Stage where
  /-- Typed Core to lowered IR. -/
  | coreToLowered
  /-- Lowered IR to Sierra. -/
  | loweredToSierra
  /-- Sierra to CASM. -/
  | sierraToCasm
  deriving DecidableEq, Repr

/-- Parses a stage name. -/
def Stage.ofString? : String → Option Stage
  | "core-to-lowered" => some .coreToLowered
  | "lowered-to-sierra" => some .loweredToSierra
  | "sierra-to-casm" => some .sierraToCasm
  | _ => none

/-- A parsed envelope. -/
structure Envelope where
  /-- Stage the certificate covers. -/
  stage : Stage
  /-- SHA-256 of the input artifact (64 lowercase hex digits). -/
  inputSha256 : String
  /-- SHA-256 of the output artifact. -/
  outputSha256 : String
  /-- Stage-specific body. -/
  body : Json

/-- Is `s` a 64-digit lowercase hex string? -/
def isSha256Hex (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Parses and validates the envelope fields. -/
def Envelope.parse (j : Json) : Except String Envelope := do
  let version ← j.getObjValAs? Nat "format_version"
  unless version == formatVersion do
    throw s!"unsupported format_version {version} (expected {formatVersion})"
  let stageName ← j.getObjValAs? String "stage"
  let some stage := Stage.ofString? stageName | throw s!"unknown stage `{stageName}`"
  let input ← j.getObjValAs? String "input_sha256"
  let output ← j.getObjValAs? String "output_sha256"
  unless isSha256Hex input do throw "input_sha256 is not 64 lowercase hex digits"
  unless isSha256Hex output do throw "output_sha256 is not 64 lowercase hex digits"
  let body ← j.getObjVal? "body"
  pure { stage, inputSha256 := input, outputSha256 := output, body }

end HairyCairoChecker
