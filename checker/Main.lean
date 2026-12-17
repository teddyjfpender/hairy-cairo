import HairyCairoChecker

/-! `hc-check <certificate.json>...`: exit 0 iff every certificate is accepted.
Exit codes: 0 accepted, 1 rejected, 2 usage or I/O error. -/

open HairyCairoChecker

/-- Checks one file; `true` iff accepted. -/
def checkFile (path : System.FilePath) : IO Bool := do
  let text ← IO.FS.readFile path
  match checkText text with
  | .ok summary => IO.println s!"{path}: {summary}"; pure true
  | .error reason => IO.eprintln s!"{path}: rejected: {reason}"; pure false

/-- Entry point. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: hc-check <certificate.json>..."
    return 2
  let mut allAccepted := true
  for arg in args do
    try
      unless (← checkFile arg) do allAccepted := false
    catch e =>
      IO.eprintln s!"{arg}: error: {e}"
      return 2
  return if allAccepted then 0 else 1
