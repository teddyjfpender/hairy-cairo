import HairyCairoChecker.EndToEnd.Cells

/-!
Runs `Cert.ok` and `Cert.starts` on proposals of `tools/cell_kinds.py`. Each argument is a file with one JSON object per
line: `words` as strings, and the fields of `hc-cells/v1`. For each line it prints `accepted`, or why the proposal fails.
This runs the definitions that `Cells.realizable` is about, compiled or interpreted by Lean, and not in the kernel.
-/

open Lean (Json)
open HairyCairoSpec.EndToEnd.Cells

def verdict (line : String) : Except String String := do
  let j ← Json.parse line
  let ws ← (← (← j.getObjVal? "words").getArr?).toList.mapM fun w => do
    match (← w.getStr?).toInt? with
    | some n => pure n
    | none => throw "a word"
  let c ← HairyCairoChecker.EndToEnd.Cells.read j
  let bad := c.nodes.toList.filter fun n => !c.node ws n
  unless bad.isEmpty do return s!"refused at {(bad.map (·.at_)).eraseDups.take 8}"
  unless c.ok ws do return "refused: parameters"
  let entries ← (← j.getObjVal? "entries").getArr?
  if entries.isEmpty then return "refused: no entry point"
  for e in entries do
    match ← e.getArr? with
    | #[o, f, args] =>
      let args ← (← args.getArr?).toList.mapM fun k => return HairyCairoChecker.EndToEnd.Cells.kind (← k.getNat?)
      unless c.starts args (← f.getNat?) (← o.getNat?) do return s!"refused: entry point {o.compress}"
    | _ => throw "an entry point"
  return "accepted"

def main (files : List String) : IO UInt32 := do
  for file in files do
    for line in (← IO.FS.readFile file).splitOn "\n" do
      unless line.isEmpty do
        match verdict line with
        | .ok v => IO.println v
        | .error e => IO.println s!"unreadable: {e}"
  return 0
