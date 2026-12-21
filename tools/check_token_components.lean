import HairyCairoChecker.TokenFamily

open HairyCairoChecker.TokenTrace

private structure Suite where
  program : Program
  gas : Nat
  tag : List Nat
  topic : Nat
  answers : List (List Nat)
  calls : List Witness
  deriving Lean.FromJson

private def check (s : Suite) : Except String Unit := do
  let iface := Family.Interface.component s.gas s.tag
  let tests := [Family.Scenario.balance 11,.balance 22,.sweep 11,.sweep 22]
  unless s.calls.length == tests.length do throw "incomplete suite"
  for (a,w) in tests.zip s.calls do
    let prove := fun policy answers data =>
      Family.checkWith policy answers s.program s.topic 12345 a data
    let ⟨_allValues⟩ ← prove iface s.answers w
    let sys := match a with | .sweep _ => 2048+12+26 | _ => 2048+3+9
    let swapped := {w with tail := w.tail.swapIfInBounds sys (sys+1)}
    unless (prove iface [] w).toOption.isNone && (prove iface s.answers swapped).toOption.isNone do
      throw "missing hash or changed syscall accepted"
    if let .sweep _ := a then
      for bad in [Family.Interface.component (s.gas+1) s.tag,
                  .component s.gas (if s.tag.isEmpty then [1] else [])] do
        if (prove bad s.answers w).toOption.isSome then throw "stale gas or event convention"
      let data := sys+256
      let alias := {w with tail := w.tail.setIfInBounds (sys+65) (s.program.words.size+11+data+8)}
      let order := {w with tail := w.tail.swapIfInBounds (sys+5) (sys+19)}
      for bad in [alias,order] do
        if (prove iface s.answers bad).toOption.isSome then throw "aliased event or reordered effects"

def main (args : List String) : IO Unit := do
  let [version,file] := args | throw (IO.userError "expected version and classes")
  let suites : List Suite ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))))
  unless suites.length == 5 do throw (IO.userError "class count")
  for s in suites do IO.ofExcept (check s)
  IO.println s!"{version} checked 20 symbolic CPU families across five token classes, rejected 80 mutations"
