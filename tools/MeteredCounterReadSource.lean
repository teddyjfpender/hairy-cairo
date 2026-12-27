import MeteredCounterSource

/-! Require the source reader to recognize the four actions of the theorem. -/

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected one Cairo source path"
  unless MeteredCounter.Source.accepts (← IO.FS.readBinFile path) do
    throw <| IO.userError "source is not the complete counter action tree"
  IO.println "counter_contract: four exact source actions"
