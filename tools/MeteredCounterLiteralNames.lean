import MeteredCounterNameProof

/-! Independently evaluate the proved equations with the existing checker. This
executable is not imported into either literal theorem module. -/
open MeteredCounter.Source.Literal

def main : IO Unit := do
  let hash := HairyCairoChecker.Keccak.starknet
  unless Names hash do
    throw (IO.userError "the original counter name equations failed")
  for name in ["constructor", "get_counter", "increase_counter", "decrease_counter",
      "counter", "other_contract", "CounterIncreased", "CounterDecreased", "decrease_allowed"] do
    IO.println s!"{name} {hash name}"
