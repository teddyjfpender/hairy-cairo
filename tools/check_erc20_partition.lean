import HairyCairoChecker.Improve.OpenZeppelin.Erc20
open HairyCairoChecker.Improve.OpenZeppelin

#eval do
  for (name, code, n) in [("approve",approveCode,15),("transfer",transferCode,72),
        ("transfer_from",transferFromCode,486),("transferFrom",transferFromCamelCode,486)] do
    unless pathsOf code == some n do throw <| IO.userError s!"path count mismatch for {name}"
    unless coveredBy name code do throw <| IO.userError s!"missing coverage for {name}"
    if coveredBy (if name == "approve" then "transfer" else "approve") code then
      throw <| IO.userError s!"another method's outline accepted for {name}"
    IO.println s!"{name} covered {n} paths, original outline accepted, alternate outline rejected"


open Coverage

#eval do
  for fuel in [0,1,100,steps] do
    let check := Partition.batch transferFromOutline transferFromCode fuel creditCut
    let covered := transferFromOutline.covers transferFromCode fuel
    unless check [] == covered do throw <| IO.userError s!"unmasked result differs at fuel {fuel}"
    unless (check [true] && check [false]) == covered do
      throw <| IO.userError s!"complementary results differ at fuel {fuel}"
    unless covered == (fuel == steps) do throw <| IO.userError "bad fuel check"
    IO.println s!"fuel {fuel} masked and original coverage agree ({covered})"
  let broken := { transferFromCode with libs := [] }
  if Partition.batch transferFromOutline broken steps creditCut [] then
    throw <| IO.userError "unexpected acceptance with no library table"
  IO.println "empty library table rejected"
