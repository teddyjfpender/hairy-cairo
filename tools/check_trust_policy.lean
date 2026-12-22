import HairyCairoChecker
import Lean

/-! The modules that fix the meaning of the opt-in trusted contracts.

`tools/trust-policy.json` pins modules by hash. This check derives that list: it
starts at the policy's `roots`, which are the premises of the contracts and models and
the two functions that read the allocator's sites from an artifact, and follows every constant a
definition or a type mentions. Theorems are not followed: a proof cannot change
what a premise says. The modules reached must be exactly the pinned ones, and
every premise must be a root. Run from `checker/`. -/

open Lean Elab Command

private partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then reach env rest seen else
      match env.find? n with
      | none | some (.thmInfo _) => reach env rest seen
      | some info =>
        let used := info.type.getUsedConstants ++ ((info.value?).map (·.getUsedConstants)).getD #[]
        let used := match info with
          | .inductInfo i => used ++ i.ctors.toArray
          | _ => used
        let here := (env.getModuleIdxFor? n).any fun i =>
          (`HairyCairoSpec).isPrefixOf env.header.moduleNames[i]! ||
            (`HairyCairoChecker).isPrefixOf env.header.moduleNames[i]!
        if here then reach env (used.toList ++ rest) (seen.insert n) else reach env rest seen

run_cmd do
  let policy ← IO.ofExcept (Json.parse (← IO.FS.readFile "../tools/trust-policy.json"))
  let roots ← IO.ofExcept (policy.getObjValAs? (Array String) "roots")
  let contracts ← IO.ofExcept (policy.getObjValAs? (Array Json) "contracts")
  for c in contracts do
    let premise ← IO.ofExcept (c.getObjValAs? String "contract")
    unless roots.contains premise do throwError "{premise} is not a root"
    for other in ((c.getObjValAs? (Array Json) "companions").toOption.getD #[]) do
      let premise ← IO.ofExcept (other.getObjValAs? String "contract")
      unless roots.contains premise do throwError "{premise} is not a root"
  for (_, model) in (← IO.ofExcept (policy.getObjVal? "models" >>= Json.getObj?)).toList do
    let premise ← IO.ofExcept (model.getObjValAs? String "lean")
    unless roots.contains premise do throwError "{premise} is not a root"
  let env ← getEnv
  -- The lines of `assumes` name the clauses of the premise, all of them and no other.
  for c in contracts do
    if let .ok lines := c.getObjValAs? (List String) "assumes" then
      let premise ← IO.ofExcept (c.getObjValAs? String "contract")
      let named := (lines.map fun s => (s.splitOn ":").headD "").eraseDups
      let clauses := (getStructureFields env premise.toName).toList.map toString
      unless !clauses.isEmpty && named == clauses do
        throwError "{premise} has the clauses {clauses}, but `assumes` names {named}"
  let names := roots.map String.toName
  for n in names do
    unless env.contains n do throwError "unknown root {n}"
  let mut modules : Std.HashSet String := {}
  for n in (reach env names.toList {}).toList do
    if let some i := env.getModuleIdxFor? n then
      let path := "/".intercalate (env.header.moduleNames[i]!.components.map toString)
      modules := modules.insert
        ((if path.startsWith "HairyCairoSpec" then "spec/" else "checker/") ++ path ++ ".lean")
  let pinned := (← IO.ofExcept (policy.getObjVal? "modules" >>= Json.getObj?)).toList.map (·.1)
  let missing := modules.toList.filter (!pinned.contains ·)
  let extra := pinned.filter (!modules.contains ·)
  unless missing.isEmpty && extra.isEmpty do
    throwError "tools/trust-policy.json: not pinned {missing}, pinned without need {extra}"
  -- A negative control: without the ownership modules the list is incomplete.
  for needed in ["spec/HairyCairoSpec/Casm/Access.lean", "spec/HairyCairoSpec/Refine/Ownership.lean",
      "spec/HairyCairoSpec/Refine/OwnershipRun.lean"] do
    unless modules.contains needed do throwError "the walk misses {needed}"
  IO.println s!"The trust policy pins the {modules.size} modules its contracts depend on."
