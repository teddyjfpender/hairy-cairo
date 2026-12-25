import Lean

/-! Decides whether a compiled module proves a statement. `hc op` and `hc rule` run it on a proof by
hand.

A Lean file is also a program: it can print any text, change the notation, or turn the kernel off. So
nothing that Lean says while it reads the file counts. This program does not run the file. It takes the
constants out of the compiled module, sends each to the kernel again, and asks the kernel whether the
theorem has the type of the statement. The statement comes from a module of `hc`.

The modules that the proof imports are not sent to the kernel again. So they must come from Lean itself or from
`HairyCairoSpec`, and `hc` runs this in a directory that the proof never saw. What stays open: the file ran as a
program before. It could have changed Lean, the built `HairyCairoSpec` or `hc`, or it can still be running.

Arguments: the module and the name of the statement, the compiled proof and the name of the theorem. -/

open Lean

/-- The axioms of Lean itself. -/
def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every constant that `start` uses, by its type or its value. -/
partial def reached (env : Kernel.Environment) (start : Name) : NameSet :=
  let rec go (seen : NameSet) : List Name → NameSet
    | [] => seen
    | name :: rest =>
      if seen.contains name then go seen rest else
      let more := match env.find? name with
        | some info => info.getUsedConstantsAsSet.toList
        | none => []
      go (seen.insert name) (more ++ rest)
  go {} [start]

/-- Whether the module belongs to Lean, by the place of its file, or to `HairyCairoSpec`. -/
def ours (library : System.FilePath) (module : Name) : IO Bool := do
  if module.getRoot == `HairyCairoSpec then return true
  let file ← IO.FS.realPath (← findOLean module)
  return library.components.isPrefixOf file.components

/-- Why the module does not prove the statement, or nothing. -/
def refusal (library : System.FilePath) (statementModule statement : Name) (proof : System.FilePath)
    (theoremName : Name) : IO (Option String) := do
  let (data, _) ← readModuleData proof
  if data.isModule then return "a proof must not start with `module`"
  for used in data.imports do
    unless used.module == statementModule || (← ours library used.module) do
      return s!"the file imports `{used.module}`, and a proof can use only Lean itself and HairyCairoSpec"
  let imports := data.imports.push { module := statementModule }
  let env ← importModules imports {}
  let some index := env.getModuleIdxFor? statement | return s!"no statement `{statement}`"
  unless env.header.moduleNames[index]? = some statementModule do
    return s!"another module has the statement `{statement}`"
  let added := data.constants.foldl (fun all info => all.insert info.name info)
    (Std.HashMap.emptyWithCapacity data.constants.size)
  let env ← env.toKernelEnv.replay added
  let some found := env.find? theoremName | return s!"there is no theorem `{theoremName}`"
  unless found.levelParams.isEmpty do return s!"`{theoremName}` has universe parameters"
  let answer := `hcAnswer
  let decl := Declaration.thmDecl
    { name := answer, levelParams := [], type := mkConst statement, value := mkConst theoremName }
  match env.addDeclCore 0 0 decl none with
  | .error _ => return s!"`{theoremName}` is no proof of the statement"
  | .ok env =>
    let isAxiom (name : Name) : Bool := match env.find? name with
      | some (.axiomInfo _) => true
      -- A name without a constant cannot come out of the kernel. It is no proof either.
      | none => true
      | _ => false
    let other := (reached env answer).toList.filter fun name => isAxiom name && !standard.contains name
    if other.isEmpty then return none
    return s!"it needs {", ".intercalate (other.map toString)}, which is not proved"

def main (args : List String) : IO UInt32 := do
  let [statementModule, statement, proof, theoremName] := args
    | IO.eprintln "wrong arguments"; return 2
  let root ← findSysroot
  initSearchPath root
  let why ← try refusal (← IO.FS.realPath (root / "lib" / "lean")) statementModule.toName statement.toName proof theoremName.toName
    catch e => pure (some (toString e))
  match why with
  | none => IO.println "proved"; return 0
  | some why => IO.println why; return 1
