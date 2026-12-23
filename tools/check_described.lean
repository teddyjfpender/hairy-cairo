/-
Which goals of the shared operation descriptions are proved, and how far.

`DescribedGoals` is generated, so a goal that nobody proved must be visible. This check
reads the environment, not the source: a goal counts as proved only if a theorem has
exactly the type `Done (NAME.Goal GRADE) NAME.Applies`. It fails if a goal is neither
proved nor listed in `unproved`, if a listed one is proved, or if a theorem depends on
an axiom other than the usual three. Run from checker/.

  cd checker && lake env lean -DwarningAsError=true ../tools/check_described.lean
-/
import HairyCairoChecker.SierraCasm.DescribedRules
import Lean

open Lean Elab Command
open HairyCairoChecker.V1

/-- The grade of the theorem for one goal, if there is one of the right type. -/
def gradeOf (env : Environment) (op : Name) : Option Name := do
  let .thmInfo info ← env.find? (op ++ `done) | none
  let args := info.type.getAppArgs
  guard (info.type.isAppOfArity ``Described.Done 2)
  guard (args[0]!.isAppOfArity (op ++ `Goal) 1 && args[1]!.isConstOf (op ++ `Applies))
  let .const grade [] := args[0]!.appArg! | none
  return grade

/-- Whether a goal gives some result, or a part of one, only as a number of cells. The
translation does this for arrays, boxes, curve points, hash states and every other type
without a cell domain. -/
def countsCells (env : Environment) (op : Name) : Bool := Id.run do
  let some (.defnInfo info) := env.find? op | return true
  let mut body := info.value
  while body.isLambda do body := body.bindingBody!
  let #[_, outputs] := body.getAppArgs | return true
  return (outputs.find? (·.isConstOf ``HairyCairoSpec.Refine.TypedFlow.Safe.Shape.cells)).isSome

run_cmd liftCoreM do
  let env ← getEnv
  let mut proved : Std.HashMap Name (Array String) := {}
  let mut missing : Array String := #[]
  let mut total := 0
  let mut partly := 0
  let goals := env.constants.fold (init := #[]) fun found name _ => match name with
    | .str op "Goal" => if op.getPrefix == `HairyCairoChecker.V1.Described then found.push op else found
    | _ => found
  for op in goals do
    total := total + 1
    let short := op.getString!
    match gradeOf env op with
    | none => missing := missing.push short
    | some grade =>
      for a in ← collectAxioms (op ++ `done) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{short}: depends on {a}"
      if grade == ``Described.Grade.typed && countsCells env op then partly := partly + 1
      proved := proved.alter grade fun ops => some ((ops.getD #[]).push short)
  let listed := (Described.unproved.map (·.1)).toArray.qsort (· < ·)
  let absent := missing.qsort (· < ·)
  unless listed == absent do
    throwError "goals without a theorem: {absent}\nlisted as unproved: {listed}"
  let count := fun grade => (proved.getD grade #[]).size
  let counted := count ``Described.Grade.typed + count ``Described.Grade.sized
  unless total != 0 && counted + missing.size == total do throwError "the grades do not add up"
  IO.println s!"{total + Described.unstated.length} operations: \
    {count ``Described.Grade.typed} proved as described, \
    {count ``Described.Grade.sized} proved with only the sizes of the results, \
    {missing.size} goals open, {Described.unstated.length} without a goal"
  IO.println s!"{partly} of the operations proved as described have a result that the goal \
    states only as a number of cells"
  for (op, why) in Described.unproved do IO.println s!"  open: {op}: {why}"
  for (op, why) in Described.unstated do IO.println s!"  no goal: {op}: its signature depends on {why}"
