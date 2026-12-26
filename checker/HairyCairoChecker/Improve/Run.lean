import HairyCairoChecker.Improve.Read

/-! # Run the value-level meaning of Sierra

`tools/check_improvement.py` compares these runs with Cairo 2.22.0. They test that
`meaning` names the right operation and that `HairyCairoSpec.Improve.Op` describes it. -/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.V1
open HairyCairoSpec.Improve HairyCairoSpec.EndToEnd

/-- The words of a value in order. A variant contributes its index first. -/
def words : Val → List Nat
  | .word n => [n]
  | .cons x y => words x ++ words y
  | .variant i x => i :: words x
  | _ => []

/-- No operation without a meaning can run. -/
private def none_ : Others where
  accept _ _ _ _ := False
  run _ _ := none
  sound := nofun
  apply _ _ := none
  earned _ _ := 0
  request _ _ := none
  reply _ _ _ := none

/-- Run function `index` on words for its integer parameters. Prices are zero. -/
def runWords (p : Sierra) (index : Nat) (args : List Nat) : Except String (List Nat) := do
  let some f := p.funcs[index]? | throw "missing function"
  let table := meanings p {}
  let mut rest := args
  let mut vals := #[]
  for (_, t) in f.params do
    if (p.types.lookup t).any (["u8", "u16", "u32", "u64", "u128"].contains ·.generic) then
      let n :: more := rest | throw "missing argument"
      vals := vals.push (Val.word n)
      rest := more
    else vals := vals.push .token
  unless rest.isEmpty do throw "too many arguments"
  let decode (vs : List Val) : Ending := .returned ((vs.flatMap words).map fun n => Fin.ofNat _ n)
  let step := next (model none_ fun i => table[i]?) decode
    (fun _ _ => ⟨0, .garbled⟩) (fun _ => 0) (Matching.listing p)
  let start : State Val := ⟨f.entry, .ofList (f.params.map (·.1)) vals.toList, [], ⟨0, []⟩⟩
  match HairyCairoSpec.Simulation.runNext step 10000 start with
  | some (_, ⟨.returned out, _⟩) => return out.map (·.val)
  | _ => throw "stuck"

end HairyCairoChecker.Improve
