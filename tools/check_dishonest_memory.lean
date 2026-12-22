import HairyCairoChecker.SierraCasm.OwnershipAdversary
import HairyCairoChecker.SierraCasm.OwnershipMemory
import HairyCairoChecker.SierraCasm.Closed
import HairyCairoChecker.SierraCasm.ArrayContents

/-! Tie the executions of `OwnershipAdversary` to compiled programs.

The kernel already checked every step of those executions. This program reads
the Sierra, CASM and certificate of each source as compiled now, and requires
that the bytecode, the allocation sites and the makers are the ones the
theorems speak about, that the certificate is complete, and that the backend's
own run construction (`Automatic.machineRun`) accepts the same memory. The
last one gives an `Automatic.Run`, the premise of the backend theorem. The
array analysis must accept each program and know the list at every array
statement, so `ArrayContents.run_sound` speaks about these overlapping arrays. A
changed bytecode word, a changed committed cell and a wrong step count must be
refused. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Adversary

private def require (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def load (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

/-- One execution of `OwnershipAdversary`. -/
private structure Case where
  name : String
  code : List Int
  cells : List Nat
  states : List Registers
  sites : List AllocSite
  makers : List Nat
  args : List Sierra.Value
  results : List Nat

private def cases : List (String × List Case) :=
  [("aliased",
      [⟨"two arrays at one address", twiceCode, sharedCells, sharedStates, twiceSites, [], [[7]],
        [64, 65, 64, 65]⟩,
       ⟨"two arrays in the caller's frame", twiceCode, framedCells, framedStates, twiceSites, [], [[7]],
        [14, 15, 14, 15]⟩]),
   ("boxed",
      [⟨"a box inside a box", boxedCode, boxedCells, boxedStates, boxedSites, [], [[7]],
        [64, 65, 65, 66]⟩]),
   ("dicts",
      [⟨"a dictionary read from another dictionary", dictCode, dictCells, dictStates, dictSites, dictMakers,
        [[500], [520], [1000000], [5], [42]], [42]⟩])]

/-- The backend's run of `k` steps in this memory, as `Automatic.Run`. -/
private def accepted (p : V1.Sierra) (c : V1.Casm) (t : Cert) (r : Report) (f : SFunc) (args : List Sierra.Value)
    (image : Array Felt) (k : Nat) :
    Except String {u : Registers // ∃ s, Automatic.Run p c t {} r f args (Automatic.memoryAt image) 1 s u} := do
  let ⟨(_, u), run⟩ ← Automatic.machineRun p c t {} f image k args r
  return ⟨u, _, run.run⟩

private def check (p : V1.Sierra) (c : V1.Casm) (t : Cert) (x : Case) : IO Unit := do
  require (c.bytecode.toList == x.code) s!"{x.name}: the bytecode changed"
  require (Alloc.allocSites c == some x.sites && Alloc.makerSites c == x.makers)
    s!"{x.name}: the hint sites changed"
  let r ← IO.ofExcept (checkComplete p c t {})
  require (r.kernel && r.uncertified.isEmpty) s!"{x.name}: incomplete certificate"
  require (ArrayContents.verify p c t {} r.envs && (ArrayContents.sites p c t {} r.envs).all (·.2))
    s!"{x.name}: an array without its list"
  let some f := p.funcs[0]? | throw (IO.userError "no function")
  -- The listed states end with the state after the final `ret`.
  let k := x.states.length - 2
  let image := image x.code x.cells
  let ⟨u, _⟩ ← IO.ofExcept (accepted p c t r f x.args image k)
  require (x.states[k]? == some u) s!"{x.name}: another final state"
  let values := (stackRef x.results.length).eval (Automatic.memoryAt image) u
  require (values == some (x.results.map Felt.ofNat')) s!"{x.name}: another result"
  -- Every committed data cell some step relies on is needed: change the last stack cell.
  require (!(accepted p c t r f x.args (image.set! (u.ap - 1) (image[u.ap - 1]! + 1)) k).isOk)
    s!"{x.name}: accepted a changed cell"
  require (!(accepted p c t r f x.args image (k - 1)).isOk) s!"{x.name}: accepted a shorter run"
  let edited := {c with bytecode := c.bytecode.set! 0 (c.bytecode[0]! + 1)}
  require (!(checkComplete p edited t {}).isOk) s!"{x.name}: accepted changed bytecode"
  IO.println s!"{x.name}: {k} steps before ret, write check {Write.contractOk p c t {} r.envs}, \
    append check {Append.appendOk p c t {} r.envs}, typed invariant {(Automatic.check p c t {}).isOk}"

def main (args : List String) : IO Unit := do
  let [name, sierra, casm, cert] := args | throw (IO.userError "expected program, Sierra, CASM and certificate")
  let some (_, xs) := cases.find? (·.1 == name) | throw (IO.userError s!"unknown program {name}")
  let p ← IO.ofExcept (V1.Sierra.parse (← load sierra))
  let c ← IO.ofExcept (V1.Casm.parse (← load casm))
  let t ← IO.ofExcept (Cert.parse (← load cert))
  for x in xs do check p c t x
