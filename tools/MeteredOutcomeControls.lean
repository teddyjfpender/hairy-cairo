import HairyCairoChecker.SierraCasm.MeteredSpan
import HairyCairoChecker.SierraCasm.MeteredRead
import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.Target.Pass

/-! Recheck the real metered wrapper and exercise the domain and identity boundaries.
Run on a fresh directory from `hc certify -o` as in docs/spec/metered-calls.md. -/

open HairyCairoChecker.V1 HairyCairoSpec HairyCairoSpec.Refine

private def read (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

private def refuse {α : Type} (label : String) : Except String α → IO Unit
  | .ok _ => throw (IO.userError s!"unexpected acceptance: {label}")
  | .error _ => pure ()

private def costs : Meta := { gas := [(1,0),(17,8630)] }

-- Concrete machine witnesses for the original 66-word class. The sentinels
-- are the final AP, as required by Automatic.machineRun. Code starts at one.
private def image (c : Casm) (panic : Bool) (ptr : Felt) : Array Felt := Id.run do
  let word := Felt.ofInt MeteredLayout.trailing
  let finish : Felt := if panic then 91 else 84
  let state : Array Felt := #[100,0,120,130,if panic then 131 else 130,finish,finish]
  let stack : Array Felt := if panic then
    #[1,0,1,74,18,word,79,54,ptr,ptr,ptr+1,101,0,120,1,ptr,ptr+1]
    else #[1,0,0,ptr,101,8630,120,0,ptr,ptr]
  let mem := (#[0] ++ c.bytecode.map Felt.ofInt ++ state ++ stack ++ Array.replicate 90 0).set! 130 7
  return if panic then mem.set! ptr.val word else mem

private def concrete (p : Sierra) (c : Casm) (cert : Cert) (panic : Bool) (image : Array Felt)
    (steps : Nat) : Except String (PLift
      (∃ t, MeteredWrapper.Frame (Automatic.memoryAt image) t ∧
        ∀ o, MeteredWrapper.Reads (Automatic.memoryAt image) t o ↔
          o = MeteredWrapper.publicResult 100 0 120 (if panic then [7] else []))) := do
  let ⟨m⟩ ← MeteredWrapper.inspect p costs
  match checked : AutomaticOutcome.check p c cert costs with
  | .error e => throw e
  | .ok r =>
    let b : Felt := if panic then 131 else 130
    let cells : List Felt := if panic then [7] else []
    let mem := Automatic.memoryAt image
    let ⟨(_,t),machine⟩ ← Automatic.machineRun p c cert costs MeteredWrapper.wrapper
      image steps [[100],[0],[120],[130,b]] r
    match stack : (stackRef 6).eval mem t, sizes : p.sizesOf [0,13,8,6] with
    | some [rc,g,sys,tag,lo,hi], .ok [1,1,1,2] =>
      if valid : lo.val ≤ hi.val ∧ mem 130 = some 7 ∧
          fixedAppends p r.envs = true ∧ appendsAt p 47 = true then
        return ⟨by
          obtain ⟨le,cell,app,on⟩ := valid
          have frame : MeteredWrapper.Frame mem t := ⟨_,_,_,_,_,_,stack,le⟩
          have len : (130 : Felt).val + cells.length = b.val := by cases panic <;> rfl
          have contents : Sierra.Heap.Cells mem (130 : Felt).val cells := by
            cases panic
            · trivial
            · exact ⟨cell,trivial⟩
          exact ⟨t,frame,(MeteredWrapper.public_iff checked m sizes app on 100 0 120 130 b
            (by decide) cells len contents (fun _ _ h => h) machine.run frame).2⟩⟩
      else throw "invalid minimal call"
    | _, _ => throw "missing return"

private def traces (p : Sierra) (c : Casm) (cert : Cert) : IO Unit := do
  for panic in [false,true] do
    for ptr in [150,155] do
      let mem := image c panic ptr
      let n := if panic then 20 else 13
      let accept := concrete p c cert panic
      discard <| IO.ofExcept (accept mem n)
      refuse "short run" (accept mem (n-1))
      refuse "changed System result" (accept (mem.set! (if panic then 87 else 80) 121) n)
      if panic then refuse "wrong panic data" (accept (mem.set! ptr.val 17) n)

private def outputs (p : Sierra) (entry : SFunc) : IO Unit := do
  let args := fun g a b => [[3],[Felt.ofNat' g],[49],[a,b]]
  for g in [0, 1370, 2^64-10001] do
    for pointer in [0,101,5000] do
      for b in [8,9,10] do
        let out ← IO.ofExcept (AutomaticOutcome.evaluate p costs entry (args g 9 b))
        let raw := out.render (Felt.ofNat' pointer)
        unless decide (TypedFlow.Post.contract.Admit out) &&
            (HairyCairoChecker.V1.Target.candidates [1,1,1,3] raw.flatten).contains out do
          throw (IO.userError "unreadable declared outcome")
        let vs := raw.map (List.map Fin.val)
        let expected := if b == 9 then [[4],[g+8630],[49],[0,pointer,pointer]]
          else [[4],[g],[49],[1,pointer,pointer+1]]
        unless vs == expected do throw (IO.userError s!"wrong return: {repr vs}")
  for b in [9,10] do
    refuse "gas after precharge" (AutomaticOutcome.evaluate p costs entry (args (2^64-10000) 9 b))
  refuse "one-cell span" (AutomaticOutcome.evaluate p costs entry [[3],[0],[49],[9]])

private def mutations (p : Sierra) (f : SFunc) : IO Unit := do
  if HairyCairoChecker.V1.Target.clear p .family then throw (IO.userError "opaque handle accepted")
  let post := TypedFlow.Post.contract
  for bad in [TypedFlow.Outcome.emptySpan 1 (Felt.ofNat' (2^64)) 3,
              .panic [[1],[2]] (some 0) 1, .panic [[1],[2],[3]] none 1,
              .panic [[1],[2],[3]] (some 0) 0, .panic [[1],[2],[3],[4]] (some 0) 1] do
    if post.Admit bad then throw (IO.userError "malformed contract result accepted")
  let probe := fun label q => refuse label (MeteredWrapper.inspect q costs)
  refuse "withdraw" (MeteredWrapper.inspect p {gas := [(1,1),(17,8630)]})
  refuse "refund" (MeteredWrapper.inspect p {gas := [(1,0),(17,8629)]})
  probe "return order" {p with funcs := {f with rets := [0,8,13,10]} :: p.funcs.drop 1}
  probe "array for snapshot" {p with types := p.types.map fun (n,d) =>
    (n,if n == 5 then { d with generic := "Array" } else d)}
  probe "argument order" {p with stmts := p.stmts.set! 1 (.invoke 1 [1,0] [⟨none,[4,5]⟩,⟨some 29,[6,7]⟩])}
  probe "same-width store" {p with stmts := p.stmts.set! 12 (.invoke 10 [2] [⟨none,[2]⟩])}
  probe "success" {p with stmts := p.stmts.set! 28 (.ret [4,2,14,20])}
  probe "unreachable failure" {p with stmts := p.stmts.set! 37 (.ret [6,2,7,22])}
  probe "appended value" {p with stmts := p.stmts.set! 47 (.invoke 26 [0,1] [⟨none,[2]⟩])}

private def getter (file : String) : IO Unit := do
  let p ← IO.ofExcept (Sierra.parse (← read file))
  let some f := p.funcs.head? | throw (IO.userError "no getter")
  unless f.id == 0 && f.entry == 0 && f.params == [(0,0),(1,45),(2,42),(3,36)] &&
      f.rets == [0,45,42,43] do throw (IO.userError "changed getter signature")
  let md : Meta := {gas := [(1,4480)]}
  discard <| IO.ofExcept (MeteredRead.inspect p md)
  refuse "wrong withdrawal" (MeteredRead.inspect p {gas := [(1,4479)]})
  refuse "missing storage read" (MeteredRead.inspect {p with stmts := p.stmts.set! 27 (.ret [5,2])} md)
  let some (SStmt.invoke zeroId _ _) := p.stmts[24]? | throw (IO.userError "missing zero")
  let altered := p.stmts.set! 17 (.invoke zeroId [] [⟨none,[14]⟩])
  refuse "zero storage key" (MeteredRead.inspect {p with stmts := altered} md)

/-- Consume the saved Sierra, CASM and certificate with the two expected metered costs. -/
def main (args : List String) : IO Unit := do
  let [d,stock] := args | throw (IO.userError "expected minimal certificate directory and counter Sierra")
  let p ← IO.ofExcept (Sierra.parse (← read (d ++ "/sierra.json")))
  let c ← IO.ofExcept (Casm.parse (← read (d ++ "/casm.json")))
  let t ← IO.ofExcept (Cert.parse (← read (d ++ "/cert.json")))
  let some entry := p.funcs.head? | throw (IO.userError "missing wrapper")
  let report ← IO.ofExcept (AutomaticOutcome.check p c t costs)
  unless fixedAppends p report.envs && appendsAt p 47 do throw (IO.userError "unplaced panic")
  let sizes ← IO.ofExcept (p.sizesOf [0,13,8,6])
  unless sizes == [1,1,1,2] do throw (IO.userError "wrong frame sizes")
  refuse "raw determinism" (Automatic.check p c t costs)
  refuse "copyable array" (AutomaticOutcome.check
    {p with declared := (4,[true,true,true,false]) :: p.declared} c t costs)
  traces p c t
  outputs p entry
  mutations p entry
  getter stock
  IO.println "metered outcome boundaries passed"

#print axioms MeteredWrapper.checked
#print axioms MeteredWrapper.distinct
#print axioms MeteredWrapper.placed
#print axioms MeteredWrapper.public_iff
#print axioms AutomaticOutcome.check_sound
#print axioms MeteredRead.read_iff
#print axioms MeteredRead.no_family
