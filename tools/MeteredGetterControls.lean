import HairyCairoChecker.SierraCasm.MeteredGetterRun

/-! # Consumer of the stock get_counter proof

Run on the fresh, pinned counter directory produced by hc certify.
The external host supplies the storage view at address 77. -/

open HairyCairoChecker.V1 HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoChecker.V1.MeteredRead

private def state (v : Felt) : Storage := fun o k => if o == 77 && k == slot then v else 0

private def both (v w : Felt) : Heap := fun i =>
  if i < PRIME then sample 19480 v i else sample 19480 w (i-PRIME)

/-- The same field pointer can actually select two different values at
the two valid natural addresses. A one-address reply test would be unsound. -/
theorem conflicting :
    (syscallFrame op (both 7 8)).rel 0 (operands 1 19480) [[0],[8],[7]] ∧
    (syscallFrame op (both 7 8)).rel 0 (operands 1 19480) [[0],[8],[8]] ∧
    ¬ Paid (both 7 8) 1 19480 (state 7) 77 := by
  have a : op.Address 1 1 := mem_lifts.mp (by decide)
  have b : op.Address 1 (1+PRIME) := mem_lifts.mp (by decide)
  have low : (syscallFrame op (both 7 8)).rel 0 (operands 1 19480) [[0],[8],[7]] :=
    ⟨5000,1,[[0],[slot]],1,response 19480 7,rfl,a,⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,
      ⟨rfl,rfl,rfl,⟨⟨rfl,trivial⟩,trivial⟩⟩,rfl,rfl⟩
  have output : op.OutputAt (both 7 8) (1+PRIME) (response 19480 8) := by
    change both 7 8 (1+PRIME+4) = some 0 ∧ both 7 8 (1+PRIME+5) = some 0 ∧
      [1] = [1] ∧ (both 7 8 (1+PRIME+6) = some 8 ∧ True) ∧ True
    decide
  have high : (syscallFrame op (both 7 8)).rel 0 (operands 1 19480) [[0],[8],[8]] :=
    ⟨5000,1,[[0],[slot]],1+PRIME,response 19480 8,rfl,b,⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,output,rfl,rfl⟩
  refine ⟨low,high,fun paid => ?_⟩
  have bad := ((paid.syscall _ _).mp high).2
  exact (by decide : ([[0],[8],[8]] : List Sierra.Value) ≠ [[0],[8],[7]]) bad

private def reject {α : Type} (label : String) : Except String α → IO Unit
  | .ok _ => throw (IO.userError s!"unexpected acceptance: {label}")
  | .error _ => pure ()

private def checkStorage : IO Unit := do
  let good := fun (h : Heap) => decide (Paid h 1 19480 (state 7) 77)
  let wrapped : Heap := fun i => if i < PRIME then none else sample 19480 7 (i-PRIME)
  unless good (sample 19480 7) && good wrapped && good (both 7 7) do
    throw (IO.userError "valid lifts refused")
  if good (fun _ => none) || good (both 7 8) || good (both 8 7) then
    throw (IO.userError "missing or contradictory lift")
  -- With the largest legal displacement a wrapped lift is just possible.
  unless lifts op 32759 == [32759,32759+PRIME] && lifts op 32760 == [32760] do
    throw (IO.userError "System address boundary")
  for i in [1,2,3,4,5,6,7] do
    for bad in [none,some 19] do
      let altered := fun a => if a == i then bad else sample 19480 7 a
      if good altered then throw (IO.userError s!"altered storage record at {i}")
  if decide (Paid (sample 19479 7) 1 19479 (state 7) 77) ||
      decide (Paid (sample (2^64) 7) 1 (2^64) (state 7) 77) ||
      decide (Paid (sample 19480 7) 1 19480 (state 7) 78) ||
      decide (Paid (sample 19480 (Felt.ofNat' (2^128))) 1 19480 (state (Felt.ofNat' (2^128))) 77) then
    throw (IO.userError "invalid budget, storage view or u128")

-- The code begins at one and the seven entry cells follow word 1172.
-- The two sentinels are the final AP. The only builtin is range_check.
private def image (c : Casm) (b : Nat) (v ptr : Felt) : Array Felt := Id.run do
  let g := incoming b
  let rest := Felt.ofNat' (b-19480)
  let read := Felt.ofInt op.selector
  let stack : Array Felt := #[1210,initial b,1250,1270,1270,1197,1197,
    1,g,0,0,slot,read,0,v,1,rest,ptr,1212,left b,1257,0,ptr,ptr+1]
  let sys : Array Felt := #[read,g,0,slot,rest,0,v]
  let cells := #[0] ++ c.bytecode.map Felt.ofInt ++ stack ++ Array.replicate 53 0 ++ sys ++ Array.replicate 75 0
  let cells := (cells.set! 1210 g).set! 1211 v
  return if ptr.val < cells.size then cells.set! ptr.val v else cells

private def trials {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (proof : Verified p c cert md r) : IO Unit := do
  unless c.bytecode.size == 1172 do throw (IO.userError "counter image size")
  for (b,v) in [(19480,7),(20999,0),(2^64-1,Felt.ofNat' (2^128-1))] do
    let check := proof.run 1210 1250 1270 b (state v) 77
    for ptr in [1300,1310] do
      let mem := image c b v ptr
      let ⟨(_,t),_⟩ ← IO.ofExcept (check mem 27)
      unless (stackRef 6).eval (Automatic.memoryAt mem) t ==
          some [1212,Felt.ofNat' (b-17840),1257,0,ptr,ptr+1] && mem[ptr.val]? == some v do
        throw (IO.userError "wrong public result")
    let orig := image c b v 1300
    reject "short trace" (check orig 26)
    reject "range cell" (check (orig.set! 1211 (v+1)) 27)
    reject "wrong storage key" (check (orig.set! 1253 0) 27)
    reject "misreported gas" (check (orig.set! 1254 (Felt.ofNat' (b-19479))) 27)
    reject "wrong returned word" (check (orig.set! 1300 (v+1)) 27)
    reject "wrong loaded code" (check (orig.set! 1 0) 27)
  -- Automatic.memoryAt is total with default zero. An unbacked cell can
  -- therefore return zero in the VM model. The finite client rejects it.
  let outside := image c 19480 0 2000
  discard <| IO.ofExcept (Automatic.machineRun p c cert md entry outside 27
    [[1210],[initial 19480],[1250],[1270,1270]] r)
  reject "zero outside the image" (proof.run 1210 1250 1270 19480 (state 0) 77 outside 27)
  let wrong := image c 19480 7 1300
  reject "wrong owner" (proof.run 1210 1250 1270 19480 (state 7) 78 wrong 27)
  reject "wrong storage view" (proof.run 1210 1250 1270 19480 (state 8) 77 wrong 27)
  reject "nonempty calldata" (proof.run 1210 1250 1270 19480 (state 7) 77 (wrong.set! 1177 1271) 27)

private def declarations (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : IO Unit := do
  let probe := fun label q => reject label (verify q c cert md)
  let bad := fun i st => {p with stmts := p.stmts.set! i st}
  reject "wrong refund" (verify p c cert {md with gas := (33,1639)::md.gas})
  reject "wrong withdrawal" (verify p c cert {md with gas := (1,4479)::md.gas})
  reject "changed bytecode" (verify p {c with bytecode := c.bytecode.set! 0 0} cert md)
  reject "partial certificate" (verify p c {cert with complete := false} md)
  probe "wrong address for input" (bad 27 (.invoke 23 [5,2,20,21] [⟨none,[22,23,24]⟩,⟨some 57,[25,26,27]⟩]))
  probe "wrong narrow branch" (bad 30 (.invoke 25 [4,24] [⟨some 47,[28,29]⟩,⟨none,[30,31,32]⟩]))
  probe "wrong append" (bad 36 (.invoke 29 [34,35] [⟨none,[36]⟩]))
  probe "wrong return order" (bad 46 (.ret [28,23,33,41]))
  probe "copyable linear array" {p with declared := p.declared.map fun (n,flags) =>
    (n,if n == 32 then [true,true,true,false] else flags)}
  probe "wrong declared gas" {p with types := p.types.map fun (n,t) =>
    (n,if n == 45 then {t with generic := "felt252"} else t)}
  probe "same-width wrong store" (bad 45 (.invoke 10 [41] [⟨none,[41]⟩]))

private def read (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

/-- Use the ordinary fresh original counter artifacts, without a second VM build. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected counter certificate directory")
  let p ← IO.ofExcept (Sierra.parse (← read (dir ++ "/sierra.json")))
  let c ← IO.ofExcept (Casm.parse (← read (dir ++ "/casm.json")))
  let cert ← IO.ofExcept (Cert.parse (← read (dir ++ "/cert.json")))
  let j ← read (dir ++ "/gas.json")
  let rows ← IO.ofExcept (j.getObjValAs? (Array Lean.Json) "gas")
  let gas ← IO.ofExcept (rows.toList.mapM fun r => do
    pure ((← r.getObjValAs? Nat "statement"), (← r.getObjValAs? Nat "amount")))
  unless (gas.map Prod.fst).Nodup && (j.getObjVal? "token_usages").isOk == false do
    throw (IO.userError "unexpected counter gas input")
  let md : Meta := {gas}
  let ⟨_,proof⟩ ← IO.ofExcept (verify p c cert md)
  checkStorage
  trials proof
  declarations p c cert md
  IO.println "paid getter: six 28-step stock executions and negative controls passed"

#print axioms mem_lifts
#print axioms Paid.of_handler
#print axioms Paid.syscall
#print axioms Paid.balance
#print axioms getter
#print axioms verify
#print axioms Verified.sierra
#print axioms Verified.realizable
#print axioms Verified.placed
#print axioms Verified.public_iff
#print axioms Verified.run
#print axioms conflicting
