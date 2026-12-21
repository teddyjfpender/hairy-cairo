import HairyCairoChecker.SierraCasm.EntryRuns

/-! Independent controls for binding conservation and masked CPU replay. -/

open HairyCairoChecker.V1 HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Refine.MathArray

private def demand (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError ("ownership control failed " ++ label))

private def exampleProgram (xs : List Nat) : Sierra :=
  {types := [], libfuncs := [], stmts := #[.ret xs], sizes := [],
   funcs := [⟨42,0,[(0,0),(1,0)],[0,0]⟩]}

private def frames : IO Unit := do
  let test := fun xs => Linear.verify (exampleProgram xs) {} #[some [(0,[]),(1,[])]]
  demand (test [1,0] && !test [0] && !test [0,0] && !test [2,0]) "zero-sized returns"
  demand (!Linear.verify (exampleProgram [0,0]) {} #[some [(0,[]),(0,[])]]) "aliased names"
  let table := fun (i : Nat) => [[0,1],[1,2],[3,1],[4]][i]?
  let ok := Linear.row table 0 0 [0,1]
  let edge := fun xs ys => PStmt.invoke (fun _ => Sierra.identity) xs ys
  demand (ok (edge [0] [(1,[2]),(2,[3]),(0,[0])])) "diamond and cyclic edge"
  demand (!ok (edge [0] [(1,[2]),(2,[])])) "lost sibling result"
  demand (!ok (edge [0] [(1,[1])])) "overwriting a live name"
  demand (!ok (edge [0,0] [(1,[2])])) "double consumption"
  demand (ok (.call 3 [4] [0] [2])) "call"
  demand (!ok (.call 3 [4] [0] [3])) "continuation"
  demand (!ok (.call 3 [5] [0] [2])) "callee frame"
  let coupon := PStmt.call 3 [4] [0,7] [2]
  demand (Linear.row table 0 1 [0,1,7] coupon &&
    !Linear.row table 0 0 [0,1,7] coupon) "coupon arity"

private def isolation (x : Felt) : IO Unit := do
  let a := Felt.ofNat' Payload.address
  let image := (Array.replicate (Payload.address + 1) (0 : Felt))
    |>.setIfInBounds 1 (Felt.ofInt (encode appendInstr.repr.1))
    |>.setIfInBounds 2 x |>.setIfInBounds 5 a |>.setIfInBounds Payload.address x
  let mem := Automatic.memoryAt image
  let s : Registers := ⟨1,6,5⟩
  let some ⟨z,_⟩ := Automatic.hop mem s | throw (IO.userError "expected a real append")
  demand (Automatic.hop (Payload.mask mem) s).isNone "erased word"
  let t : Cert := ⟨.cairo219,true,0,[],[],#[]⟩
  let check := Payload.certify (exampleProgram [0,1]) ⟨none,#[],[]⟩ t {} image a
  demand (!(check none 1 s z).isOk && !(check (some x) 1 s z).isOk) "unpaired access"
  demand ((check none 0 s s).isOk && !(check (some x) 0 s s).isOk) "unused payload"

def main : IO Unit := do
  frames
  isolation 0
  isolation 19
  IO.println "Checked linear frames, calls, branch conservation and physical payload exclusion."
