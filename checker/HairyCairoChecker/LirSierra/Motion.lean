import HairyCairoChecker.LirSierra

/-! # Logical value transfers in replayed Lowered executions

Every placement step consumes the operands in the reconstructed frame,
performs a value transfer and continues under its actual result bindings.
The statement is identified by the implementation selected from the
checked program. A label on a witness cannot stand in for that identity.
The same inversion principle gives exact integer results for the
three arithmetic operations implemented by field operations. -/

namespace HairyCairoChecker.LirSierra

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Core.Lir
open HairyCairoSpec.Sierra (RunContext ExecSem felt252BinOp)

private theorem invoked {code : Code} {h : RunContext} {g : Scope} {i : Point}
    {s : Store} {vs : List Refine.Value} {sem : ExecSem}
    {args : List Binder} {edges : List (Point × List Binder)}
    (located : code g i = some (.apply sem args edges))
    (run : Returns code h g i s vs) :
    ∃ b ins outs dst xs, read s args = some ins ∧ (sem h).pre ins ∧ (sem h).rel b ins outs ∧
      edges[b]? = some (dst,xs) ∧ outs.length = xs.length ∧
      Returns code h g dst (assign (consume s args) xs outs) vs := by
  cases run with
  | finish here _ =>
    rw [located] at here
    cases Option.some.inj here
  | call here _ _ _ _ =>
    rw [located] at here
    cases Option.some.inj here
  | apply here got pre rel dest len next =>
    rw [located] at here
    cases here
    exact ⟨_,_,_,_,_,got,pre,rel,dest,len,next⟩

/-- Logical effects of placement. These describe values without any
commitment to a stack address, AP delta or machine implementation. -/
inductive Motion where
  /-- Reassign a value, e.g. by materializing it. -/
  | move
  /-- Preserve the original and produce its copy or snapshot. -/
  | share
  /-- Consume an unused, droppable value. -/
  | release
  /-- Create an uninitialized local, recording only its width. -/
  | reserve (cells : Nat)
  /-- Replace uninitialized cells with the operand of the same width. -/
  | write
  /-- Control flow or frame finalization with no operands. -/
  | control
  /-- Preserve the entire operand tuple, including the empty tuple. -/
  | preserve

/-- The named logical transfer performed before following the sole
continuation. A reservation specifies no value for uninitialized memory.
Writing the local depends only on the width of that reservation. -/
def Motion.transfers (kind : Motion) (ins outs : List Refine.Value) : Prop :=
  match kind with
  | .move => ∃ x, ins = [x] ∧ outs = [x]
  | .share => ∃ x, ins = [x] ∧ outs = [x,x]
  | .release => (∃ x, ins = [x]) ∧ outs = []
  | .reserve n => ins = [] ∧ ∃ slot, outs = [slot] ∧ slot.length = n
  | .write => ∃ slot x, ins = [slot,x] ∧ slot.length = x.length ∧ outs = [x]
  | .control => ins = [] ∧ outs = []
  | .preserve => outs = ins

/-- A logical transfer of values followed by the remainder of the
execution. The operation has no access to the external run context. -/
def AfterMotion (which : Motion) (code : Code) (h : RunContext) (g : Scope)
    (s : Store) (args : List Binder) (edges : List (Point × List Binder))
    (vs : List Refine.Value) : Prop :=
  ∃ ins outs dst names, read s args = some ins ∧ which.transfers ins outs ∧
    edges[0]? = some (dst,names) ∧ outs.length = names.length ∧
    Returns code h g dst (assign (consume s args) names outs) vs

/-- Peel off a placement instruction. In particular the continuation
receives its result under the actual outgoing bindings, even when a
name is reused after consumption. -/
theorem motion_step {code : Code} {h : RunContext} {g : Scope} {i : Point}
    {s : Store} {vs : List Refine.Value} {sem : ExecSem} {which : Motion}
    {args : List Binder} {edges : List (Point × List Binder)}
    (located : code g i = some (.apply sem args edges))
    (law : ∀ b ins outs, (sem h).pre ins → (sem h).rel b ins outs →
      b = 0 ∧ which.transfers ins outs)
    (run : Returns code h g i s vs) : AfterMotion which code h g s args edges vs := by
  obtain ⟨b,ins,outs,dst,xs,got,pre,rel,dest,len,next⟩ := invoked located run
  obtain ⟨rfl,effect⟩ := law b ins outs pre rel
  exact ⟨ins,outs,dst,xs,got,effect,dest,len,next⟩

/-- Registry operations implementing the logical effects of placement.
Both snapshot creation and a duplicating copy use the duplicate relation.
Tracking operations can forget AP references but leave the cells alone. -/
inductive Implements : Impl → Motion → Prop where
  /-- Assign a different name. -/
  | rename : Implements .rename .move
  /-- Assign a fresh stack position. -/
  | materialize : Implements .storeTemp .move
  /-- Copy or snapshot. -/
  | share : Implements .dup .share
  /-- Drop an unused value. -/
  | release : Implements .drop .release
  /-- Reserve a slot in the fixed frame. -/
  | allocate (slot n : Nat) : Implements (.allocLocal slot n) (.reserve n)
  /-- Discard the placeholder and preserve the stored operand. -/
  | write : Implements .storeLocal .write
  /-- Finish the stack frame. -/
  | seal (k : Nat) : Implements (.finalizeLocals k) .control
  /-- Align branch targets. -/
  | align (k : Nat) : Implements (.branchAlign k) .control
  /-- Transfer control without changing values. -/
  | jump : Implements .jump .control
  /-- Includes enable and disable tracking. -/
  | preserve : Implements .passthrough .preserve
  /-- Invalidate AP references. -/
  | revoke : Implements .revokeAp .preserve

private theorem Implements.effect {impl : Impl} {which : Motion}
    (move : Implements impl which) (h : RunContext) (b : Nat) (ins outs : List Refine.Value)
    (pre : (impl.sem h).pre ins) (rel : (impl.sem h).rel b ins outs) :
    b = 0 ∧ which.transfers ins outs := by
  cases move with
  | write =>
    obtain ⟨slot,x,rfl,len⟩ := pre
    obtain ⟨rfl,u,y,same,rfl⟩ := rel
    simp only [List.cons.injEq, and_true] at same
    obtain ⟨rfl,rfl⟩ := same
    exact ⟨rfl,_,_,rfl,len,rfl⟩
  | _ => exact rel

private theorem Implements.meaning {impl : Impl} {which : Motion}
    {p : V1.Sierra} {md : Meta} {i : Nat} {args : List Nat} {brs : List SBranch}
    (move : Implements impl which) (src : sourceAt p md i = some (impl,args,brs)) :
    strictMeaning p md i = some (.invoke impl.sem args (branchTargets i brs)) := by
  have regular := meaning_of_sourceAt src
  cases move <;>
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src, regular]

/-- At any reached placement instruction, the lowered execution can
take just the corresponding logical transfer and continue with the same
return values. The operation and its operands are resolved from the
checked Sierra and metadata. No placement reason is taken on trust. -/
theorem placement {lir sierra witness : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra witness lh sh = .ok v) {md : Meta}
    {impl : Impl} {which : Motion} {i : Nat} {args : List Nat} {brs : List SBranch}
    (move : Implements impl which) (src : sourceAt v.target md i = some (impl,args,brs))
    {h : RunContext} {g : Core.Lir.Scope} {s : Core.Lir.Store} {vs : List Refine.Value}
    (run : Core.Lir.Returns (v.code md) h g (v.source.layout.point i) s vs) :
    AfterMotion which (v.code md) h g s (Core.Lir.names g args)
      ((branchTargets i brs).map fun e => (v.source.layout.point e.1,Core.Lir.names g e.2)) vs := by
  refine motion_step (sem := impl.sem) ?_ (move.effect h) run
  unfold Translation.code
  rw [exact_image ok]
  simp only [Core.Lir.resolve, Core.Lir.Layout.point, move.meaning src]

/-- Concrete registry operation used for each bounded instruction. -/
def arithmeticOp : BoundedOp → Refine.CellOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- A reached arithmetic statement binds exactly its mathematical result.
The checked interval makes this the unique decoding of its result cell.
This statement explicitly needs the values of the two typed inputs. -/
theorem bounded_execution {lir sierra witness : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra witness lh sh = .ok v) {md : Meta}
    (op : BoundedOp) {i : Nat} {args : List Nat} {brs : List SBranch}
    (src : sourceAt v.target md i = some (.feltBinOp (arithmeticOp op),args,brs))
    {h : RunContext} {g : Scope} {s : Store} {vs : List Refine.Value}
    {a b : Interval} {x y : Int} (hx : a.contains x) (hy : b.contains y)
    (valid : (op.image a b).valid = true)
    (operands : read s (names g args) = some [[Felt.ofInt x],[Felt.ofInt y]])
    (run : Returns (v.code md) h g (v.source.layout.point i) s vs) :
    let value := Felt.ofInt (op.onInt x y)
    let targets := (branchTargets i brs).map fun e => (v.source.layout.point e.1,names g e.2)
    ∃ dst result, targets[0]? = some (dst,[result]) ∧
      (Representation.bounded (op.image a b)).realizes [value] ∧
      (∀ n, (op.image a b).contains n → value = Felt.ofInt n → n = op.onInt x y) ∧
      Returns (v.code md) h g dst (assign (consume s (names g args)) [result] [[value]]) vs := by
  have law : (Impl.feltBinOp (arithmeticOp op)).sem = fun _ => felt252BinOp op.onCell := by
    cases op <;> rfl
  have regular := meaning_of_sourceAt src
  have statement : strictMeaning v.target md i = some
      (.invoke (fun _ => felt252BinOp op.onCell) args (branchTargets i brs)) := by
    rw [← law]
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src, regular]
  have located : v.code md g (v.source.layout.point i) = some
      (.apply (fun _ => felt252BinOp op.onCell) (names g args)
        ((branchTargets i brs).map fun e => (v.source.layout.point e.1,names g e.2))) := by
    unfold Translation.code
    rw [exact_image ok]
    simp only [Core.Lir.resolve, Layout.point, statement]
  obtain ⟨branch,ins,outs,dst,xs,got,_,rel,dest,len,next⟩ := invoked located run
  rw [operands] at got
  cases got
  obtain ⟨rfl,rfl,realized,unique⟩ := op.result hx hy valid rel
  obtain ⟨result,rfl⟩ := List.length_eq_one_iff.mp len.symm
  refine ⟨dst,result,dest,realized,?_,next⟩
  intro n hn eq
  exact unique n hn (by rw [eq])

end HairyCairoChecker.LirSierra
