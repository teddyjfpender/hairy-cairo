import HairyCairoChecker.Source.SymbolicTrace

/-! # Closed callers composed from the frames of verified callees

A closed caller (for example `main` with literal operands) is replayed as one
concrete symbolic plan. Its frame is *proposed* here by walking the caller's
own straight-line code and, at each `call`, inserting the frame and range
cells that the callee's law computes from the actual argument cells.

This walk carries no authority. `SymbolicTrace.verify` replays the resulting
plan instruction by instruction, including every instruction of every callee
and every range cell, and `DirectCall.verify` rechecks each call site.
-/

namespace HairyCairoChecker.Source.Composite

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoChecker.V1 SymbolicTrace

/-- A callee whose frame is supplied by a law, keyed by its certified offset. -/
structure Callee where
  /-- Certified entry offset in machine words. -/
  offset : Nat
  /-- Number of argument cells; the first is the range pointer. -/
  arity : Nat
  /-- From the argument cells: frame cells, range cells (the first `live` of
  them consumed, the rest reserved), `live`, and instructions before RET. -/
  body : List Felt → Option (List Felt × List Felt × Nat × Nat)

private structure State where
  mem : Array (Option Felt)
  rc : Array (Option Felt)
  pc : Nat
  ap : Nat
  fp : Nat
  steps : Nat
  calls : List (Nat × List Felt) := []

private def read (base : Nat) (q : State) (a : Nat) : Option Felt :=
  if a < base then q.mem[a]?.join else q.rc[a - base]?.join

private def write (base : Nat) (q : State) (a : Nat) (v : Felt) : Option State :=
  if a < base then
    if a < q.mem.size then some {q with mem := q.mem.set! a (some v)} else none
  else
    if a - base < q.rc.size then some {q with rc := q.rc.set! (a - base) (some v)} else none

private def reserve (base : Nat) (q : State) (a : Nat) (v : Felt) : Option State :=
  match read base q a with
  | some _ => some q
  | none => write base q a v

private def fill (base : Nat) (start : Nat) (live : Nat) : State → List (Nat × Felt) → Option State
  | q, [] => some q
  | q, (k, v) :: rest => do
    let q ← if k < live then write base q (start + k) v else reserve base q (start + k) v
    fill base start live q rest

private def place (base : Nat) (start : Nat) : State → List Felt → Option State
  | q, [] => some q
  | q, v :: rest => do place base (start + 1) (← write base q start v) rest

private def stepOnce (callees : List Callee) (base : Nat) (q : State) : Option (Option State) := do
  let w ← read base q q.pc
  let i ← decode w.val
  let s : Registers := ⟨q.pc, q.ap, q.fp⟩
  let d ← addr (s.base i.dstRegister) i.off0.val
  let a ← addr (s.base i.op0Register) i.off1.val
  match i.opcode with
  | .ret => none
  | .call =>
    guard (i.pcUpdate == .jumpRel && i.op1Addr == .imm)
    let imm ← read base q (q.pc + 1)
    let target := (q.pc + imm.val) % PRIME
    let callee ← callees.find? (fun e => e.offset + 1 == target)
    let args ← (List.range callee.arity).mapM fun k => read base q (q.ap + k - callee.arity)
    let (frame, cols, live, n) ← callee.body args
    let q ← write base q q.ap (Felt.ofNat' q.fp)
    let q ← write base q (q.ap + 1) (Felt.ofNat' (q.pc + i.size))
    let q ← place base (q.ap + 2) q frame
    let rc ← args.head?
    let q ← fill base rc.val live q (cols.zipIdx.map fun (v, k) => (k, v))
    let calls := q.calls ++ [(callee.offset, args)]
    let next : State := { q with pc := q.pc + i.size, ap := q.ap + 2 + frame.length, steps := q.steps + n + 2, calls := calls }
    return some next
  | .assertEq =>
    guard (i.pcUpdate == .regular)
    let op0 := read base q a
    let b ← op1AddressOf i.op1Addr s (op0.getD 0) i.off2.val
    let op1 := read base q b
    let res : Option Felt := match i.res, op0, op1 with
      | .op1, _, some y => some y
      | .add, some x, some y => some (x + y)
      | .mul, some x, some y => some (x * y)
      | _, _, _ => none
    let q ← match read base q d, res with
      | none, some v => write base q d v
      | some x, some v => if x = v then some q else none
      | some x, none => if i.res == .op1 && op1.isNone then write base q b x else none
      | none, none => none
    let ap ← match i.apUpdate with
      | .regular => some q.ap
      | .add1 => some (q.ap + 1)
      | .add2 => some (q.ap + 2)
      | .add => none
    let next : State := { q with pc := q.pc + i.size, ap := ap, steps := q.steps + 1 }
    return some next
  | .nop => none

private def run (callees : List Callee) (base root : Nat) : Nat → State → Option State
  | 0, _ => none
  | n + 1, q => do
    let w ← read base q q.pc
    let i ← decode w.val
    if i.opcode == .ret && q.fp == root then return q
    match ← stepOnce callees base q with
    | some q => run callees base root n q
    | none => none

/-- Propose the complete concrete plan of a closed caller at offset `o`,
with range cursor `base` (the value of its first argument cell), together
with the callee offset and argument cells of every call, in execution order. -/
def compose (c : V1.Casm) (o base : Nat) (args : List Felt) (outs : List Nat)
    (callees : List Callee) (fuel : Nat := 100000) : Option (Plan × List (Nat × List Felt)) := do
  let code := c.bytecode.toList.map Felt.ofInt
  let init : List (Option Felt) := (0 :: code ++ args ++ [0, 0]).map some
  let root := init.length
  guard (root < base)
  let mem := init.toArray ++ Array.replicate (base - root) none
  let q ← run callees base root fuel ⟨mem, Array.replicate base none, 1 + o, root, root, 0, []⟩
  let frame ← (List.range (q.ap - root)).mapM fun k => q.mem[root + k]?.join
  let top := (List.range q.rc.size).filter fun k => (q.rc[k]?.join).isSome
  let width := (top.getLast?.map (· + 1)).getD 0
  let columns := (List.range width).map fun k => (q.rc[k]?.join).getD 0
  let total := outs.sum
  guard (total ≤ frame.length)
  let lit := fun (xs : List Felt) => xs.map Term.lit
  let result := Sierra.splitBy outs (lit (frame.drop (frame.length - total)))
  let rcStart := root + frame.length
  guard (rcStart ≤ base)
  return (⟨args.map (fun x => [Term.lit x]), result, lit frame, lit columns, [], o, q.steps,
    base - rcStart⟩, q.calls)

end HairyCairoChecker.Source.Composite
