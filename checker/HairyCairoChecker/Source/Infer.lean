import HairyCairoChecker.Source.SymbolicTrace

/-!
# Proposing the memory of a derived program

`propose` runs the loaded code on symbolic arguments. It guesses the cells that the code asserts and splits at
each branch, and gives a tree of frames (`Cover`). The search has no authority: the links, the padding and the
size of the frame are guesses. `Derive` replays the tree and checks all reads, writes, jumps and result widths.
-/

namespace HairyCairoChecker.Source.Infer

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Refine.Symbolic HairyCairoChecker.V1

/-- Generate independent symbols in ABI order, retaining zero-width groups. -/
def inputs (k : Nat) : List Nat → List (List Term)
  | [] => []
  | n :: ns => ((List.range n).map fun j => .atom (k+j)) :: inputs (k+n) ns

/-- Exactly two possibilities for every unresolved conditional. Leaves have
no authority to insert additional preconditions. -/
inductive Cover where
  /-- A proposed stack and a number of instructions preceding the outer RET. -/
  | leaf (frame : List Term) (steps : Nat)
  /-- A zero test followed by the two exhaustive continuations. -/
  | branch (x : Term) (zero nonzero : Cover)

/-- Search limits apply to the whole tree, including both sides of each fork.
The switch permits a rule-withholding experiment without changing replay. -/
structure Budget where
  /-- Maximum number of visited instructions. -/
  nodes : Nat := 4096
  /-- Maximum stack extent relative to the entry. -/
  stack : Nat := 16384
  /-- Permit multiplication assertions during synthesis. -/
  multiply : Bool := true

private structure Search where
  ip : Registers
  root : Nat
  cells : Array (Option Term)
  facts : List Fact := []
  steps : Nat := 0

private def read (q : Search) (a : Nat) : Option Term := q.cells[a]?.join

private def fits : Nat → List Term → Bool
  | _, [] => true
  | 0, _ => false
  | n+1, x :: xs =>
    match x with
    | .atom _ | .lit _ => fits n xs
    | .plus a b | .minus a b | .times a b => fits n (a :: b :: xs)

private def put (q : Search) (a : Nat) (v : Term) : Except String Search := do
  unless fits 4096 [v] do throw s!"expression expansion bound at cell {a}"
  unless q.root ≤ a && a < q.cells.size do throw s!"write outside frame at {a}"
  match read q a with
  | none => return {q with cells := q.cells.setIfInBounds a (some v)}
  | some x =>
    unless x = v do throw s!"inconsistent immutable cell {a}"
    return q

private def solve (b : Budget) (q : Search) (i : Instruction) (d a z : Nat) :
    Except String Search := do
  match i.opcode with
  | .call =>
    let q ← put q d (.lit (Felt.ofNat' q.ip.fp))
    put q a (.lit (Felt.ofNat' (q.ip.pc+i.size)))
  | .assertEq =>
    if !b.multiply && i.res == .mul then throw "missing rule assert_eq.mul"
    match read q d, read q a, read q z, i.res with
    | none, _, some v, .op1 => put q d v
    | none, some x, some y, .add => put q d (x.add y)
    | none, some x, some y, .mul => put q d (.times x y)
    | some x, none, some y, .add => put q a (.minus x y)
    | some x, _, none, .op1 => put q z x
    | some _, _, some _, .op1 | some _, some _, some _, _ => return q
    | _, _, _, _ => throw s!"unresolved assertion dst={d} op0={a} op1={z}"
  | _ => return q

private inductive Next where
  | stop (frame : List Term)
  | go (q : Search)
  | fork (x : Term) (left right : Search)

private def advance (b : Budget) (q : Search) : Except String Next := do
  let s := q.ip
  unless 0 < s.pc && s.pc < q.root - 2 && q.root ≤ s.ap && s.ap ≤ q.root + b.stack do
    throw "PC or AP outside search region"
  let some (.lit w) := read q s.pc | throw "symbolic instruction"
  let some i := decode w.val | throw "decode"
  unless i.opcodeExtension == .stone do throw "missing extension rule"
  if i.opcode == .ret && s.fp == q.root then
    return .stop ((q.cells.extract q.root s.ap).toList.map (·.getD (.lit 0)))
  let some d := addr (s.base i.dstRegister) i.off0.val | throw "dst address"
  let some a := addr (s.base i.op0Register) i.off1.val | throw "op0 address"
  let some ⟨z,_⟩ := address i s ((read q a).getD (.atom 0)) | throw "unresolved pointer"
  let next ← solve b q i d a z
  let image : Image := ⟨next.cells.map (·.getD (.lit 0)),q.facts⟩
  let step (facts : List Fact) : Except String Search := do
    let some ⟨t,_⟩ := Image.hop {image with facts} s
      | throw "cannot resolve assertion, jump, link or allocation"
    return { next with ip := t, facts, steps := q.steps+1 }
  if i.pcUpdate == .jnz then
    let some x := read next d | throw "branch needs an initialized condition"
    if (image.zero x).isNone then
      return .fork x (← step (.same x (.lit 0) :: q.facts)) (← step (.nonzero x :: q.facts))
  return .go (← step q.facts)

private def search (b : Budget) : Nat → Search → Except String (Cover × Nat)
  | 0, q => throw s!"PC {q.ip.pc-1}: missing termination bound"
  | n+1, q => do
    match ← (advance b q).mapError (fun e => s!"PC {q.ip.pc-1}: {e}") with
    | .stop frame => return (.leaf frame q.steps,1)
    | .go t =>
      let (c,k) ← search b n t
      return (c,k+1)
    | .fork x l r =>
      let (a,k) ← search b n l
      let (c,j) ← search b (n-k) r
      return (.branch x a c,1+k+j)
termination_by n _ => n
decreasing_by all_goals omega

/-- Derive a finite branch cover without arguments, witnesses or results from a producer. -/
def propose (c : V1.Casm) (offset : Nat) (args : List (List Term)) (b : Budget := {}) :
    Except String (Cover × Nat) := do
  if let (pc,_) :: _ := c.hints then throw s!"PC {pc}: missing hint rule"
  let code := c.bytecode.toList.map (Term.lit ∘ Felt.ofInt)
  let init := (Term.lit 0 :: code ++ args.flatten ++ [Term.lit 0,Term.lit 0]).map some
  let root := init.length
  let cells := init.toArray ++ Array.replicate (min b.stack (max 16 (c.bytecode.size * 4))) none
  search b b.nodes ⟨⟨1+offset,root,root⟩,root,cells,[],0⟩

end HairyCairoChecker.Source.Infer
