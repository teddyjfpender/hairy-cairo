import HairyCairoChecker.SierraCasm.AutomaticRun

/-!
# Building a run by computation

A validator has a memory and wants a run in it. The tactic `derive_assertions` follows the instruction table
from one state to another with `Along.step` and leaves, for each step, only the equation that the instruction
asserts. The memory may be symbolic: the control flow has to be concrete, and the fetch and the decoding are
checked against the memory. If a step cannot be computed, the tactic fails.

`run` states the obligations of all steps as one proposition. The tactics go step by step instead, because that
keeps each state small.
-/

namespace HairyCairoChecker.Source.Construct

open HairyCairoSpec HairyCairoSpec.Casm

-- Index immediates as non-instruction positions. Actual fetch and decode
-- remain obligations against the original unmodified memory.
private def fetch (code : List Instr) (pc : Nat) : Option Instruction :=
  let entries := code.flatMap fun op =>
    let i := op.repr.1
    if i.size = 1 then [some i] else [some i,none]
  (none :: entries)[pc]?.join

private def next (code : List Instr) (mem : Memory) (s : Registers) :
    Option {q : Registers × Prop // q.2 → Step mem s q.1} := do
  let some i := fetch code s.pc | none
  let w := Felt.ofInt (encode i)
  if he : i.opcodeExtension = .stone then
    let ⟨d,hd⟩ ← (addr (s.base i.dstRegister) i.off0.val).attach
    let ⟨a,ha⟩ ← (addr (s.base i.op0Register) i.off1.val).attach
    let ⟨x,hx⟩ ← (mem d).attach
    let ⟨y,hy⟩ ← (mem a).attach
    let ⟨b,hb⟩ ← (op1Address i s y).attach
    let ⟨z,hz⟩ ← (mem b).attach
    let o : Operands := ⟨x,y,z,computeRes i.res y z⟩
    let ⟨pc,hp⟩ ← (nextPc i s o).attach
    let ⟨ap,hq⟩ ← (nextAp i s o).attach
    return ⟨(⟨pc,ap,nextFp i s o⟩, mem s.pc = some w ∧ decode w.val = some i ∧ opcodeHolds i s o),fun ok =>
      .mk (o := o) ok.1 ok.2.1 (by simp [extensionHolds,he]) hd ha hx hy hb hz
        (by simp [vmRes,he,o]) ok.2.2 hp hq rfl⟩
  else none

/-- Expose the remaining assertion and final state check for a single instruction. -/
def one (code : List Instr) (mem : Memory) (s t : Registers) : {q : Prop // q → Step mem s t} :=
  match next code mem s with
  | none => ⟨False,False.elim⟩
  | some ⟨(u,p),h⟩ => ⟨p ∧ u = t,fun ok => ok.2 ▸ h ok.1⟩

/-- Follow exactly the requested number of instructions. Every intermediate
state must be live, all assertions must hold and the end registers must agree. -/
def run (code : List Instr) (mem : Memory) (live : Registers → Prop) (t : Registers) :
    (n : Nat) → (s : Registers) → {q : Prop // q → RunS mem live n s t}
  | 0,s => ⟨s = t,fun h => h ▸ RunS.done s⟩
  | n+1,s =>
    match next code mem s with
    | none => ⟨False,False.elim⟩
    | some ⟨(u,p),h⟩ =>
      let tail := run code mem live t n u
      ⟨live s ∧ p ∧ tail.val,fun ok => .step ok.1 (h ok.2.1) (tail.property ok.2.2)⟩

/-- A live run that is derived from an instruction table. The table is a parameter of the goal, so that
a tactic elaborates it only once. -/
def Along (_ : List Instr) (mem : Memory) (live : Registers → Prop) (n : Nat) (s t : Registers) : Prop :=
  RunS mem live n s t

theorem along (code : List Instr) {mem : Memory} {live : Registers → Prop} {n : Nat} {s t : Registers}
    (path : Along code mem live n s t) : RunS mem live n s t := path

/-- Follow one instruction. The state must be live, and its successor and the three obligations of
the step come from the instruction table. -/
theorem Along.step {code : List Instr} {mem : Memory} {live : Registers → Prop} {n : Nat}
    {s t u : Registers} {p : Prop} (found : (next code mem s).map (·.val) = some (u,p)) (alive : live s)
    (ok : p) (rest : Along code mem live n u t) : Along code mem live (n+1) s t := by
  obtain ⟨⟨_,h⟩,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact RunS.step alive (h ok) rest

/-- Width-indexed builders repeat one instruction block. -/
def «repeat» (n : Nat) (block : List Instr) : List Instr := (List.replicate n block).flatten

theorem repeat_zero (block : List Instr) : «repeat» 0 block = [] := rfl

theorem repeat_succ (n : Nat) (block : List Instr) :
    «repeat» (n+1) block = block ++ «repeat» n block := by
  simp [«repeat»,List.replicate_succ]

theorem repeat_length (n : Nat) (block : List Instr) :
    («repeat» n block).length = n * block.length := by
  induction n with
  | zero => simp [repeat_zero]
  | succ n ih => rw [repeat_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

/-- The definitional side conditions of a decoded step, in their historical order. -/
macro "hc_core" : tactic =>
  `(tactic| first
    | rfl
    | exact True.intro
    | exact And.intro rfl rfl
    | exact congrArg some (Fin.zero_add _)
    | exact congrArg some (Refine.CairoPrime.sub_add _ _))

/-- One side-condition procedure for layout families: the definitional
cases, then decidable and linear arithmetic over symbolic offsets. -/
macro "hc_side" : tactic => `(tactic| first | hc_core | decide | omega)

/-- Follow the instructions to the end of the run. The opcode equations remain, in execution order.
The registers are evaluated before each instruction. Otherwise each state contains the computation of
all states before it. -/
macro "derive_assertions " code:term : tactic =>
  `(tactic| (
    apply Construct.along $code
    repeat
      conv => enter [5]; whnf
      conv => enter [5, 1]; whnf
      conv => enter [5, 2]; whnf
      conv => enter [5, 3]; whnf
      refine Construct.Along.step rfl (of_decide_eq_true rfl) (And.intro rfl (And.intro rfl ?_)) ?_
      rotate_left
    exact RunS.done _))

/-- Discharge straight-line executions using the decoded successors. The
caller supplies only additional arithmetic rules for non-definitional equalities. -/
macro "derive_casm " code:term " using " law:tacticSeq : tactic =>
  `(tactic| (derive_assertions $code) <;> first | $law | hc_core)

/-- The family template: follow the builder's code with symbolic offsets and
discharge every side condition with `hc_side`. -/
macro "derive_family " code:term : tactic => `(tactic| (derive_assertions $code) <;> hc_side)

/-- Check a final restoring step from the program words and memory. -/
macro "derive_ret " code:term : tactic =>
  `(tactic| (
    apply (Construct.one $code _ _ _).property
    exact And.intro (And.intro rfl (And.intro rfl True.intro)) rfl))

end HairyCairoChecker.Source.Construct
