import HairyCairoSpec.Refine.Dynamic

/-! # Equation blocks for an inlined recursive subroutine

The coordinates in a block are measured from a fixed pair of origins.
In particular a block can refer to the arguments preceding its own AP.
Converting a coordinate to a cell reference subtracts the current offset
of the register, including all earlier increments within the block.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm

/-- Read the total extension of memory. Every equation below follows
from a successful read, independently of the default here. -/
def get (mem : Memory) (i : Nat) : Felt := (mem i).getD 0

theorem get_eq {mem : Memory} {i : Nat} {x : Felt} (h : mem i = some x) :
    get mem i = x := by simp [get, h]

/-- A coordinate in the AP window or FP window. -/
inductive Slot where
  /-- Offset in the stack window. -/
  | a (index : Nat)
  /-- Offset in the frame window. -/
  | f (index : Nat)
  deriving DecidableEq, Repr

/-- Create the actual reference at this instruction. -/
def Slot.ref (ao fo : Nat) : Slot → CellRef
  | .a i => ⟨.ap, (i : Int) - ao⟩
  | .f i => ⟨.fp, (i : Int) - fo⟩

/-- Position in the fixed window. -/
def Slot.pos (a f : Nat) : Slot → Nat
  | .a i => a + i
  | .f i => f + i

theorem Slot.read (r : Slot) (mem : Memory) (p a f ao fo : Nat) :
    (r.ref ao fo).read mem ⟨p, a+ao, f+fo⟩ = mem (r.pos a f) := by
  cases r <;> simp only [ref, pos, CellRef.read, CellRef.addr, Registers.base] <;>
    rw [addr_eq (by omega)] <;> simp only [Option.bind_some] <;> congr 1 <;> omega

/-- The equations use only these operand forms. -/
inductive Rhs where
  /-- Field constant. -/
  | imm (v : Int)
  /-- One cell. -/
  | copy (x : Slot)
  /-- Heap cell at or after a pointer. -/
  | atPtr (x : Slot) (k : Nat)
  /-- Heap cell preceding a pointer. -/
  | before (x : Slot) (k : Nat)
  /-- Field addition. -/
  | add (x y : Slot)
  /-- Field multiplication. -/
  | mul (x y : Slot)
  /-- Add a field constant. -/
  | addK (x : Slot) (k : Int)
  /-- Multiply by a field constant. -/
  | mulK (x : Slot) (k : Int)
  deriving DecidableEq, Repr

/-- Translate an operand into the VM instruction at these offsets. -/
def Rhs.emit (ao fo : Nat) : Rhs → ResOperand
  | .imm k => .imm k
  | .copy x => .deref (x.ref ao fo)
  | .atPtr x k => .doubleDeref (x.ref ao fo) k
  | .before x k => .doubleDeref (x.ref ao fo) (-(k : Int))
  | .add x y => .binOp .add (x.ref ao fo) (.deref (y.ref ao fo))
  | .mul x y => .binOp .mul (x.ref ao fo) (.deref (y.ref ao fo))
  | .addK x k => .binOp .add (x.ref ao fo) (.imm k)
  | .mulK x k => .binOp .mul (x.ref ao fo) (.imm k)

/-- The equation in window coordinates. A negative indirect offset
requires a sufficiently large pointer. -/
def Rhs.Fact (mem : Memory) (a f : Nat) (z : Felt) : Rhs → Prop
  | .imm k => z = Felt.ofInt k
  | .copy x => z = get mem (x.pos a f)
  | .atPtr x k => z = get mem ((get mem (x.pos a f)).val + k)
  | .before x k => k ≤ (get mem (x.pos a f)).val ∧ z = get mem ((get mem (x.pos a f)).val - k)
  | .add x y => z = get mem (x.pos a f) + get mem (y.pos a f)
  | .mul x y => z = get mem (x.pos a f) * get mem (y.pos a f)
  | .addK x k => z = get mem (x.pos a f) + Felt.ofInt k
  | .mulK x k => z = get mem (x.pos a f) * Felt.ofInt k

theorem Rhs.fact {r : Rhs} {ao fo p a f : Nat} {mem : Memory} {z : Felt}
    (h : (r.emit ao fo).eval mem ⟨p, a+ao, f+fo⟩ = some z) : r.Fact mem a f z := by
  cases r <;>
    simp only [emit, Fact, ResOperand.eval, DerefOrImm.eval, Slot.read, Option.map_eq_some_iff,
      Option.bind_eq_some_iff, Option.some.injEq, Operation.apply] at h ⊢
  · exact h.symm
  · exact (get_eq h).symm
  · obtain ⟨v, hv, i, hi, val⟩ := h
    rw [get_eq hv]
    rw [addr_eq (by omega)] at hi
    cases hi
    rw [← get_eq val]
    congr 1
  · obtain ⟨v, hv, i, hi, val⟩ := h
    rw [get_eq hv]
    simp only [addr] at hi
    split at hi
    · cases hi
    cases hi
    refine ⟨by omega, ?_⟩
    rw [← get_eq val]
    congr 1
    omega
  · obtain ⟨v, hv, w, hw, rfl⟩ := h; rw [get_eq hv, get_eq hw]
  · obtain ⟨v, hv, w, hw, rfl⟩ := h; rw [get_eq hv, get_eq hw]
  · obtain ⟨v, hv, w, rfl, rfl⟩ := h; rw [get_eq hv]
  · obtain ⟨v, hv, w, rfl, rfl⟩ := h; rw [get_eq hv]

/-- One equality assertion with its AP increment. -/
structure Eqn where
  /-- Cell constrained by this assertion. -/
  dst : Slot
  /-- Operand on the other side of the equality. -/
  src : Rhs
  /-- Whether the instruction increments AP. -/
  inc : Bool
  deriving DecidableEq, Repr

/-- The direct instruction encoding. -/
def Eqn.emit (e : Eqn) (ao fo : Nat) : Instr :=
  ⟨.assertEq (e.dst.ref ao fo) (e.src.emit ao fo), e.inc⟩

/-- Emit all the instructions, adjusting the AP base as we go. -/
def emit (fo : Nat) : Nat → List Eqn → List Instr
  | _, [] => []
  | ao, e :: es => e.emit ao fo :: emit fo (ao + incApBy e.inc) es

/-- Final AP offset. -/
def height : Nat → List Eqn → Nat
  | ao, [] => ao
  | ao, e :: es => height (ao + incApBy e.inc) es

/-- The facts established by all the assertions. -/
def Facts (mem : Memory) (a f : Nat) : List Eqn → Prop
  | [] => True
  | e :: es => e.src.Fact mem a f (get mem (e.dst.pos a f)) ∧ Facts mem a f es

/-- A terminating run through this fragment, bounded by the actual
64-bit AP condition on reachable states in the whole-program theorem. -/
structure Walk where
  /-- The write-once memory. -/
  mem : Memory
  /-- First state outside this invocation. -/
  stop : Registers
  /-- PC of the first word of the invocation. -/
  base : Nat
  /-- Length of the invocation in words. -/
  size : Nat
  /-- All instruction words have representable addresses. -/
  small : base + size < 2 ^ 64
  /-- The execution exits from the invocation. -/
  outside : ¬ InRange base size stop.pc
  /-- Common memory-totality premise. -/
  total : ∀ i, (mem i).isSome

/-- Remaining execution in this fragment. -/
def Walk.At (w : Walk) (n p a f : Nat) : Prop :=
  RunS w.mem (fun u => u.pc < w.base + w.size ∧ u.ap < 2 ^ 64)
    n ⟨w.base + p, a, f⟩ w.stop

theorem Walk.step {w : Walk} {n p a f : Nat} {i : Instr}
    (run : w.At n p a f) (inside : p < w.size) (valid : i.valid = true)
    (loaded : Loaded w.mem (w.base+p) i.words) :
    a < 2 ^ 64 ∧ ∃ m, n = m+1 ∧ ∃ u, i.Sem w.mem ⟨w.base+p,a,f⟩ u ∧
      RunS w.mem (fun x => x.pc < w.base + w.size ∧ x.ap < 2 ^ 64) m u w.stop := by
  have out := w.outside
  generalize hs : w.stop = stop at run out
  unfold Walk.At at run
  rw [hs] at run
  cases run with
  | done => exact absurd (show InRange w.base w.size (w.base+p) from ⟨by omega, by omega⟩) out
  | step h step rest => exact ⟨h.2, _, rfl, _, Instr.sem_of_step valid loaded step, rest⟩

/-- A block of assertions can be read from the actual run. -/
theorem Walk.block {w : Walk} {n p a f ao fo : Nat} {es : List Eqn}
    (run : w.At n p (a+ao) (f+fo))
    (inside : p + codeSize (emit fo ao es) ≤ w.size)
    (valid : (emit fo ao es).all Instr.valid = true)
    (loaded : Loaded w.mem (w.base+p) (wordsOf (emit fo ao es))) :
    ∃ m, n = m + es.length ∧ Facts w.mem a f es ∧
      w.At m (p + codeSize (emit fo ao es)) (a + height ao es) (f+fo) := by
  induction es generalizing n p ao with
  | nil => exact ⟨n, rfl, trivial, run⟩
  | cons e es ih =>
    simp only [emit, codeSize_cons, List.all_cons, Bool.and_eq_true] at inside valid ⊢
    obtain ⟨load, tail⟩ := loaded_cons.mp loaded
    obtain ⟨_, m, rfl, ⟨pc, ap, fp⟩, ⟨⟨v, hd, hv⟩, hp, ha, hf⟩, rest⟩ :=
      Walk.step run (by have := (e.emit ao fo).size_pos; omega) valid.1 load
    rw [Slot.read] at hd
    have fact := Rhs.fact hv
    rw [← get_eq hd] at fact
    have next : w.At m (p + (e.emit ao fo).size) (a + (ao + incApBy e.inc)) (f+fo) := by
      unfold Walk.At
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact (by rw [show pc = _ from hp, show ap = _ from ha, show fp = _ from hf] at rest; exact rest)
    rw [Nat.add_assoc] at tail
    obtain ⟨k, eq, facts, done⟩ := ih next (by omega) valid.2 tail
    rw [Nat.add_assoc] at done
    exact ⟨k, by simp [eq, Nat.add_assoc], ⟨fact, facts⟩, done⟩

end HairyCairoSpec.Refine.Squash
