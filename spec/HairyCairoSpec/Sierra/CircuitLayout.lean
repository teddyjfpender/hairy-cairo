/-! # Arithmetic circuit layout in Sierra 2.22.0

The type graph supplies all indices and gate operations. Scan output
roots and binary operands from right to left, emitting each gate once,
after its dependencies. Slot zero is the identity. Inputs are followed
by their reduced copies, then by computed values. Each slot has four
limbs. The descriptor lists additions before multiplications.
-/

namespace HairyCairoSpec.Sierra.Circuit

/-- The supported type declarations of the arithmetic circuit graph. -/
inductive Gate where
  /-- Raw input with a zero-based input number. -/
  | input (index : Nat)
  /-- Modular sum of two predecessor gates. -/
  | add (x y : Nat)
  /-- Modular difference. -/
  | sub (x y : Nat)
  /-- Modular product. -/
  | mul (x y : Nat)
  /-- Modular inverse. -/
  | inv (x : Nat)
  deriving DecidableEq, Repr

/-- Slots constrained by a single modular builtin equation. -/
structure Triple where
  /-- First operand. -/
  a : Nat
  /-- Second operand. -/
  b : Nat
  /-- Result. -/
  c : Nat
  deriving DecidableEq, Repr

/-- The gates and their resolved indices, prior to serialization. -/
structure Layout where
  /-- Number of distinct raw input positions. -/
  inputs : Nat
  /-- Final slot of each gate, including the reduced inputs. -/
  positions : List (Nat × Nat) := []
  /-- Addition equations ordered as in the descriptor. -/
  adds : List Triple := []
  /-- Multiplication equations, including the reductions. -/
  muls : List Triple := []
  deriving DecidableEq, Repr

/-- First word after the raw inputs. -/
def Layout.inputEnd (l : Layout) : Nat := 4 * (1 + l.inputs)

/-- Total width of the values buffer in 96-bit cells. -/
def Layout.cells (l : Layout) : Nat := l.inputEnd + 4 * l.positions.length

/-- Find the four-cell output belonging to the given gate. -/
def Layout.offset (l : Layout) (gate : Nat) : Option Nat :=
  (l.positions.lookup gate).map (4 * ·)

/-- The descriptor stores offsets in cells. -/
def Triple.words (t : Triple) : List Int := [4 * t.a, 4 * t.b, 4 * t.c]

/-- Contents of the data segment following its RET instruction. -/
def Layout.words (l : Layout) : List Int := (l.adds ++ l.muls).flatMap Triple.words

theorem Layout.wordCount (l : Layout) : l.words.length = 3 * (l.adds.length + l.muls.length) := by
  rw [← List.length_append]
  generalize eq : l.adds ++ l.muls = ts
  unfold words
  rw [eq]
  clear eq
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h : t.words.length = 3 := rfl
    omega

/-- Stack frames distinguish entry from exit to reject cycles while
allowing repeated references to a completed subtree. -/
private inductive Visit where
  | enter (id : Nat)
  | leave (id : Nat)

/-- Reverse postorder and the input-number to type-id mapping. -/
private structure Order where
  done : List Nat := []
  inputs : List (Nat × Nat) := []

private def walk (gate : Nat → Option Gate) :
    Nat → List Visit → List Nat → Order → Option Order
  | _, [], _, order => some order
  | 0, _ :: _, _, _ => none
  | fuel+1, .leave id :: stack, active, order =>
    walk gate fuel stack active.tail { order with done := id :: order.done }
  | fuel+1, .enter id :: stack, active, order => do
    if id ∈ order.done then walk gate fuel stack active order
    else
      guard (id ∉ active)
      let next := Visit.leave id :: stack
      let path := id :: active
      match ← gate id with
      | .input i =>
        guard ((order.inputs.lookup i).isNone)
        walk gate fuel next path { order with inputs := (i,id) :: order.inputs }
      | .inv x => walk gate fuel (.enter x :: next) path order
      | .add x y | .sub x y | .mul x y =>
        walk gate fuel (.enter y :: .enter x :: next) path order

private def reduceInput (inputs : List (Nat × Nat)) (l : Layout) (i : Nat) : Option Layout := do
  let id ← inputs.lookup i
  let p := 1 + l.inputs + i
  return { l with positions := (id,p) :: l.positions, muls := ⟨0, 1+i, p⟩ :: l.muls }

private def place (gate : Nat → Option Gate) (l : Layout) (id : Nat) : Option Layout := do
  let slot := 1 + l.inputs + l.positions.length
  let pos := fun i => l.positions.lookup i
  let next := { l with positions := (id,slot) :: l.positions }
  match ← gate id with
  | .input _ => return l
  | .add x y => return { next with adds := ⟨← pos x, ← pos y, slot⟩ :: l.adds }
  | .sub x y => return { next with adds := ⟨slot, ← pos y, ← pos x⟩ :: l.adds }
  | .mul x y => return { next with muls := ⟨← pos x, ← pos y, slot⟩ :: l.muls }
  | .inv x => return { next with muls := ⟨slot, ← pos x, 0⟩ :: l.muls }

/-- Every first visit adds one exit and at most two dependencies to
the stack. Use the declaration count as an upper bound on first visits.
Looking up every index below the number of inputs rejects gaps. -/
def layout (gate : Nat → Option Gate) (count : Nat) (roots : List Nat) : Option Layout := do
  let todo := roots.reverse.map Visit.enter
  let order ← walk gate (roots.length + 3*count) todo [] {}
  let n := order.inputs.length
  guard (0 < n)
  let initial ← (List.range n).foldlM (reduceInput order.inputs) { inputs := n }
  let l ← order.done.reverse.foldlM (place gate) initial
  return { l with adds := l.adds.reverse, muls := l.muls.reverse }

private def sample (xs : List Gate) (roots : List Nat) :=
  layout (fun id => xs[id]?) xs.length roots

-- Rightmost result first. The shared difference has one slot.
#guard (sample [.input 0, .input 1, .sub 0 1, .inv 2, .mul 2 0] [3,4]).map Layout.words ==
  some [20,16,12, 0,4,12, 0,8,16, 20,12,24, 28,20,0]
#guard (sample [.input 0, .inv 1] [0,1]).isNone
#guard (sample [.input 1] [0]).isNone
#guard (sample [.input 0, .input 0] [0,1]).isNone
#guard (sample [.input 0, .add 0 2] [1]).isNone

end HairyCairoSpec.Sierra.Circuit
