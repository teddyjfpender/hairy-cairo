import HairyCairoSpec.Verify.FalconRounds

/-! # Deriving the Keccak-f[1600] reference tables

Check both lists used on the reference side of the public SHAKE
verification proof against their recurrence definitions. This removes
reliance on hand transcription of the two standard constant tables.
The release side continues to use the literal packed tables.
-/

namespace HairyCairoSpec.Verify.Falcon.Tables

open Rounds

/-! ## Standard rotation walk -/

/-- Starting at (1,0), visit the 24 non-origin positions by the pi
permutation. Step t uses the triangular number (t+1)(t+2)/2, modulo 64. -/
def rotationWalk : Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, table => table
  | n+1, x, y, t, table =>
    rotationWalk n y ((2*x + 3*y) % 5) (t+1)
      (table.set (x + 5*y) ((t+1)*(t+2)/2 % 64))

/-- Standard offset generation, with the origin left unrotated. -/
def rotations : List Nat := rotationWalk 24 1 0 0 (List.replicate 25 0)

/-- The 25 literal rho offsets used in the reference permutation are
exactly the standard sequence in linear lane order. -/
theorem rotations_eq : rotations = rhoOffsets := by decide +kernel

/-! ## Standard iota constant generation -/

/-- One update of the standard eight-bit constant generator. The high
bit selects the feedback term 0x71. -/
def nextByte (x : Nat) : Nat :=
  (2*x % 256) ^^^ (if x < 128 then 0 else 0x71)

/-- Read the low bit before each update. Successive bits of one round
constant occupy positions 0, 1, 3, 7, 15, 31 and 63. The second result
is the state for the next constant. -/
def gather : Nat → Nat → Nat × Nat
  | 0, x => (0, x)
  | n+1, x =>
    let z := gather n x
    (z.1 + (z.2 % 2) * 2^(2^n - 1), nextByte z.2)

/-- Continue the same eight-bit state across all rounds. -/
def collect : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x =>
    let z := gather 7 x
    z.1 :: collect n z.2

/-- The initial byte is one and 24 successive sets of seven bits are used. -/
def injections : List Nat := collect 24 1

set_option maxRecDepth 4096 in
/-- All 24 reference constants agree with the standard recurrence. -/
theorem injections_eq : injections = standardConstants := by decide +kernel

/-! ## End-to-end use of the generated reference values -/

/-- Standard pi with the source lane rotated by its generated offset. -/
def rotatePermute (s : State) : State := fun x y =>
  let col := x + 3 * y
  (s col x).rotateLeft ((rotations[col.val + 5*x.val]?).getD 64)

private theorem rotate_permute (s : State) : rotatePermute s = rhoPi s := by
  unfold rotatePermute
  rw [rotations_eq]
  rfl

/-- The ordinary round equations, using exclusively generated tables. -/
def generatedRound (n : Nat) (s : State) : State :=
  iota (BitVec.ofNat 64 ((injections[n]?).getD 0))
    (rows (rotatePermute (theta s)))

private theorem generated_round (n : Nat) (s : State) :
    generatedRound n s = standardRound (standardAt n) s := by
  rw [generatedRound, injections_eq, rotate_permute, standardRound, standardAt]

/-- Apply the first n rounds, starting at round zero. -/
def generated : Nat → State → State
  | 0, s => s
  | n+1, s => generatedRound n (generated n s)

/-- Equality up to every round boundary in the common 24-round schedule. -/
theorem reference_eq (n : Nat) (s : State) : generated n s = standardN n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [generated, generated_round, standardN, ih]

/-- The scalarized release permutation equals the ordinary 24-round
calculation even when both reference tables are generated from scratch. -/
theorem release_eq (s : State) : release s = generated 24 s :=
  (permutation_eq s).trans (reference_eq 24 s).symm

end HairyCairoSpec.Verify.Falcon.Tables
