import HairyCairoChecker.Starknet.Witness

/-! # Nonempty modular batches across call boundaries

The current call ends halfway through the batch. Omitting the next call or
treating the prefix as a finished segment must fail. Two operations share
the first result but differ on the second one. -/

namespace HairyCairoChecker.V1.Starknet.Modular.Controls

open HairyCairoSpec

private def sample (last : Nat) : Array Felt :=
  #[0, 7, 0, 0, 0, 21, 15, 2, 7, 0, 0, 0, 21, 18, 1,
    0, 4, 8, 8, 4, 12, 3, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0, last, 0, 0, 0].map Felt.ofNat'

private def calls : List (Felt × Felt) := [(1, 8), (8, 8), (8, 15)]

private def run (k : Family) (image : Array Felt) (segments := calls)
    (written : Nat → Bool := fun _ => true) : Bool :=
  checkCalls k (visible image written) image.size 1 15 segments

example : run .add (sample 6) = true := by decide +kernel
example : run .mul (sample 5) = true := by decide +kernel
example : run .add (sample 5) = false := by decide +kernel
example : run .mul (sample 6) = false := by decide +kernel

-- Removing even a zero limb is observable. The leading cell is unrelated.
#guard run .add (sample 6) calls (· != 0)
#guard (List.range 36).all fun i => !run .add (sample 6) calls (· != i + 1)
#guard (List.range 36).all fun i => !run .mul (sample 5) calls (· != i + 1)

-- Empty list, skipped suffix, gap, overlap, backwards, fractional boundary and wrap.
#guard [[], [(1, 8)], [(1, 8), (15, 15)], [(1, 8), (1, 15)], [(1, 15), (15, 1), (1, 15)],
        [(1, 7), (7, 15)], [(1, Felt.ofNat' (PRIME - 1)), (Felt.ofNat' (PRIME - 1), 15)]].all
  fun spans => !run .add (sample 6) spans

-- A broken continuation can have two individually correct congruences.
#guard !run .add ((sample 6).set! 13 15)
#guard !run .add ((sample 6).set! 14 2)
#guard !run .add ((sample 6).set! 7 0)
#guard !run .add ((sample 6).set! 7 (Felt.ofNat' (2 ^ 64)))
#guard !run .add ((sample 6).set! 15 (Felt.ofNat' (2 ^ 64)))
#guard !run .add ((sample 6).set! 11 (Felt.ofNat' (2 ^ 96)))
#guard !run .add ((sample 6).set! 36 (Felt.ofNat' (2 ^ 96)))
#guard !check .add (visible (sample 6) (fun _ => true)) 37 1 8
#guard !check .mul (visible (sample 5) (fun _ => true)) 14 1 15

end HairyCairoChecker.V1.Starknet.Modular.Controls
