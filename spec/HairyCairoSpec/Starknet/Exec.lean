import HairyCairoSpec.Starknet.Host

/-!
# Running contracts behind the host

An evaluator for contracts given as trees. The differential test runs it, and `Run` proves that it
computes exactly the linked runs of chapter 19.
-/

namespace HairyCairoSpec.Starknet

open HairyCairoSpec.EndToEnd

variable {cap : Nat}

/-- What each frame runs. -/
abbrev Code (cap : Nat) := Frame cap → Tree Request Reply Outcome

/-- Run the rest of frame `i`. `call` runs the frames below it. A stuck program has no result. -/
def play (n : Net) (call : Frame cap → World → Option (Outcome × World)) (i : Frame cap) :
    Tree Request Reply Outcome → World → Option (Trace Request Reply × Outcome × World)
  | .done o, w => some ([], o, w)
  | .stuck, _ => none
  | .ask q k, w => match step n i w q with
    | .answer r v => (play n call i (k r) v).map fun x => (⟨q, r⟩ :: x.1, x.2)
    | .enter j v => (call j v).bind fun y =>
      let r := (host cap n).reply i q y.1
      (play n call i (k r) y.2).map fun x => (⟨q, r⟩ :: x.1, x.2)

/-- Run a frame with at most `d` levels of calls. -/
def exec (n : Net) (code : Code cap) : Nat → Frame cap → World → Option (Outcome × World)
  | 0, _, _ => none
  | d + 1, i, w => (play n (exec n code d) i (code i) w).map fun x =>
      (x.2.1, (host cap n).commit i w x.2.2 x.2.1)

end HairyCairoSpec.Starknet
