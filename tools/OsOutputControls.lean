import HairyCairoChecker.Starknet.OsOutputCompletion

/-! Check the extension independently of the reference producer. Adjacent
segments have different widths. A zero output in the original is occupied. -/

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoChecker.V1
open OsOutputCompletion

private def segment (lo hi : Felt) : OsSegment :=
  ⟨lo,hi,lo,hi,fun _ => lo,fun _ => hi,fun _ => 0,fun _ => 0⟩

private def exampleSchedule (finish : Felt) : OsObserved.Schedule :=
  ⟨#[], ⟨0,0,0,0,0,fun _ => 0,fun _ => 0,fun _ => 0⟩, fun
    | .pedersen => segment 1 finish
    | .bitwise => segment 7 12
    | .poseidon => segment 12 18
    | .ecOp => segment 18 25
    | .rc96 => segment 25 26
    | .addMod => segment 26 33
    | .mulMod => segment 33 40⟩

private def blank : Array (Option Felt) := Array.replicate 41 none
private def write (a : Nat) (v : Felt) := blank.set! a (some v)
private def outputs := [3,6,9,10,11,15,16,17,23,24]
private def full := outputs.foldl (fun a i => a.set! i (some 0)) blank

#guard check (exampleSchedule 7) blank blank
#guard check (exampleSchedule 7) blank full
#guard check (exampleSchedule 7) (write 9 0) full
#guard !(check (exampleSchedule 7) (write 9 0) (write 9 1))
#guard !(check (exampleSchedule 7) (write 9 0) blank)
#guard !(check (exampleSchedule 7) (write 10 1) full)
#guard !(check (exampleSchedule 7) (write 0 0) (write 0 1))
#guard !(check (exampleSchedule 7) blank (blank.push none))
#guard !(check (exampleSchedule 7) (blank.push none) blank)
#guard !(check (exampleSchedule 6) blank (write 3 0))
#guard (List.range blank.size).all fun a =>
  check (exampleSchedule 7) blank (write a 7) == outputs.contains a
