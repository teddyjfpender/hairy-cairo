import HairyCairoSpec.Improve.GraphSound
import HairyCairoSpec.Improve.Laws

/-!
# Test data for the improvement checker

One small program with a withdrawal, a system call and a return, and changes to it. The kernel
runs the checker on each of them.
-/

namespace HairyCairoSpec.Improve.Controls

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Listing)

/-- Before its product claim is checked, a division may show any quotient: here `1 / 1 = 5`. -/
theorem unchecked_quotient : Op.wideDiv.accept [.token, .wide 1 0, .wide 1 0] 0
    [.token, .wide 5 0, .wide 0 0, .due 5 1 0 0] := by
  refine ⟨_, 1, 0, 1, 0, 5, 0, 0, 0, 0, 0, rfl, ?_⟩
  simp [HairyCairoSpec.Opt.Limbs.pack, wordBound]

/-- Withdraw, ask the host with library `ask`, refund, and return on both paths. -/
private def program (ask : Nat) (swapped : Bool) : Listing where
  funcs := #[(0, [0, 1])]
  rows := #[
    .op 0 0 [0, 1] [(1, [2, 3]), (4, [2, 3])],
    .op ask 1 [2, 3] [(2, [4, 5])],
    .op 1 2 [4] [(3, [6])],
    .ret (if swapped then [5, 6] else [6, 5]),
    .ret [2, 3]]

private def decl : Nat → Option Decl
  | 0 => some (.known .withdraw)
  | 1 => some (.known .refund)
  | 2 | 3 => some (.syscall [2])
  | _ => none

/-- Prices of the withdrawal and the refund. -/
private def tariff (withdraw refund : Nat) : Tariff where
  amount i := if i = 0 then withdraw else if i = 2 then refund else 0
  tokens _ := []

private def cells (xs : List Nat) : List Cell := xs.zipIdx.map fun (x, i) => ⟨(0, x), (0, x), i⟩

/-- Node 1 is ahead by `gain`, which the refund gives back. -/
private def graph (gain : Int) : Array Node := #[
  ⟨0, 0, cells [0, 1], [], [], [], .op [1, 4], 0, 0, 0, 0⟩,
  ⟨1, 1, cells [2, 3], [], [], [], .op [2], gain, 0, 0, 0⟩,
  ⟨2, 2, cells [4, 5], [], [], [], .op [3], gain, 0, 0, 0⟩,
  ⟨3, 3, cells [6, 5], [], [], [], .ret, 0, 0, 0, 0⟩,
  ⟨4, 4, cells [2, 3], [], [], [], .ret, 0, 0, 0, 0⟩]

private def verdict (new : Listing) (k r k' r' : Nat) (gain : Int) : Bool :=
  accepts decl (program 2 false) new (tariff k r) (tariff k' r') Laws.library #[] (graph gain) 8 [0]

/-- A withdrawal that takes 30 less, and a refund that returns 30 less. -/
theorem cheaper : verdict (program 2 false) 100 40 70 10 30 = true := by decide +kernel
/-- The withdrawal takes one more than the old one, even if a refund returns it. -/
theorem charge_raised : verdict (program 2 false) 100 40 101 41 (-1) = false := by decide +kernel
/-- The refund returns one less than the saving covers. -/
theorem refund_lowered : verdict (program 2 false) 100 40 70 9 30 = false := by decide +kernel
/-- The graph claims one more than the program saves. -/
theorem reserve_raised : verdict (program 2 false) 100 40 70 10 31 = false := by decide +kernel
/-- Another system call. -/
theorem other_request : verdict (program 3 false) 100 40 70 10 30 = false := by decide +kernel
/-- The results change places. -/
theorem other_result : verdict (program 2 true) 100 40 70 10 30 = false := by decide +kernel

/-! ## A refund that only the new program makes -/

/-- `program 2 false` with a second refund before the return. -/
private def refunding : Listing where
  funcs := #[(0, [0, 1])]
  rows := #[
    .op 0 0 [0, 1] [(1, [2, 3]), (5, [2, 3])],
    .op 2 1 [2, 3] [(2, [4, 5])],
    .op 1 2 [4] [(3, [6])],
    .op 1 3 [6] [(4, [7])],
    .ret [7, 5],
    .ret [2, 3]]

/-- The second refund gives 10 back. The graph claims `gain` after it and `earlier` before. -/
private def refunded (withdraw : Nat) (earlier gain : Int) : Bool :=
  accepts decl (program 2 false) refunding (tariff 100 40)
    ⟨fun i => if i = 3 then 10 else (tariff withdraw 40).amount i, fun _ => []⟩ Laws.library #[]
    #[⟨0, 0, cells [0, 1], [], [], [], .op [1, 5], 0, 0, 0, 0⟩,
      ⟨1, 1, cells [2, 3], [], [], [], .op [2], earlier, 0, 0, 0⟩,
      ⟨2, 2, cells [4, 5], [], [], [], .op [3], earlier, 0, 0, 0⟩,
      ⟨3, 3, cells [6, 5], [], [], [], .regain 4, earlier, 0, 0, 1⟩,
      ⟨3, 4, [⟨(0, 6), (0, 7), 0⟩, ⟨(0, 5), (0, 5), 1⟩], [], [], [], .ret, gain, 0, 0, 0⟩,
      ⟨4, 5, cells [2, 3], [], [], [], .ret, 0, 0, 0, 0⟩] 8 [0]

/-- The extra refund counts in full. -/
theorem refund_added : refunded 100 0 10 = true := by decide +kernel
/-- The graph claims one more than the refund gives. -/
theorem refund_overstated : refunded 100 0 11 = false := by decide +kernel
/-- The refund cannot pay for a dearer request before it. -/
theorem refund_too_late : refunded 105 (-5) 5 = false := by decide +kernel

end HairyCairoSpec.Improve.Controls
