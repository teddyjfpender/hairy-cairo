import HairyCairoSpec.Improve.Alike
import HairyCairoSpec.Improve.Laws
import HairyCairoSpec.Improve.Rules

/-!
# Test data for the improvement checker

One small program with a withdrawal, a system call and a return, and changes to it. Then small pairs
of programs for each step that one program may take alone. The kernel runs the checker on all of them.
-/

namespace HairyCairoSpec.Improve.Controls

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Listing Row)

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

/-- A node without open calls and facts, where the variables `xs` hold the values of `xs'`. -/
private def node (src tgt : Nat) (xs xs' : List Nat) (tag : Tag) (here : Lead) (rank' : Nat := 0) : Node :=
  ⟨src, tgt, params xs, params xs', [], [], [], [], tag, here, [], 0, rank'⟩

/-- Node 1 is ahead by `gain`, which the refund gives back. -/
private def graph (gain : Lead) : Array Node := #[
  node 0 0 [0, 1] [0, 1] (.op [1, 4]) [],
  node 1 1 [2, 3] [2, 3] (.op [2]) gain,
  node 2 2 [4, 5] [4, 5] (.op [3]) gain,
  node 3 3 [6, 5] [6, 5] .ret [],
  node 4 4 [2, 3] [2, 3] .ret []]

private def verdict (new : Listing) (k r k' r' : Nat) (gain : Int) : Bool :=
  accepts [] decl (program 2 false) new (tariff k r) (tariff k' r') Laws.library #[] (graph [gain]) 8 [0]

/-- A withdrawal that takes 30 less, and a refund that returns 30 less. -/
theorem cheaper : verdict (program 2 false) 100 40 70 10 30 = true := by decide +kernel
/-- The withdrawal takes one more than the old one, even if a refund returns it. -/
theorem charge_raised : verdict (program 2 false) 100 40 101 41 (-1) = false := by decide +kernel
/-- The refund returns one less than the saving covers. -/
theorem refund_lowered : verdict (program 2 false) 100 40 70 9 30 = false := by decide +kernel
/-- The graph claims one more than the program saves. -/
theorem reserve_raised : verdict (program 2 false) 100 40 70 10 31 = false := by decide +kernel
/-- The withdrawal pays for one use of a builtin fewer, and the refund returns `back` fewer. The
graph claims `lead` uses in between. -/
private def fewer (back : Nat) (lead : Int) : Bool :=
  accepts [] decl (program 2 false) (program 2 false)
    { tariff 100 40 with tokens := fun i => if i = 1 then [] else [2] }
    { tariff 100 40 with tokens := fun i => if i = 0 then [1] else if i = 2 then [2 - back] else [] }
    Laws.library #[] (graph [0, lead]) 8 [0]

/-- The missing refund is the use that nobody paid for. -/
theorem use_saved : fewer 1 1 = true := by decide +kernel
/-- The refund returns two uses fewer. -/
theorem use_lost : fewer 2 1 = false := by decide +kernel
/-- The graph hides that. -/
theorem use_claimed : fewer 2 2 = false := by decide +kernel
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
  accepts [] decl (program 2 false) refunding (tariff 100 40)
    ⟨fun i => if i = 3 then 10 else (tariff withdraw 40).amount i, fun _ => []⟩ Laws.library #[]
    #[node 0 0 [0, 1] [0, 1] (.op [1, 5]) [],
      node 1 1 [2, 3] [2, 3] (.op [2]) [earlier],
      node 2 2 [4, 5] [4, 5] (.op [3]) [earlier],
      node 3 3 [6, 5] [6, 5] (.regain 4) [earlier] 1,
      node 3 4 [6, 5] [7, 5] .ret [gain],
      node 4 5 [2, 3] [2, 3] .ret []] 8 [0]

/-- The extra refund counts in full. -/
theorem refund_added : refunded 100 0 10 = true := by decide +kernel
/-- The graph claims one more than the refund gives. -/
theorem refund_overstated : refunded 100 0 11 = false := by decide +kernel
/-- The refund cannot pay for a dearer request before it. -/
theorem refund_too_late : refunded 105 (-5) 5 = false := by decide +kernel

/-! ## A squash returns gas -/

/-- Operations that succeed without results. A squash returns 4,050 gas. -/
private def others : Others where
  accept _ _ b outs := b = 0 ∧ outs = []
  run _ _ := some (0, [])
  sound h := by cases h; exact ⟨rfl, rfl⟩
  apply _ _ := none
  earned _ _ := 4050
  request _ _ := none
  reply _ _ _ := none

/-- The gas after the operation `d` at a wallet of 10. -/
private def left (d : Decl) : Option Nat :=
  (model others (fun _ => some d) 0).bind fun act =>
    (act.eval (fun _ _ => ⟨0, .garbled⟩) (fun _ => 0) 0 ⟨10, []⟩ []).map (·.2.2.2.gas)

/-- The refund of a squash reaches the wallet. -/
theorem squash_returns : left .squash = some 4060 := by decide +kernel
/-- Any other operation leaves the wallet alone. -/
theorem other_keeps : left .other = some 10 := by decide +kernel

/-! ## Known shapes, without prices

The old program has a few more statements than the new one, which only returns. -/

private def shapes : Nat → Option Decl
  | 0 => some (.known (.build 2))
  | 1 => some (.known (.split 2))
  | 2 => some (.known (.init 1))
  | 3 => some (.known (.pick 2))
  | 4 => some (.known .not)
  | 5 => some (.known (.const (.word 1)))
  | 6 => some (.total 0 1)
  | 7 => some (.function 0)
  | 8 => some (.known .refund)
  | 9 => some .other
  | 10 => some (.known .dup)
  | 11 => some (.total 0 1)
  | _ => none

/-- A function with the parameters 0 and 1. -/
private def small (rows : Array Row) : Listing where
  funcs := #[(0, [0, 1])]
  rows := rows

/-- The program `old` and one that returns its parameters. -/
private def alone (old : Array Row) (graph : Array Node) (results : List Nat := [0, 1]) : Bool :=
  accepts [] shapes (small old) (small #[.ret results]) .none .none #[] #[] graph 8 [0]

/-- Variables of the function itself, with the numbers of their values. -/
private def own (xs : List (Nat × Nat)) : Places := xs.map fun x => ((0, x.1), x.2)

/-- The old program is at `src` and has `xs`, whose values have these numbers. -/
private def at_ (src : Nat) (xs : List (Nat × Nat)) (names : Names) (tag : Tag) (rank : Nat) : Node :=
  ⟨src, 0, own xs, own [(0, 0), (1, 1)], [], [], [], names, tag, [], [], rank, 0⟩

/-- Build a pair and take it apart. -/
private def pair (swapped : Bool) : Bool :=
  alone #[.op 0 0 [0, 1] [(1, [2])], .op 1 1 [2] [(2, if swapped then [4, 3] else [3, 4])], .ret [3, 4]] #[
    at_ 0 [(0, 0), (1, 1)] [] (.left 1) 2,
    at_ 1 [(2, 2)] [(2, .list [.cls 0, .cls 1])] (.left 2) 1,
    at_ 2 [(3, 0), (4, 1)] [] .ret 0]

/-- The members are the operands. -/
theorem members_known : pair false = true := by decide +kernel
/-- In their order. -/
theorem members_swapped : pair true = false := by decide +kernel

/-- Build variant 1 and match on it. The branch `taken` goes on. -/
private def variant (taken : Nat) : Bool :=
  alone #[.op 2 0 [0] [(1, [2])],
      .op 3 1 [2] (if taken = 1 then [(3, [3]), (2, [3])] else [(2, [3]), (3, [3])]),
      .ret [3, 1], .ret [1, 3]] #[
    at_ 0 [(0, 0), (1, 1)] [] (.left 1) 2,
    at_ 1 [(2, 2), (1, 1)] [(2, (Ex.cls 0).wrap 1)] (.left 2) 1,
    at_ 2 [(3, 0), (1, 1)] [] .ret 0]

/-- Only the branch of the variant counts. -/
theorem branch_known : variant 1 = true := by decide +kernel
/-- The other branch does not. -/
theorem branch_other : variant 0 = false := by decide +kernel

/-- The old program runs library `lib` on a parameter that nothing needs, and drops the result. -/
private def extra (lib : Nat) : Bool :=
  alone #[.op lib 0 [0] [(1, [2])], .ret [1]] #[
    at_ 0 [(0, 0), (1, 1)] [] (.left 1) 1,
    at_ 1 [(1, 1)] [] .ret 0] [1]

/-- A function with a result for all operands may run in one program alone. -/
theorem function_alone : extra 6 = true := by decide +kernel
/-- One that may have no result may not: a run could end there. -/
theorem partial_alone : extra 7 = false := by decide +kernel
/-- Neither may an operation that nothing is known about. -/
theorem unknown_alone : extra 9 = false := by decide +kernel
/-- Nor the negation of a value that may be no boolean. -/
theorem negation_alone : extra 4 = false := by decide +kernel

/-- The old program returns the result of library `lib` in place of the parameter. -/
theorem function_result : alone #[.op 6 0 [0] [(1, [2])], .ret [2, 1]] #[
    at_ 0 [(0, 0), (1, 1)] [] (.left 1) 1,
    at_ 1 [(2, 0), (1, 1)] [] .ret 0] = false := by decide +kernel

/-- Only the old program has a refund. -/
theorem refund_old : alone #[.op 8 0 [0] [(1, [2])], .ret [2, 1]] #[
    at_ 0 [(0, 0), (1, 1)] [] (.forgo 1) 1,
    at_ 1 [(2, 0), (1, 1)] [] .ret 0] = true := by decide +kernel
/-- A graph may not call another operation a refund. -/
theorem refund_false : alone #[.op 6 0 [0] [(1, [2])], .ret [2, 1]] #[
    at_ 0 [(0, 0), (1, 1)] [] (.forgo 1) 1,
    at_ 1 [(2, 0), (1, 1)] [] .ret 0] = false := by decide +kernel

/-- Both programs copy a parameter and run library `first`. The old one then runs `second` on the copy.
The graph claims that the results are equal. -/
private def twice (first second : Nat) : Bool :=
  accepts [] shapes
    (small #[.op 10 0 [0] [(1, [2, 3])], .op first 1 [2] [(2, [4])], .op second 2 [3] [(3, [5])], .ret [4, 5]])
    (small #[.op 10 0 [0] [(1, [2, 3])], .op first 1 [2] [(2, [4])], .ret [4, 4]]) .none .none #[] #[] #[
      ⟨0, 0, own [(0, 0), (1, 1)], own [(0, 0), (1, 1)], [], [], [], [], .op [1], [], [], 1, 0⟩,
      ⟨1, 1, own [(2, 0), (3, 0)], own [(2, 0)], [], [], [], [], .op [2], [], [], 1, 0⟩,
      ⟨2, 2, own [(3, 0), (4, 2)], own [(4, 2)], [], [], [],
        [(2, .app (.full first 1) 1 0 (.list [.cls 0]))], .left 3, [], [], 1, 0⟩,
      ⟨3, 2, own [(4, 2), (5, 2)], own [(4, 2)], [], [], [], [], .ret, [], [], 0, 0⟩] 8 [0]

/-- Equal operands give equal results. -/
theorem result_again : twice 6 6 = true := by decide +kernel
/-- Those of another libfunc do not. -/
theorem result_of_other : twice 6 11 = false := by decide +kernel

/-! ## Equations -/

private def words : Nat → Option Decl
  | 0 => some (.known .dup)
  | 1 => some (.known .subOver)
  | 2 => some (.known .addOver)
  | _ => none

/-- `a - b` for the parameters `a` and `b`, with copies of both, and then `rest`. The other branch
returns. -/
private def borrow (rest : Array Row) : Listing where
  funcs := #[(0, [0, 1, 2])]
  rows := #[.op 0 0 [1] [(1, [1, 3])], .op 0 0 [2] [(2, [2, 4])],
    .op 1 0 [0, 1, 2] [(4, [5, 6]), (3, [5, 6])], .ret [5, 6]] ++ rest

/-- The old program adds variable `x` to the difference. The new one returns a copy of variable `y`. -/
private def back (eqs : List Equation) (x y : Nat) : Bool :=
  let both (ps : Places) (src : Nat) (tag : Tag) : Node := ⟨src, src, ps, ps, [], [], [], [], tag, [], [], 1, 0⟩
  accepts eqs words (borrow #[.op 2 0 [5, 6, x] [(5, [7, 8]), (6, [7, 8])], .ret [7, 8], .ret [7, 6]])
    (borrow #[.ret [5, y]]) .none .none #[] #[] #[
      both (own [(0, 0), (1, 1), (2, 2)]) 0 (.op [1]),
      both (own [(0, 0), (1, 1), (3, 1), (2, 2)]) 1 (.op [2]),
      both (own [(0, 0), (1, 1), (3, 1), (2, 2), (4, 2)]) 2 (.op [4, 3]),
      both (own [(5, 0), (6, 1)]) 3 .ret,
      ⟨4, 4, own [(5, 0), (6, 3), (3, 1), (4, 2)], own [(5, 0), (3, 1), (4, 2)], [], [], [],
        [(3, Rules.res .subOver 0 1 0 [.cls 1, .cls 2])], .left 5, [], [], 1, 0⟩,
      ⟨5, 4, own [(7, 0), (8, 1)], own [(5, 0), (y, 1)], [], [], [], [], .ret, [], [], 0, 0⟩] 8 [0]

/-- `(a - b) + b` is `a`, and the addition does not overflow. -/
theorem add_back : back Rules.library 4 3 = true := by decide +kernel
/-- Only the equation says so. -/
theorem add_back_alone : back [] 4 3 = false := by decide +kernel
/-- `(a - b) + b` is not `b`. -/
theorem add_back_other : back Rules.library 4 4 = false := by decide +kernel
/-- `(a - b) + a` is not `a`. -/
theorem add_back_wrong : back Rules.library 3 3 = false := by decide +kernel

/-! ## A call on constants -/

private def sums : Nat → Option Decl
  | 0 => some (.known (.const (.word 3)))
  | 1 => some (.known (.const (.word 4)))
  | 2 => some (.known .mulClaim)
  | 3 => some (.known .mulCheck)
  | 4 => some (.known .isZero)
  | 5 => some (.known (.const (.word 12)))
  | 6 => some (.known (.const (.word 13)))
  | 7 => some (.known (.const (.word 0)))
  | 8 => some (.known .keep)
  | _ => none

/-- The old program calls a function that computes `3 * 4` and returns the low half of the product if the high half is zero,
else the high half. Library `check` looks at the claim. The new program has the constant of library `value`. -/
private def product (check value : Nat) : Bool :=
  let ends (src tgt : Nat) (old new : Places) (tag : Tag) : Node :=
    ⟨src, tgt, old, new, [], [], [], [], tag, [], [], 0, 0⟩
  accepts [] sums { funcs := #[(0, [0])], rows := #[.call 2 [0] [0] [1, 2], .ret [1, 2],
      .op 0 0 [] [(3, [1])], .op 1 0 [] [(4, [2])], .op 2 0 [1, 2] [(5, [3, 4, 5])], .op check 0 [0, 5] [(6, [6])],
      .op 4 0 [3] [(7, []), (8, [7])], .ret [6, 4], .ret [6, 7]] }
    { funcs := #[(0, [0])], rows := #[.op value 0 [] [(1, [2])], .ret [0, 2]] } .none .none #[] #[]
    #[ends 0 0 (own [(0, 0)]) (own [(0, 0)]) (.line 6 1 1),
      ends 1 1 (own [(1, 0), (2, 1)]) (own [(0, 0), (2, 1)]) .ret] 8 [0]

/-- The product is 12. -/
theorem call_known : product 3 5 = true := by decide +kernel
/-- It is not 13. -/
theorem call_wrong : product 3 6 = false := by decide +kernel
/-- The other branch would give 0. -/
theorem call_other_branch : product 3 7 = false := by decide +kernel
/-- Without the check of its claim the call has no known result. -/
theorem call_unchecked : product 8 5 = false := by decide +kernel

end HairyCairoSpec.Improve.Controls
