import HairyCairoChecker.Starknet.Typing

/-! # Regression checks for host typing
Run with `cd checker && lake env lean ../tools/StarknetTypingControls.lean`.
These exercise the rule selector used by `hostUse`, independently of a class artifact. -/

namespace StarknetTypingControls

open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Starknet
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe

private def accepts (op : Impl) (ss : List Shape) : Bool :=
  (AutomaticSafe.first false ss ((hostRules op).map (·.under _))).isSome

-- A length computed from arbitrary calldata pointers and a known u32, in either order.
example : accepts .eq [.cells 1, .ty (scalar (.word 32))] := by decide
example : accepts .eq [.ty (scalar (.word 32)), .cells 1] := by decide
example : cellEq.outputs = [[], []] := rfl

-- No extra cells, missing arguments, or reuse of an arbitrary length as a bounded integer.
example : accepts .eq [.cells 2, .cells 1] = false := by decide
example : accepts .eq [.cells 1] = false := by decide
example : accepts (.sub (2 ^ 32)) [.cells 1, .cells 1, .ty (scalar (.word 32))] = false := by decide
example : subs [.cells 1] [.ty (scalar (.word 32))] = false := by decide

end StarknetTypingControls
