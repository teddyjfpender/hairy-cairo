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

-- The address loaded by get_builtin_costs survives an in-place store, including
-- one to another variable. A branch from an unrelated statement cannot supply it.
open PricePath
example : edge (some (.getBuiltinCosts 3, [], [])) none (some 7) [7] := by decide
example : edge (some (.storeTemp, [7], [])) (some 7) (some 7) [7] := by decide
example : edge (some (.storeTemp, [6], [])) (some 7) (some 7) [6] := by decide
example : edge (some (.storeTemp, [6], [])) (some 7) (some 7) [7] = false := by decide
example : edge (some (.storeTemp, [7], [])) none (some 7) [7] = false := by decide
example : edge (some (.jump, [], [])) none (some 7) [] = false := by decide
example : edge (some (.getBuiltinCosts 3, [], [])) none (some 7) [8] = false := by decide

example (H : HairyCairoSpec.Sierra.RunContext) (v : HairyCairoSpec.Felt)
    (different : v ≠ H.priceTable) : ¬ Required (some 7) [1,2,7] [[0],[0],[v]] H := by
  intro needs
  exact different (List.cons.inj (Option.some.inj (needs 1 2 7 rfl rfl))).1

-- Boundary values exhibit why shapes alone cannot justify withdrawals or unsigned subtraction.
open HairyCairoSpec
example : ¬ (Sierra.withdrawGas 1).pre [[0], [Felt.ofNat' (2 ^ 128)]] := by
  rintro ⟨_, _, e, small⟩
  cases e
  exact absurd small (by decide +kernel)

example : ¬ (Sierra.uintOverflowingSub (2 ^ 64)).pre [[0], [0], [Felt.ofNat' (2 ^ 64)]] := by
  rintro ⟨_, _, _, e, _, small⟩
  cases e
  exact absurd small (by decide +kernel)

-- In the December deserializers, a successful slice precedes a subtraction.
-- Its range check alone can succeed with a length too large for u32.
private def wide : Felt := Felt.ofNat' (2 ^ 32)

example : (Sierra.arraySlice 1).rel 0 [[0],[0,wide],[0],[0]] [[1],[0,0]] ∧
    ¬ (Sierra.uintOverflowingSub (2 ^ 32)).pre [[1],[wide],[0]] := by
  constructor
  · exact ⟨0, 0, wide, 0, 0, rfl, .inl ⟨rfl, by decide +kernel, by decide +kernel⟩⟩
  · rintro ⟨_, _, _, e, small, _⟩
    cases e
    exact absurd small (by decide +kernel)

end StarknetTypingControls
