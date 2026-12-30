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

namespace PriceControls

open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Starknet

-- One load and an in-place move followed by a genuinely priced withdrawal.
private def priced (pointer : Nat) (bypass : Bool) : Sierra :=
  let body : Array SStmt :=
    #[.invoke 0 [] [⟨none, [2]⟩],
      .invoke 1 [2] [⟨none, [2]⟩],
      .invoke 2 [0,1,pointer] [⟨none, [0,1]⟩, ⟨some 4, [0,1]⟩],
      .ret [0,1], .ret [0,1]]
  { types := [(0, ⟨"RangeCheck", []⟩), (1, ⟨"GasBuiltin", []⟩), (2, ⟨"BuiltinCosts", []⟩),
      (3, ⟨"ContractAddress", []⟩)]
    sizes := [0,1,2,3].map (fun i => (i, ⟨1, false⟩))
    libfuncs := [(0, ⟨"get_builtin_costs", []⟩), (1, ⟨"store_temp", [json% {"Type":{"id":2}}]⟩),
      (2, ⟨"withdraw_gas_all", []⟩), (3, ⟨"jump", []⟩)]
    stmts := if bypass then body.push (.invoke 3 [] [⟨some 2, []⟩]) else body
    funcs := [⟨0, 0, [(0,0), (1,1), (3,3)], [0,1]⟩] }

private def verifies (pointer : Nat) (bypass : Bool) (n : Nat := 1) : Bool :=
  let p := priced pointer bypass
  let md : Meta := ⟨[(2, 1)], [(2, [n,0,0,0,0,0,0])]⟩
  match typeProgram p md p.funcs with
  | .ok _ => true
  | .error _ => false

#guard verifies 2 false
#guard !(verifies 3 false)
#guard !(verifies 2 true)
#guard !(verifies 2 false (2 ^ 96))
end PriceControls

namespace RefundControls

open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Starknet

-- A helper refunds ten units and the caller withdraws again. The caller
-- must have freed enough space for the refund before calling the helper.
private def helper : Sierra :=
  { types := [(0, ⟨"RangeCheck", []⟩), (1, ⟨"GasBuiltin", []⟩)]
    sizes := [(0, ⟨1, false⟩), (1, ⟨1, false⟩)]
    libfuncs := [(0, ⟨"withdraw_gas", []⟩), (1, ⟨"function_call", [json% {"UserFunc":{"id":1}}]⟩),
      (2, ⟨"redeposit_gas", []⟩)]
    stmts := #[.invoke 0 [0,1] [⟨none,[0,1]⟩, ⟨some 4,[0,1]⟩],
      .invoke 1 [0,1] [⟨none,[0,1]⟩],
      .invoke 0 [0,1] [⟨none,[0,1]⟩, ⟨some 4,[0,1]⟩],
      .ret [0,1], .ret [0,1],
      .invoke 2 [1] [⟨none,[1]⟩], .ret [0,1]]
    funcs := [⟨0, 0, [(0,0), (1,1)], [0,1]⟩, ⟨1, 5, [(0,0), (1,1)], [0,1]⟩] }

-- A forwarding helper also needs ten units of prepaid credit.
private def indirect : Sierra :=
  { helper with
    libfuncs := (3, ⟨"function_call", [json% {"UserFunc":{"id":2}}]⟩) :: helper.libfuncs
    funcs := helper.funcs ++ [⟨2, 7, [(0,0), (1,1)], [0,1]⟩]
    stmts := (helper.stmts.setIfInBounds 5 (.invoke 3 [0,1] [⟨none,[0,1]⟩])) ++
      #[.invoke 2 [1] [⟨none,[1]⟩], .ret [0,1]] }

private def verifies (n : Nat) (expose : Bool := false) (nested : Bool := false) : Bool :=
  let helper := if nested then indirect else helper
  let md : Meta := ⟨[(0, n), (2, 1), (if nested then 7 else 5, 10)], []⟩
  let doors := if expose then helper.funcs else helper.funcs.take 1
  match typeProgram helper md doors with
  | .ok _ => true
  | .error _ => false

#guard verifies 10
#guard verifies 11
#guard !(verifies 9)
#guard !(verifies 10 true)
#guard verifies 10 false true
#guard !(verifies 9 false true)

open HairyCairoSpec
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe

-- A checked signature cannot ask for extra slack at an external door.
example (a : Nat) (h : opensWith 0 [.gas a, .cells 1, .cells 2]) : a = 0 := by
  simp only [opensWith, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.1.1 with e | bad
  · cases e
    rfl
  · cases bad

end RefundControls

namespace FinalizeControls

open HairyCairoSpec

-- The EC-op record alone does not assert membership of the output on the
-- curve. A call rule still needs the accumulator invariant to finalize it.
example {H : Sierra.Heap} {r u v p x y k a b : Felt}
    (record : Sierra.Builtin.ecOp.Record H r [u,v,x,y,k] [a,b]) (off : ¬ Sierra.Curve.On a b) :
    (Sierra.Curve.addMul H).rel 0 [[r],[u,v,p],[k],[x,y]] [[r + Felt.ofNat' 7],[a,b,p]] ∧
    ¬ (Sierra.Curve.finalize H).pre [[a,b,p]] := by
  constructor
  · exact ⟨rfl, r, u, v, p, k, x, y, a, b, rfl, rfl, record⟩
  · rintro ⟨_, _, _, _, _, e, on, _⟩
    cases e
    exact off on

end FinalizeControls
