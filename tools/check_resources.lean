import HairyCairoChecker.Gas.Solve
import HairyCairoSpec.Source.Policy

/-! Tight boundary and mutation controls for the two distinct resource models. -/

open HairyCairoSpec.Gas

namespace ResourceExamples

-- At entry the wallet covers the failed branch (5). The successful
-- withdrawal costs 3 and reserves 12. It therefore needs 10 from the caller.
private def graph : Array GStmt := #[
  some [(1,.withdraw true 3), (3,.withdraw false 5)],
  some [(2,.redeposit 2)],
  some [(3,.unspent 7)],
  none
]

private def reserve : Nat → Int
  | 0 => 5
  | 1 => 12
  | 2 => 7
  | _ => 0

private def amount : Nat → Int
  | 0 => 10
  | 1 => 3
  | 2 => 7
  | _ => 0

private def success : List Edge := [(0,1,.withdraw true 3), (1,2,.redeposit 2), (2,3,.unspent 7)]

#guard funded graph reserve amount
#guard walletCovers graph reserve
#guard (success.map (net reserve amount)).sum == 5
#guard (success.map (transfer amount)).sum == 7
#guard !funded graph reserve (fun i => if i == 0 then 9 else amount i)
#guard !funded graph reserve (fun i => if i == 0 then 11 else amount i)
#guard !funded graph reserve (fun i => if i == 1 then 2 else amount i)
#guard !funded graph reserve (fun i => if i == 2 then 8 else amount i)
#guard !funded graph (fun i => if i == 3 then -1 else reserve i) amount
#guard !funded #[some [(9, .regular 0)]] (fun _ => 0) (fun _ => 0)
#guard fee reserve (.call 2 4 false) == 11
#guard fee reserve (.call 2 4 true) == -11

example : Path graph 0 success 3 := by
  refine .next (b := (1,.withdraw true 3)) (by decide) rfl (by decide) ?_
  refine .next (b := (2,.redeposit 2)) (by decide) rfl (by decide) ?_
  refine .next (b := (3,.unspent 7)) (by decide) rfl (by decide) ?_
  exact .stop (by decide)

-- A cycle with repeated transfers, so no enumeration depth can discharge
-- the corresponding theorem about all prefixes.
private def cycleGraph : Array GStmt := #[some [(0,.withdraw true 3)]]
#guard funded cycleGraph (fun _ => 3) (fun _ => 3)
#guard !funded cycleGraph (fun _ => 3) (fun _ => 2)

open HairyCairoSpec.Source.Closed

private def eq : Expr .boolean := Expr.eq (.num (w := 8) 3) (.num (w := 8) 3)
private def tariff : Tariff := ⟨1,2,3⟩

#guard tariff.price eq.lower == 4
#guard tariff.price eq.fold.lower == 1
#guard (execute 1 (tariff.price eq.lower) eq.lower []).isNone
#guard (execute 1 (tariff.price eq.fold.lower) eq.fold.lower []).isSome
#guard (execute 4 (tariff.price eq.lower) eq.lower []).map Prod.fst == some 0

example (gas : Nat) : execute gas (tariff.price eq.lower) eq.fold.lower [] =
    execute gas (tariff.price eq.lower) eq.lower [] := by
  simpa using eq.fold_preserve_charge tariff gas [] []

end ResourceExamples
