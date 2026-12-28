import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoSpec.Refine.OutcomeSteps

/-! # Statements of the metered wrapper

Match the actual metered Sierra statements, costs, operand order and control
flow of the minimal class. The specification below uses the ordinary libfunc
relations. It has no premise about a particular runner, memory or compiler. -/

namespace HairyCairoChecker.V1.MeteredWrapper

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

private inductive Row where
  | op (id : Nat) (action : Impl) (args : List Nat) (targets : List (Nat × List Nat))
  | call (id entry : Nat) (params args results : List Nat)
  | ret (values : List Nat)

private def Row.statement : Row → PStmt
  | .op _ a args brs => .invoke a.sem args brs
  | .call _ e ps args xs => .call e ps args xs
  | .ret xs => .ret xs

-- Each row binds the original declaration id in addition to its meaning.
private def program : List Row :=
  [.op 0 .revokeAp [] [(1,[])],
   .op 1 (.withdrawGas 0) [0,1] [(2,[4,5]),(29,[6,7])],
   .op 2 (.branchAlign 0) [] [(3,[])],
   .op 3 (.structDeconstruct [2]) [3] [(4,[8])],
   .op 4 (.arrayPopFront 1 false) [8] [(5,[9,10]),(15,[11])],
   .op 2 (.branchAlign 0) [] [(6,[])],
   .op 5 .drop [9] [(7,[])],
   .op 6 .drop [10] [(8,[])],
   .call 7 38 [] [] [12],
   .op 8 (.enumInit 1 0) [12] [(10,[13])],
   .op 9 .storeTemp [4] [(11,[4])],
   .op 10 .storeTemp [5] [(12,[5])],
   .op 11 .storeTemp [2] [(13,[2])],
   .op 12 .storeTemp [13] [(14,[13])],
   .ret [4,5,2,13],
   .op 2 (.branchAlign 0) [] [(16,[])],
   .op 5 .drop [11] [(17,[])],
   .op 13 (.redepositGas 8630) [5] [(18,[14])],
   .op 14 .arrayNew [] [(19,[15])],
   .op 15 .dup [15] [(20,[16,17])],
   .op 16 .drop [16] [(21,[])],
   .op 17 .structConstruct [17] [(22,[18])],
   .op 18 .structConstruct [18] [(23,[19])],
   .op 19 (.enumInit 0 0) [19] [(24,[20])],
   .op 9 .storeTemp [4] [(25,[4])],
   .op 10 .storeTemp [14] [(26,[14])],
   .op 11 .storeTemp [2] [(27,[2])],
   .op 12 .storeTemp [20] [(28,[20])],
   .ret [4,14,2,20],
   .op 2 (.branchAlign 0) [] [(30,[])],
   .op 20 .drop [3] [(31,[])],
   .call 21 42 [] [] [21],
   .op 8 (.enumInit 1 0) [21] [(33,[22])],
   .op 9 .storeTemp [6] [(34,[6])],
   .op 10 .storeTemp [7] [(35,[7])],
   .op 11 .storeTemp [2] [(36,[2])],
   .op 12 .storeTemp [22] [(37,[22])],
   .ret [6,7,2,22],
   .op 22 (.const MeteredLayout.trailing) [] [(39,[0])],
   .op 23 .storeTemp [0] [(40,[0])],
   .call 24 46 [0] [0] [1],
   .ret [1],
   .op 25 (.const MeteredLayout.lowGas) [] [(43,[0])],
   .op 23 .storeTemp [0] [(44,[0])],
   .call 24 46 [0] [0] [1],
   .ret [1],
   .op 14 .arrayNew [] [(47,[1])],
   .op 26 .arrayAppend [1,0] [(48,[2])],
   .op 27 .structConstruct [] [(49,[3])],
   .op 28 .structConstruct [3,2] [(50,[4])],
   .op 29 .storeTemp [4] [(51,[4])],
   .ret [4]]

private def here (i : Nat) : Row := program[i]?.getD (.ret [])

/-- A proof of the actual `strictMeaning` at each of the 52 original sites. -/
def Matches (P : Nat → Option PStmt) : Prop :=
  ∀ i, i < 52 → P i = some (here i).statement

private def atRow (p : Sierra) (md : Meta) (i : Nat) (row : Row) :
    Option (PLift (strictMeaning p md i = some row.statement)) := do
  match hr : row with
  | .ret xs =>
    match h : p.stmts[i]? with
    | some (.ret ys) =>
      if eq : ys = xs then return ⟨by rw [hr,← eq]; exact strictRet h⟩
      else none
    | _ => none
  | .op id action xs targets =>
    let some (.invoke lf _ raw) := p.stmts[i]? | none
    guard (lf == id && raw.map SBranch.target == targets.map (fun b =>
      if b.1 == i+1 then none else some b.1))
    match h : sourceAt p md i with
    | some (op,actual,brs) =>
      if ok : op = action ∧ actual = xs ∧ branchTargets i brs = targets ∧
          (deferredAt p md i).isNone ∧ op ≠ .inverse then
        return ⟨by
          rw [hr]
          obtain ⟨rfl,rfl,rfl,hd,hi⟩ := ok
          exact Automatic.ordinary h (Option.isNone_iff_eq_none.mp hd) hi⟩
      else none
    | none => none
  | .call id entry ps xs ys =>
    let some (.invoke lf _ _) := p.stmts[i]? | none
    guard (lf == id)
    match h : sourceAt p md i, hc : directCallAt p md i with
    | none, some (f,args,rets) =>
      if ok : f.entry = entry ∧ f.params.map Prod.fst = ps ∧ args = xs ∧ rets = ys then
        return ⟨by
          rw [hr]
          obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
          exact Automatic.direct h hc⟩
      else none
    | _, _ => none

/-- Check every paid and unpaid branch, including the common panic allocator.
There is no reliance on which branch a sample input took. -/
def inspect (p : Sierra) (md : Meta) : Except String (PLift (Matches (strictMeaning p md))) := do
  unless MeteredLayout.declared p do throw "metered wrapper declarations"
  let atSite := fun i => atRow p md i (here i)
  match h : (List.range 52).find? (fun i => (atSite i).isNone) with
  | some i => throw s!"metered wrapper differs at statement {i}"
  | none =>
    return ⟨fun i hi => by
      have someSite : (atSite i).isSome := by
        have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
        cases g : atSite i <;> simp_all
      exact (Option.get _ someSite).down⟩

end HairyCairoChecker.V1.MeteredWrapper
