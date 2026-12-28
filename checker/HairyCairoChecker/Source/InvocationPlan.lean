import HairyCairoChecker.Source.ProgramProof

/-!
# Reading the statements of a Sierra program by name

A plan lists the expected statements of a program. `Matches` compares it with the parsed program: each statement
is resolved through the declarations, and then the generic arguments, the variables, the order of the branches and
their targets are compared. The identifiers stay those of the program. An argument of an unknown kind is refused,
and so is an operation without a declaration.
-/

namespace HairyCairoChecker.Source.InvocationPlan

open HairyCairoChecker.V1
open Lean (Json)

/-- A nominal generic argument. Integer values and type IDs are disjoint. -/
inductive Arg where
  /-- Concrete type identifier. -/
  | ty (id : Nat)
  /-- Exact signed integer. -/
  | value (n : Int)
  /-- Concrete called function. -/
  | fn (id : Nat)
  deriving DecidableEq

/-- Only the three unambiguous variants of this sublanguage. -/
def parse (j : Json) : Option Arg := do
  if (certFields j "type argument" ["Type"]).isOk then return .ty (← typeArg j)
  if (certFields j "value argument" ["Value"]).isOk then return .value (← valueArg j)
  guard (certFields j "function argument" ["UserFunc"]).isOk
  return .fn (← idOf (← (j.getObjVal? "UserFunc").toOption) |>.toOption)

/-- The independent plan for a single original statement. -/
inductive Row where
  /-- The explicit return variables in order. -/
  | ret (xs : List Nat)
  /-- All generic arguments, operand IDs, targets and output IDs. -/
  | invoke (name : String) (generic : List Arg) (xs : List Nat)
      (branches : List (Option Nat × List Nat))
  deriving DecidableEq

/-- Canonical fallthrough. -/
def next (name : String) (generic : List Arg) (inputs outputs : List Nat) : Row :=
  .invoke name generic inputs [(none,outputs)]

/-- A typed stack materialization. -/
def store (id x y : Nat) := next "store_temp" [.ty id] [x] [y]

/-- The unique metadata alignment statement of a branch. -/
def align := next "branch_align" [] [] []

/-- A direct jump to the expected successor. -/
def jump (i : Nat) : Row := .invoke "jump" [] [] [(some i,[])]

/-- Ordered destinations and variable lists. -/
def edges (brs : List SBranch) := brs.map (fun b => (b.target,b.results))

/-- Every index uses the declaration found by the actual checker. -/
def read (p : V1.Sierra) (i : Nat) : Option Row := do
  match ← p.stmts[i]? with
  | .ret xs => return .ret xs
  | .invoke lf xs brs =>
    let d ← p.libfuncs.lookup lf
    return .invoke d.generic (← d.args.mapM parse) xs (edges brs)

/-- Check exact length, all declarations, and all sites. -/
def Matches (p : V1.Sierra) (plan : List Row) : Prop :=
  p.stmts.size = plan.length ∧ (p.libfuncs.map Prod.fst).Nodup ∧
    (p.libfuncs.all fun d => p.stmts.any fun s => match s with
      | .invoke lf _ _ => lf == d.1
      | .ret _ => false) ∧
    (List.range p.stmts.size).all (fun i => decide (read p i = plan[i]?))

instance (p : V1.Sierra) (plan : List Row) : Decidable (Matches p plan) := by
  unfold Matches
  infer_instance

variable {p : V1.Sierra} {plan : List Row} {i : Nat}

theorem Matches.atIndex (h : Matches p plan) (i : Nat) (hi : i < p.stmts.size) :
    read p i = plan[i]? :=
  of_decide_eq_true (List.all_eq_true.mp h.2.2.2 i (List.mem_range.mpr hi))

/-- Pointwise inversion of the plan retains the exact lookup at this site. -/
theorem Matches.invocation {name : String} {generic : List Arg} {xs : List Nat}
    {bs : List (Option Nat × List Nat)} (h : Matches p plan)
    (expected : plan[i]? = some (.invoke name generic xs bs)) :
    ∃ lf d brs, p.stmts[i]? = some (.invoke lf xs brs) ∧ p.libfuncs.lookup lf = some d ∧
      d.generic = name ∧ d.args.mapM parse = some generic ∧ edges brs = bs := by
  have hi : i < p.stmts.size := h.1.symm ▸ (List.getElem?_eq_some_iff.mp expected).choose
  have exactRow := (h.atIndex i hi).trans expected
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,pure] at exactRow
  obtain ⟨stmt,inv,k⟩ := exactRow
  cases stmt with
  | ret => cases k
  | invoke lf args brs =>
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Row.invoke.injEq] at k
    obtain ⟨d,decl,_,gen,name,rfl,rfl,rfl⟩ := k
    exact ⟨lf,d,brs,inv,decl,name,gen,rfl⟩

end HairyCairoChecker.Source.InvocationPlan
