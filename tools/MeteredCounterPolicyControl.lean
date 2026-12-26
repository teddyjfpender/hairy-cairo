import MeteredCounterPolicyPlan
import MeteredCounterPolicyFailure

/-! Negative controls using two more separately compiled policy
classes. Each has a valid paired execution. Neither is evidence of a
successful one-bit policy. The caller must distinguish these cases
from a deliberately broken witness, which fails even the raw pair. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredTrace

namespace MeteredCounter.Callback.Control

/-- The external test driver supplies original words from Scarb. The
driver checks the selector, entry offset, ports and absence of syscalls. -/
def contractAt (code : Array Felt) : Class := ⟨code,[Policy.method],[]⟩

private def child (j : Job) (cls : Class) (r : Receipt) (t : Route) : Witness :=
  let q := Policy.query true j.owner (j.before.get ownerKey) j.policyBefore (childBudget j.budget)
  Plan.witness {q with cls} Policy.method r t

/-- A felt-returning class demonstrates why mere success is insufficient.
The parent treats 2 as true. The application check rejects that answer. -/
def malformed (j : Job) (cls : Class) : Execution :=
  let q := invoke j.caller j.owner j.before j.amount j.budget
  let a := childBudget j.budget
  let c : Receipt := ⟨⟨false,[2]⟩,a-1570,[],j.policyBefore,16,[1]⟩
  let canonical := expected j.before j.amount j.budget true
  let ops := canonical.ops.map fun op => match op with
    | .invoke g t s xs l tag _ => Op.invoke g t s xs l tag [2]
    | other => other
  let r := {canonical with ops}
  ⟨r,c,j.policyBefore,Plan.witness q external228 r (Plan.main j c.remaining 2) #[2],
   child j cls c (Plan.child (a-10000) 2)⟩

private def blockedChild (g : Nat) : Route :=
  { stack := #[ptr 2 0,word g,ptr 3 0,ptr 4 0,ptr 4 0,ptr 1 0,ptr 5 0,word 1,word g,
      word 0,ptr 1 7,ptr 0 28,word (ascii "blocked"),ptr 1 12,ptr 0 57,ptr 32 0,
      ptr 32 0,ptr 32 1,ptr 2 1,word g,ptr 3 0,word 1,ptr 32 0,ptr 32 1]
    checks := #[g]
    sys := #[]
    path := [reg 7 8 7,reg 9 9 7,reg 10 9 7,reg 11 10 7,reg 13 10 7,reg 26 10 7,
      reg 53 12 12,reg 55 13 12,reg 63 15 15,reg 65 16 15,reg 66 16 15,reg 67 17 15,
      reg 69 18 15,reg 57 18 12,reg 28 18 7,reg 30 19 7,reg 31 20 7,reg 32 21 7,
      reg 34 22 7,reg 35 23 7,reg 36 24 7,exitReg 24] }

/-- A boolean function that panics instead of supplying a bit. Its caller
adds ENTRYPOINT_FAILED and returns the entire two-word panic unchanged. -/
def blocked (j : Job) (cls : Class) : Execution :=
  let q := invoke j.caller j.owner j.before j.amount j.budget
  let g := j.budget-63400
  let left := childBudget j.budget-10000
  let c : Receipt := ⟨⟨true,[ascii "blocked"]⟩,left,[],j.policyBefore,22,[1]⟩
  let r := failed j.before j.budget left c.outcome.words
  let route := Decrease.route j.amount (j.before.get ownerKey) g (g-5000) left 2
  ⟨r,c,j.policyBefore,route.fixture q external228 r,child j cls c (blockedChild left)⟩

end MeteredCounter.Callback.Control
