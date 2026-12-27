import MeteredPaymentKernelEquation

/-! One proof-generating transition. Failure has no children list.
In contrast, a successful empty list discharges the pending obligation.
The kernel verifies a refinement to Flow.prove for each possible case. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit MeteredPayment
namespace MeteredPaymentKernel

def tick (t : Flow.Goal) (s : State) (i : DecodedInstruction) (k : Nat) : Option (List State) :=
  match i.opcode with
  | .ret => if ret s i then retKids s t else none
  | .call => if allowsCall s i then some [inward s k] else none
  | .assertEq =>
    if encoded s i then
      some (if equation s i k = trap s then [] else [lift s i k])
    else none
  | .nop =>
    match i.pcUpdate with
    | .jump => none
    | .jumpRel => if allowsJump s i k then some [{s with pc := s.pc+k}] else none
    | .regular => if allowsSpace s i k then some [{s with pc := s.pc+2, ap := s.ap+k}] else none
    | .jnz =>
      if allowsBranch s i k then
        some (branchA s i k :: (if Fact.lit (atOffset s i) 1 ∈ s.fs then [] else [branchB s i]))
      else none

variable {q : Class} {t : Flow.Goal} {s : State} {n : Nat} {i : DecodedInstruction}
  {kids : List State}

theorem tick_ok (h : Decoded q s i) (sz : s.pc+1 < (code q).size)
    (ok : tick t s i (nextWord q s.pc) = some kids)
    (below : ∀ child ∈ kids, State.Valid child q t n) : s.Valid q t (n+1) := by
  unfold tick at ok
  cases op : i.opcode with
  | ret =>
    simp only [op] at ok
    split at ok <;> try contradiction
    exact return_valid h op (by assumption) ok below
  | call =>
    simp only [op] at ok
    split at ok <;> try contradiction
    cases ok
    exact valid_call h sz op (by assumption) (below _ List.mem_cons_self)
  | assertEq =>
    simp only [op] at ok
    split at ok <;> try contradiction
    cases ok
    refine valid_equation h sz op (by assumption) ?_
    intro live
    rw [if_neg live] at below
    exact below _ List.mem_cons_self
  | nop =>
    simp only [op] at ok
    cases how : i.pcUpdate with
    | jump => simp [how] at ok
    | jumpRel =>
      simp only [how] at ok
      split at ok <;> try contradiction
      cases ok
      exact valid_jump h sz op how (by assumption) (below _ List.mem_cons_self)
    | regular =>
      simp only [how] at ok
      split at ok <;> try contradiction
      cases ok
      exact valid_space h sz op how (by assumption) (below _ List.mem_cons_self)
    | jnz =>
      simp only [how] at ok
      split at ok <;> try contradiction
      cases ok
      refine valid_branch h sz op how (by assumption) (below _ List.mem_cons_self) ?_
      intro reachable
      rw [if_neg reachable] at below
      exact below _ (List.mem_cons_of_mem _ List.mem_cons_self)

#print axioms tick_ok
end MeteredPaymentKernel
