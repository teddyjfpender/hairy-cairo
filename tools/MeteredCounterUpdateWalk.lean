import MeteredCounterUpdatePlan

/-! Check the common CPU prefixes and the first storage panic at both
actual system sites. The private tail can include further syscalls. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Update
set_option maxRecDepth 8192

variable {u : Update} {amount g : Nat} {q : Request} {r : Receipt}
local notation "atPC" => opcode (image contract)
local macro "both" k:ident : term => `(by cases ($k) <;> rfl)

-- As with the 60-edge shared withdrawal, use a finite budget for the
-- two 25-edge prefixes. The getter exceeded 1,200,000 at 28 edges.
set_option maxHeartbeats 3000000 in
theorem firstWalk (u : Update) (args : q.args = calldata amount) (bound : g < 2^64)
    (tail : Route) :
    ((u.start amount g).before tail).Slice q r (initial u.meth.row)
      (u.start amount g).path (reg (u.child+10) 24 21) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  have gas : g+u.meth.fee < feltModulus := by
    have cap : u.meth.fee < 65536 := by cases u <;> decide
    have : 2^64+65536 < feltModulus := by decide
    omega
  rw [show initial u.meth.row = reg u.pc 7 7 by cases u <;> rfl]
  cases q with
  | mk profile cls kind context values budget world maxSteps =>
    change values = calldata amount at args
    subst values
    simp only [start,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
    repeat' apply And.intro
    · exact Route.run base prog read (atPC u.pc) ⟨word 1,ptr 5 0,word 7⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+7)) ⟨word (u.meth.fee+g),word g,word u.meth.fee⟩
        (both u) (both u) (both u) (Route.addLeft _ _ _ _ _ gas (both u) (both u) (both u))
    · exact Route.run base prog read (atPC (u.pc+9)) ⟨word g,ptr 2 0,word g⟩
        (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
    · exact Route.run base prog read (atPC (u.pc+10)) ⟨ptr 4 1,word 1,ptr 4 0⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+11)) ⟨word 1,ptr 5 0,word 4⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+15)) ⟨word amount,ptr 4 0,word amount⟩
        (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
    · exact Route.run base prog read (atPC (u.pc+16)) ⟨word 1,ptr 5 0,word 22⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+38)) ⟨word amount,ptr 2 0,word amount⟩
        (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
    · exact Route.run base prog read (atPC (u.pc+39)) ⟨ptr 4 1,ptr 4 0,word 1⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+41)) ⟨ptr 4 1,ptr 5 0,ptr 4 1⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+42)) ⟨ptr 4 1,word 0,ptr 4 1⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+43)) ⟨word 0,ptr 5 0,word 4⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+45)) ⟨ptr 5 0,ptr 5 0,word 13⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+58)) ⟨ptr 2 2,ptr 2 0,word 2⟩ (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+60)) ⟨word g,ptr 5 0,word g⟩
        (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
    · exact Route.run base prog read (atPC (u.pc+61)) ⟨ptr 3 0,ptr 5 0,ptr 3 0⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.pc+62)) ⟨word amount,ptr 5 0,word amount⟩
        (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
    · exact Route.run base prog read (atPC (u.pc+63)) ⟨ptr 1 7,ptr 0 u.resume,word (u.child-(u.pc+63))⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC u.child) ⟨word 0,ptr 0 u.resume,word 0⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.child+2)) ⟨word u.slot,ptr 0 u.resume,word u.slot⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.child+4)) ⟨word (ascii "StorageRead"),ptr 0 u.resume,word (ascii "StorageRead")⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.child+6)) ⟨word (ascii "StorageRead"),ptr 3 0,word (ascii "StorageRead")⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.child+7)) ⟨word g,ptr 3 0,word g⟩
        (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
    · exact Route.run base prog read (atPC (u.child+8)) ⟨word 0,ptr 3 0,word 0⟩
        (both u) (both u) (both u) (both u)
    · exact Route.run base prog read (atPC (u.child+9)) ⟨word u.slot,ptr 3 0,word u.slot⟩
        (both u) (both u) (both u) (both u)

theorem paidWalk (u : Update) (amount g stored left : Nat) (tail : Route) :
    ((u.start amount g).before ((u.paid stored left).before tail)).Slice q r
      (reg (u.child+10) 24 21) (u.paid stored left).path (reg (u.child+14) 26 21) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [paid,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC (u.child+10)) ⟨word 0,ptr 3 0,word 0⟩ (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.child+11)) ⟨word 0,ptr 0 u.resume,word (u.refused-(u.child+11))⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.child+13)) ⟨word stored,ptr 3 0,word stored⟩
      (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))

-- Two 18-edge abort continuations and their complete local frames.
set_option maxHeartbeats 2000000 in
theorem failedWalk (u : Update) (amount g : Nat) :
    ((u.start amount g).before (u.denied g)).Slice q r
      (reg (u.child+10) 24 21) (u.denied g).path (exitReg (u.halt+12)) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  simp only [denied,finalPanic,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC (u.child+10)) ⟨word 1,ptr 3 0,word 1⟩ (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.child+11)) ⟨word 1,ptr 0 u.resume,word (u.refused-(u.child+11))⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC u.refused) ⟨ptr 0 u.resume,ptr 0 u.resume,word (u.halt-25)⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.refused+2)) ⟨ptr 2 2,ptr 0 u.resume,ptr 2 2⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.refused+3)) ⟨word g,ptr 3 0,word g⟩
      (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
  · exact Route.run base prog read (atPC (u.refused+4)) ⟨ptr 3 8,ptr 3 0,word 8⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.refused+6)) ⟨word 1,ptr 0 u.resume,word 1⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.refused+8)) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.refused+9)) ⟨ptr 32 1,ptr 3 0,ptr 32 1⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.refused+10)) ⟨ptr 1 7,ptr 0 u.resume,ptr 0 u.resume⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC u.resume) ⟨word 1,ptr 5 0,word 12⟩ (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.resume+12)) ⟨ptr 2 2,ptr 5 0,ptr 2 2⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.resume+13)) ⟨word g,ptr 5 0,word g⟩
      (both u) (both u) (both u) (Route.asserted _ _ _ _ (both u) (both u) (both u))
  · exact Route.run base prog read (atPC (u.resume+14)) ⟨ptr 3 8,ptr 5 0,ptr 3 8⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.resume+15)) ⟨word 1,ptr 5 0,word 1⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.resume+17)) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.resume+18)) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩
      (both u) (both u) (both u) (both u)
  · exact Route.run base prog read (atPC (u.resume+19)) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩
      (both u) (both u) (both u) (both u)

#print axioms firstWalk
#print axioms paidWalk
#print axioms failedWalk
end MeteredCounter.Update
