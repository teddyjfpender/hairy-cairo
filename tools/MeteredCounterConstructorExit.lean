import MeteredCounterConstructorWalk

/-! The three funded constructor suffixes. Each one is connected to the
same CPU and the same installed store as the shared entry prefix. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Constructor
set_option maxRecDepth 8192
variable {g counter account : Nat} {q : Request} {r : Receipt}

local notation "atPC" => opcode (image contract)

private theorem firstPanic (counter account g : Nat) :
    ((beginWrite counter account g).before (rejectWrite .counter g)).Slice
      q r (reg 444 27 7) (rejectWrite .counter g).path (exitReg 34) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  simp only [rejectWrite,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 444) ⟨word 1,ptr 3 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 445) ⟨word 1,ptr 5 0,word 40⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 485) ⟨ptr 2 5,ptr 2 0,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 487) ⟨word g,ptr 3 0,word g⟩ rfl rfl rfl
      (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 488) ⟨ptr 3 9,ptr 3 0,word 9⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 490) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 492) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 493) ⟨ptr 32 1,ptr 3 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 494) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

private theorem secondPanic (counter account g left : Nat) :
    ((beginWrite counter account g).before ((nextWrite account left).before (rejectWrite .owner left))).Slice
      q r (reg 459 32 7) (rejectWrite .owner left).path (exitReg 39) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [rejectWrite,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 459) ⟨word 1,ptr 3 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 460) ⟨word 1,ptr 5 0,word 15⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 475) ⟨ptr 2 5,ptr 2 0,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 477) ⟨word left,ptr 3 0,word left⟩ rfl rfl rfl
      (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 478) ⟨ptr 3 16,ptr 3 0,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 480) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 482) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 483) ⟨ptr 32 1,ptr 3 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 484) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

private theorem fullReturn (counter account g left gas : Nat) :
    ((beginWrite counter account g).before ((nextWrite account left).before (finishWrite gas))).Slice
      q r (reg 459 32 7) (finishWrite gas).path (exitReg 41) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [finishWrite,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 459) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 460) ⟨word 0,ptr 5 0,word 15⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 462) ⟨word gas,ptr 3 0,word gas⟩ rfl rfl rfl
      (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 463) ⟨ptr 5 0,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 465) ⟨ptr 2 5,ptr 2 0,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 467) ⟨word gas,ptr 5 0,word gas⟩ rfl rfl rfl
      (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 468) ⟨ptr 3 14,ptr 3 0,word 14⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 470) ⟨word 0,ptr 5 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 472) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 473) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 474) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

theorem walked (stage : RouteKind) (args : q.args = calldata counter account)
    (valid : account < 2^251) (bound : g < 2^64) :
    (stage.plan counter account g).Walked q constructorEntry r := by
  let mid := nextWrite account (g-5000)
  apply Route.Slice.close
  cases stage with
  | firstFails =>
    exact (firstWalk args valid bound (rejectWrite .counter g)).trans (firstPanic counter account g)
  | secondFails =>
    let last := rejectWrite .owner (g-5000)
    exact (firstWalk args valid bound (mid.before last)).trans
      ((secondWalk counter account g (g-5000) last).trans (secondPanic counter account g (g-5000)))
  | writes =>
    let last := finishWrite (g-5000-5000)
    exact (firstWalk args valid bound (mid.before last)).trans
      ((secondWalk counter account g (g-5000) last).trans (fullReturn counter account g (g-5000) (g-5000-5000)))

#print axioms walked
end MeteredCounter.Constructor
