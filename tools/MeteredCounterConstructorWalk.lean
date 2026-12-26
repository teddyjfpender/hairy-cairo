import MeteredCounterConstructorPlan

/-! Check the shared constructor prefixes against the real Cairo CPU.
The unknown suffix of the system buffer cannot affect any executed step
before the syscall site. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Constructor
set_option maxRecDepth 8192
variable {g counter account : Nat} {q : Request} {r : Receipt}

local notation "atPC" => opcode (image contract)
private abbrev width := AddressTest.unit

-- The 28-edge funded getter exhausted 1,200,000 heartbeats. Keep the
-- 33-edge common prefix in one proof, with its stack and system context.
set_option maxHeartbeats 2500000 in
theorem firstWalk (args : q.args = calldata counter account)
    (valid : account < 2^251) (bound : g < 2^64) (tail : Route) :
    ((beginWrite counter account g).before tail).Slice q r (initial constructorEntry)
      (beginWrite counter account g).path (reg 444 27 7) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  obtain ⟨upper,_,_,shift,eq⟩ := AddressTest.limbs valid
  let h := account / width
  let l := account % width
  have gas : g+15750 < feltModulus := by have : 2^64+15750 < feltModulus := (by decide); omega
  have rc : l+(2^128-width) < feltModulus := by
    rw [Nat.add_comm]; exact shift.trans (by decide)
  have actual : q.args = calldata counter account := args
  cases q with
  | mk profile cls kind context values budget world maxSteps =>
    change values = calldata counter account at actual
    subst values
    simp only [beginWrite,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
    repeat' apply And.intro
    · exact Route.run base prog read (atPC 344) ⟨word 1,ptr 5 0,word 7⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 351) ⟨word (15750+g),word g,word 15750⟩ rfl rfl rfl
        (Route.addLeft _ _ _ _ _ gas rfl rfl rfl)
    · exact Route.run base prog read (atPC 353) ⟨word g,ptr 2 0,word g⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 354) ⟨ptr 4 2,word 2,ptr 4 0⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 355) ⟨word 2,ptr 5 0,word 4⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 359) ⟨word counter,ptr 4 0,word counter⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 360) ⟨word 1,ptr 5 0,word 22⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 382) ⟨word counter,ptr 2 0,word counter⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 383) ⟨ptr 4 1,ptr 4 0,word 1⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 385) ⟨ptr 4 2,ptr 5 0,ptr 4 2⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 386) ⟨ptr 4 2,word 1,ptr 4 1⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 387) ⟨word 1,ptr 5 0,word 4⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 391) ⟨word account,ptr 4 1,word account⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 392) ⟨word 1,ptr 5 0,word 14⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 406) ⟨word (h*width),word h,word width⟩ rfl rfl rfl
        (Route.multiplied _ _ _ _ _ _ (upper.trans (by decide)) (by decide) rfl rfl rfl rfl)
    · exact Route.run base prog read (atPC 408) ⟨word account,word (h*width),word l⟩ rfl rfl rfl
        (Route.total _ _ _ _ _ _ (valid.trans (by decide)) eq rfl rfl rfl)
    · exact Route.run base prog read (atPC 409) ⟨word h,ptr 2 0,word h⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 410) ⟨word l,ptr 2 0,word l⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 411) ⟨word ((2^128-width)+l),word l,word (2^128-width)⟩
        rfl rfl rfl (Route.addLeft _ _ _ _ _ rc rfl rfl rfl)
    · exact Route.run base prog read (atPC 413) ⟨word ((2^128-width)+l),ptr 2 0,word ((2^128-width)+l)⟩
        rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 414) ⟨ptr 4 2,ptr 4 1,word 1⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 416) ⟨ptr 4 2,ptr 5 0,ptr 4 2⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 417) ⟨ptr 4 2,word 0,ptr 4 2⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 418) ⟨word 0,ptr 5 0,word 4⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 420) ⟨ptr 5 0,ptr 5 0,word 13⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 433) ⟨word 0,ptr 5 0,word 0⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 435) ⟨word key,ptr 5 0,word key⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 437)
        ⟨word (ascii "StorageWrite"),ptr 5 0,word (ascii "StorageWrite")⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 439)
        ⟨word (ascii "StorageWrite"),ptr 3 0,word (ascii "StorageWrite")⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 440) ⟨word g,ptr 3 0,word g⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)
    · exact Route.run base prog read (atPC 441) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 442) ⟨word key,ptr 3 0,word key⟩ rfl rfl rfl rfl
    · exact Route.run base prog read (atPC 443) ⟨word counter,ptr 3 0,word counter⟩ rfl rfl rfl
        (Route.asserted _ _ _ _ rfl rfl rfl)

-- The first write succeeds. This fragment constrains the second request,
-- including its exact gas, key and unmodified 251-bit argument.
set_option maxHeartbeats 800000 in
theorem secondWalk (counter account g left : Nat) (tail : Route) :
    ((beginWrite counter account g).before ((nextWrite account left).before tail)).Slice
      q r (reg 444 27 7) (nextWrite account left).path (reg 459 32 7) := by
  intro m c base prog read ys rest
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [nextWrite,List.cons_append,List.nil_append,checkSteps,Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 444) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 445) ⟨word 0,ptr 5 0,word 40⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 447) ⟨word left,ptr 3 0,word left⟩ rfl rfl rfl
      (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 448) ⟨word 0,ptr 5 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 450) ⟨word ownerKey,ptr 5 0,word ownerKey⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 452)
      ⟨word (ascii "StorageWrite"),ptr 5 0,word (ascii "StorageWrite")⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 454)
      ⟨word (ascii "StorageWrite"),ptr 3 0,word (ascii "StorageWrite")⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 455) ⟨word left,ptr 3 0,word left⟩ rfl rfl rfl
      (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 456) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 457) ⟨word ownerKey,ptr 3 0,word ownerKey⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 458) ⟨word account,ptr 3 0,word account⟩ rfl rfl rfl
      (Route.asserted _ _ _ _ rfl rfl rfl)

#print axioms firstWalk
#print axioms secondWalk
end MeteredCounter.Constructor
