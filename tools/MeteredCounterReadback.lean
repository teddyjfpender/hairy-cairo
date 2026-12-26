import MeteredCounterPolicy

/-! An application property across two separate checked calls. One extra
unit of constructor gas determines whether the getter sees the new value
or the original one. No bound on the old journal or private witnesses. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredSchedule

namespace MeteredCounter.Policy

private def peek (caller : AddressValue) : Limits := ⟨caller,⟨19480,by decide⟩,28⟩

def roundTrip (caller : AddressValue) (gas : Fin (2^64)) (n : Amount) (other : AddressValue) :=
  [create ⟨caller,gas,55⟩ n other,read (peek caller)]

variable {table : MeteredClass.Table} {s t : World} {rs : List Receipt}

/-- Only the second write fails at 35,749 gas. At 35,750 it commits.
In either case the next call reads precisely the published state. -/
theorem readback (typed : MeteredABI.validate table)
    (rows : contract.entries = table.map Prod.fst) (address caller : AddressValue)
    (n : Amount) (other : AddressValue) (valid : Valid s)
    (gas : Fin (2^64)) (paid : 30750 ≤ gas.val) :
    observed contract table address.val s (roundTrip caller gas n other) rs t ↔
    let first := Constructor.result s n.val other.val gas.val
    rs = [first,success first.after 19480] ∧
      t = (if gas.val < 35750 then s else Constructor.after s n.val other.val) := by
  have laws : ∀ c ∈ roundTrip caller gas n other, Exact contract table address.val Valid c := by
    simp only [roundTrip,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl)
    · exact initialize_exact typed rows address _ _ _
    · exact read_exact typed rows address _
  rw [history laws valid]
  have fits : (create ⟨caller,gas,55⟩ n other).fits s := by
    refine ⟨show 10000 ≤ gas.val by omega,?_⟩
    change (Constructor.result s n.val other.val gas.val).steps ≤ 55
    unfold Constructor.result
    rw [if_neg (show ¬gas.val < 25750 by omega),if_neg (Nat.not_lt.mpr paid)]
    split
    · exact show 53 ≤ 55 by decide
    · exact show 55 ≤ 55 by decide
  have fits' (w : World) : (read (peek caller)).fits w :=
    ⟨show 10000 ≤ 19480 by decide,show 28 ≤ 28 by decide⟩
  have settled : (Constructor.result s n.val other.val gas.val).after =
      (if gas.val < 35750 then s else Constructor.after s n.val other.val) := by
    unfold Constructor.result
    rw [if_neg (show ¬gas.val < 25750 by omega),if_neg (Nat.not_lt.mpr paid)]
    split <;> rfl
  unfold roundTrip
  rw [model_cons]
  constructor
  · rintro ⟨_,_,rfl,rest⟩
    obtain ⟨_,xs,rfl,last⟩ := model_cons.mp rest
    rw [model] at last
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
    exact ⟨rfl,settled⟩
  · rintro ⟨rfl,final⟩
    refine ⟨fits,_,rfl,model_cons.mpr ⟨fits' _,[],?_,?_⟩⟩
    · rfl
    · rw [← settled] at final
      subst t
      rfl

#print axioms readback
end MeteredCounter.Policy
