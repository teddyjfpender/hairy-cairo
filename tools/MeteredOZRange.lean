import MeteredOZReceipt

/-! Standard range-check builtin, including every assigned cell and the
returned stop pointer. Owner uses a split address, supply uses two u128s. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open MeteredPayment (B)
variable {p : View} {x : Data}

private theorem narrow (h : Ready .balances x) (c : Cell) (hc : c ∈ p.range) :
    ∃ f : Felt, c.eval x = .felt f ∧ f.val < B := by
  have hi : x.spender / limb < B := (Nat.div_lt_iff_lt_mul (by decide : 0 < limb)).mpr h.spender
  have lo : x.spender % limb < limb := Nat.mod_lt _ (by decide)
  have py := h.payer
  have r := h.recipient
  have gas := h.budget
  have biasEq : bias + limb = B := by decide
  have small : 2^64 < B := by decide
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hc
  refine ⟨t.eval x,rfl,?_⟩
  unfold View.rangeTerms at mem
  split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals repeat' rcases mem with rfl | mem
  all_goals simp only [Term.eval,Felt.ofNat]
  all_goals apply (Nat.mod_le _ feltModulus).trans_lt
  all_goals omega

theorem rangePort {m : Store} {cls : Class} (ok : Ready .balances x)
    (view : m.read = MeteredPayment.Progress.read (tape p cls) x) :
    Builtin.validateAll [Port.rc.binding p.used (p.height-5-1)] m := by
  let a : Builtin.Allocation := ⟨2,p.used,p.used,some ⟨1,p.height-5-1⟩⟩
  have len : p.range.length = p.used := by cases p <;> rfl
  have slot (i : Nat) : m.read ⟨2,i⟩ = (p.range[i]?).map (Cell.eval x) := by
    rw [view]
    simp [MeteredPayment.Progress.read,tape,View.segment,View.payload]
  have pass : (Builtin.RangeCheck.binding .standard a).validate m := by
    rw [Builtin.RangeCheck.validate_iff]
    refine ⟨?_,⟨?_,Or.inr ?_⟩,?_,?_⟩
    · cases p <;> decide
    · rintro ⟨s,i⟩ v h hs
      change s = 2 at hs
      subst s
      rw [slot] at h
      obtain ⟨_,present,_⟩ := Option.map_eq_some_iff.mp h
      change i < p.used
      rw [← len]
      exact (List.getElem?_eq_some_iff.mp present).choose
    · rw [view]
      cases p <;> rfl
    · unfold Builtin.Binding.StopMatches
      rw [Builtin.RangeCheck.stop,view]
      cases p <;> rfl
    · intro i hi
      change i < p.used at hi
      rw [← len] at hi
      obtain ⟨f,eq,small⟩ := narrow ok _ (List.getElem_mem hi)
      refine ⟨f,?_,small⟩
      rw [← eq]
      exact (slot i).trans (by rw [List.getElem?_eq_getElem hi]; rfl)
  rw [Builtin.validateAll_iff]
  exact ⟨by simp,fun b hb =>
    (List.mem_singleton.mp hb).symm ▸ (Builtin.Binding.validate_iff _ _).mp pass⟩

#print axioms rangePort
end MeteredOZ
