import MeteredOZRotationReceipt

/-! The replacement and both reads of the old owner use genuine address
splits. Check all ten range slots on the mutation and the first seven on
the short rejection path, including each biased remainder. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress
open MeteredPayment (B)
open private v k g from MeteredOZRotationTape

namespace MeteredOZ.Rotation.Track
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {p : Track} {x : Data}

private theorem narrow (h : p.Funded x) (c : Cell) (hc : c ∈ p.range) :
    ∃ f : Felt, c.eval x = .felt f ∧ f.val < B := by
  have hi : x.spender / limb < B :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < limb)).mpr h.ready.spender
  have lo : x.spender % limb < limb := Nat.mod_lt _ (by decide)
  have newHi : p.replacement / limb < B :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < limb)).mpr h.typed
  have newLo : p.replacement % limb < limb := Nat.mod_lt _ (by decide)
  have gas := h.ready.budget
  have biasEq : bias + limb = B := by decide
  have small : 2^64 < B := by decide
  unfold range at hc
  split at hc <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  all_goals rcases hc with ((rfl|rfl|rfl|rfl)|(rfl|rfl|rfl)) | rfl | rfl | rfl
  all_goals simp only [v,k,g,Cell.eval,Term.eval,word,Value.felt.injEq]
  all_goals refine ⟨_,rfl,?_⟩
  all_goals simp only [Felt.ofNat]
  all_goals apply (Nat.mod_le _ feltModulus).trans_lt
  all_goals omega

theorem rangePort {m : Store} {cls : Class} (ok : p.Funded x)
    (view : m.read = MeteredPayment.Progress.read (tape p cls) x) :
    Builtin.validateAll [Port.rc.binding p.used (p.height-5-1)] m := by
  let a : Builtin.Allocation := ⟨2,p.used,p.used,some ⟨1,p.height-5-1⟩⟩
  have len : p.range.length = p.used := by rcases p with ⟨_|_|_,n⟩ <;> rfl
  have slot (i : Nat) : m.read ⟨2,i⟩ = (p.range[i]?).map (Cell.eval x) := by
    rw [view]
    simp [MeteredPayment.Progress.read,tape,Track.segment,Track.payload,base]
  have pass : (Builtin.RangeCheck.binding .standard a).validate m := by
    rw [Builtin.RangeCheck.validate_iff]
    refine ⟨?_,⟨?_,Or.inr ?_⟩,?_,?_⟩
    · rcases p with ⟨_|_|_,n⟩ <;> dsimp only [a,Track.used,Track.height] <;> decide
    · rintro ⟨s,i⟩ v h hs
      change s = 2 at hs
      subst s
      rw [slot] at h
      obtain ⟨_,present,_⟩ := Option.map_eq_some_iff.mp h
      change i < p.used
      rw [← len]
      exact (List.getElem?_eq_some_iff.mp present).choose
    · rw [view]
      rcases p with ⟨_|_|_,n⟩ <;> rfl
    · unfold Builtin.Binding.StopMatches
      rw [Builtin.RangeCheck.stop,view]
      rcases p with ⟨_|_|_,n⟩ <;> rfl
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
end MeteredOZ.Rotation.Track
