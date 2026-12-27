import MeteredOZRotationVisits

/-! Join read, write, context and publication responses to the actual
ordered visits. The denied caller reaches only the read and context call. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress
open private executionInfo publish from MeteredOZRotationVisits

namespace MeteredOZ.Rotation.Track
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {p : Track} {cls : Class} {m : Store} {x : Data}

theorem visits_ok (ok : p.Funded x)
    (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    issued m (ctx x) p.stop 0 p.places (p.ops x) := by
  have enough := paid ok
  have cap := ok.ready.budget
  have shift : p.shift ≤ 62990 := coordinateBound p
  have first : pointer m ⟨1,21⟩ = some ⟨3,0⟩ := by
    unfold pointer; rw [view]; rcases p with ⟨_|_|_,n⟩ <;> rfl
  have a : record m (ctx x) 0 = some (.read (p.gas x 76510) ownerKey x.spender) := by
    apply storage (i := 0) (write := false) (gas := p.gas x 76510) (key := ownerKey)
      (value := x.spender) ((Nat.sub_le ..).trans_lt cap) (by unfold gas; omega) (by decide)
      (ok.ready.spender.trans (by decide))
    unfold storagePacket
    rw [view,gas,Nat.sub_sub]
    rcases p with ⟨_|_|_,n⟩ <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have b := executionInfo ok view
  by_cases denied : p.route = .denied
  · simp [places,ops,stop,denied,issued,first,Op.size,a,b]
  have room : p.shift ≤ 47990 := by
    rw [coordinate]; split <;> first | contradiction | decide
  have second : pointer m ⟨1,44⟩ = some ⟨3,12⟩ := by
    unfold pointer; rw [view]
    rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (denied rfl) | rfl
  have third : pointer m ⟨1,70⟩ = some ⟨3,33⟩ := by
    unfold pointer; rw [view]
    rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (denied rfl) | rfl
  have c : record m (ctx x) 12 = some (.write (p.gas x 82510) pendingKey 0) := by
    apply storage (i := 12) (write := true) (gas := p.gas x 82510) (key := pendingKey)
      (value := 0) ((Nat.sub_le ..).trans_lt cap) (by unfold gas; omega) (by decide) (by decide)
    unfold storagePacket
    rw [view,gas,Nat.sub_sub]
    rcases p with ⟨_|_|_,n⟩ <;> first
      | exact False.elim (denied rfl)
      | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have d : record m (ctx x) 19 = some (.read (p.gas x 87510) ownerKey x.spender) := by
    apply storage (i := 19) (write := false) (gas := p.gas x 87510) (key := ownerKey)
      (value := x.spender) ((Nat.sub_le ..).trans_lt cap) (by unfold gas; omega) (by decide)
      (ok.ready.spender.trans (by decide))
    unfold storagePacket
    rw [view,gas,Nat.sub_sub]
    rcases p with ⟨_|_|_,n⟩ <;> first
      | exact False.elim (denied rfl)
      | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have e : record m (ctx x) 26 = some (.write (p.gas x 92510) ownerKey p.replacement) := by
    apply storage (i := 26) (write := true) (gas := p.gas x 92510) (key := ownerKey)
      (value := p.replacement) ((Nat.sub_le ..).trans_lt cap) (by unfold gas; omega) (by decide)
      (ok.typed.trans (by decide))
    unfold storagePacket
    rw [view,gas,Nat.sub_sub]
    rcases p with ⟨_|_|_,n⟩ <;> first
      | exact False.elim (denied rfl)
      | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have f := publish ok denied view
  cases h : p.route <;> simp [h] at f denied <;>
    simp [places,ops,stop,h,issued,first,second,third,Op.size,a,b,c,d,e,f]

#print axioms visits_ok
end MeteredOZ.Rotation.Track
