import MeteredOZReceipt

/-! Prove the exact syscall count and ordered storage records including gas.
The original entry and both supply wrappers reach fixed FP-relative sites. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Places := List (Option (Address × Nat))

def View.places (p : View) : Places :=
  if p = .owner then [some (⟨1,2⟩,0)]
  else [some (⟨1,12⟩,0),some (⟨1,12⟩,7)]

def sightings (cls : Class) (p : View) : Places :=
  ((initial p.entry :: p.rows).dropLast.flatMap fun r =>
    ((cls.sites.filter fun s => r.pc.segment == 0 && s.pc == r.pc.offset).map (Site.atStep r)))

variable {p : View} {cls : Class} {m : Store} {x : Data}

theorem seen (s : World) (limit : Nat) (found : sightings cls p = p.places) :
    visits cls.sites (witness p cls s x limit).fixture = p.places := by
  change (initial p.entry :: p.rows.toArray.toList).dropLast.flatMap _ = _
  rw [List.toList_toArray]
  exact found

theorem visits_ok (ok : Ready .balances x)
    (view : m.read = MeteredPayment.Progress.read (tape p cls) x) :
    Metered.issued m (p.ctx x) p.stop 0 p.places (p.ops x) := by
  have paid : 53920 ≤ x.budget := ok.paid
  have gas := ok.budget
  by_cases who : p = .owner
  · subst p
    have atSys : pointer m ⟨1,2⟩ = some ⟨3,0⟩ := by unfold pointer; rw [view]; rfl
    have entry : record m (View.owner.ctx x) 0 =
        some (.read (x.budget-48920) ownerKey x.spender) := by
      apply storage (i := 0) (write := false) (key := ownerKey) (gas := x.budget-48920)
        (value := x.spender) (by omega) (by omega) (by decide) (ok.spender.trans (by decide))
      unfold storagePacket
      rw [view,Nat.sub_sub]
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp [View.places,View.ops,View.stop,View.shift,View.prepay,Nat.sub_sub,
      Metered.issued,atSys,Op.size,entry]
  · have atSys : pointer m ⟨1,12⟩ = some ⟨3,0⟩ := by
      unfold pointer
      rw [view]
      cases p <;> first | contradiction | rfl
    have a : record m (p.ctx x) 0 =
        some (.read (x.budget-43920) supplyKey x.payer) := by
      apply storage (i := 0) (write := false) (key := supplyKey) (gas := x.budget-43920)
        (value := x.payer) (by omega) (by omega) (by decide) (ok.payer.trans (by decide))
      unfold storagePacket
      rw [view,Nat.sub_sub]
      cases p <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have b : record m (p.ctx x) 7 =
        some (.read (x.budget-48920) (supplyKey+1) x.recipient) := by
      apply storage (i := 7) (write := false) (key := supplyKey+1) (gas := x.budget-48920)
        (value := x.recipient) (by omega) (by omega) (by decide) (ok.recipient.trans (by decide))
      unfold storagePacket
      rw [view,Nat.sub_sub]
      cases p <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp [View.places,View.ops,View.stop,View.shift,View.prepay,who,Nat.sub_sub,
      Metered.issued,atSys,Op.size,a,b]

#print axioms seen
#print axioms visits_ok
end MeteredOZ
