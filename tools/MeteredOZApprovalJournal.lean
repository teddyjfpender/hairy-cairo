import MeteredOZApprovalReceipt
import MeteredPaymentReply

/-! Explicit event keys and amount, System requests, charged responses and
the short branch which fails after both grant writes. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress
open MeteredOZ.Spend (approveEntry approved grant_lt)

namespace MeteredOZ.Approval.Plan
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Places := List (Option (Address × Nat))

def places : Places := [some (⟨1,3⟩,0),some (⟨1,43⟩,0),some (⟨1,43⟩,7),some (⟨1,69⟩,0)]

def sightings (p : Plan) (cls : Class) : Places :=
  (initial approveEntry :: p.rows).dropLast.flatMap fun r =>
    (cls.sites.filter fun s => r.pc.segment == 0 && s.pc == r.pc.offset).map (Site.atStep r)

variable {p : Plan} {cls : Class} {m : Store} {x : Data}

theorem seen (s : World) (limit : Nat) (found : p.sightings cls = places) :
    visits cls.sites (p.witness cls s x limit).fixture = places := by
  change (initial approveEntry :: p.rows.toArray.toList).dropLast.flatMap _ = _
  rw [List.toList_toArray]
  exact found

private theorem atFailure {q : Context} {b : Nat} {ks data : List Nat}
    (bound : b < 2^64) (little : b < 1000)
    (code : scalar m ⟨3,19⟩ = some (ascii "EmitEvent"))
    (g : scalar m ⟨3,20⟩ = some b) (topics : span m 3 21 = some ks)
    (amount : span m 3 23 = some data)
    (panic : eventError m 25 b) : record m q 19 = some (.eventFailure b ks data) := by
  simp only [Nat.reducePow] at bound
  simp [record,code,g,ascii,bound,little,panic,topics,amount]

private theorem atSuccess {q : Context} {b : Nat} {ks data : List Nat}
    (bound : b < 2^64) (full : 1000 ≤ b)
    (code : scalar m ⟨3,19⟩ = some (ascii "EmitEvent"))
    (g : scalar m ⟨3,20⟩ = some b) (topics : span m 3 21 = some ks)
    (amount : span m 3 23 = some data) (left : scalar m ⟨3,25⟩ = some (b-1000))
    (tag : scalar m ⟨3,26⟩ = some 0) : record m q 19 = some (.emit b ks data) := by
  simp only [Nat.reducePow] at bound
  simp [record,code,g,ascii,bound,full,Nat.not_lt.mpr full,left,tag,topics,amount]

private theorem publish (ok : p.Funded x) (view : m.read = read (p.tape cls) x) :
    record m (p.ctx x) 19 = some (if p.late then
      .eventFailure (p.gas x 75440) p.keys [x.payer,x.recipient]
    else .emit (p.gas x 75440) p.keys [x.payer,x.recipient]) := by
  have cap : p.gas x 75440 < 2^64 := (Nat.sub_le ..).trans_lt ok.ready.budget
  have small : p.gas x 75440 < feltModulus := cap.trans (by decide)
  have code : scalar m ⟨3,19⟩ = some (ascii "EmitEvent") := numeric (by rw [view]; rfl) (by decide)
  have g : scalar m ⟨3,20⟩ = some (p.gas x 75440) := numeric (by rw [view]; rfl) small
  have ptrs : pointer m ⟨3,21⟩ = some ⟨33,0⟩ ∧ pointer m ⟨3,22⟩ = some ⟨33,3⟩ ∧
      pointer m ⟨3,23⟩ = some ⟨34,0⟩ ∧ pointer m ⟨3,24⟩ = some ⟨34,2⟩ := by
    unfold pointer
    rw [view]
    rcases p with ⟨u,_|_⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have topic : scalar m ⟨33,0⟩ = some approved := numeric (by rw [view]; rfl) (by decide)
  have from_ : scalar m ⟨33,1⟩ = some p.payer.val :=
    numeric (by rw [view]; rfl) (p.payer.isLt.trans (by decide))
  have to_ : scalar m ⟨33,2⟩ = some p.spender.val :=
    numeric (by rw [view]; rfl) (p.spender.isLt.trans (by decide))
  have lo : scalar m ⟨34,0⟩ = some x.payer :=
    numeric (by rw [view]; rfl) (ok.ready.payer.trans (by decide))
  have hi : scalar m ⟨34,1⟩ = some x.recipient :=
    numeric (by rw [view]; rfl) (ok.ready.recipient.trans (by decide))
  have topics : span m 3 21 = some p.keys := by simp [keys,span,ptrs.1,ptrs.2.1,words,topic,from_,to_]
  have data : span m 3 23 = some [x.payer,x.recipient] := by simp [span,ptrs.2.2,words,lo,hi]
  by_cases denied : p.late
  · have little : p.gas x 75440 < 1000 := by
      have := ok.low denied
      rw [gas,← Nat.sub_sub]
      omega
    have left : scalar m ⟨3,25⟩ = some (p.gas x 75440) :=
      numeric (by rw [view]; rcases p with ⟨u,_|_⟩ <;> first | (solve | cases denied) | rfl) small
    have tag : scalar m ⟨3,26⟩ = some 1 :=
      numeric (by rw [view]; rcases p with ⟨u,_|_⟩ <;> first | (solve | cases denied) | rfl) (by decide)
    have failure : span m 3 27 = some [ascii "Syscall out of gas"] := by
      have err : scalar m ⟨35,0⟩ = some (ascii "Syscall out of gas") :=
        numeric (by rw [view]; rcases p with ⟨u,_|_⟩ <;> first | (solve | cases denied) | rfl) (by decide)
      have ptr : pointer m ⟨3,27⟩ = some ⟨35,0⟩ ∧ pointer m ⟨3,28⟩ = some ⟨35,1⟩ := by
        unfold pointer; rw [view]
        rcases p with ⟨u,_|_⟩ <;> first | (solve | cases denied) | exact ⟨rfl,rfl⟩
      simp [span,ptr,words,err]
    rw [if_pos denied]
    exact atFailure cap little code g topics data (eventError_iff.mpr ⟨little,left,tag,failure⟩)
  · have full : 1000 ≤ p.gas x 75440 := by
      have paid := available ok
      rw [floor,if_neg denied] at paid
      rw [gas,← Nat.sub_sub]
      omega
    have left : scalar m ⟨3,25⟩ = some (p.gas x 75440-1000) :=
      numeric (by rw [view,gas,Nat.sub_sub,Nat.add_assoc]; rcases p with ⟨u,_|_⟩ <;>
        first | exact False.elim (denied rfl) | rfl) (by omega)
    have tag : scalar m ⟨3,26⟩ = some 0 :=
      numeric (by rw [view]; rcases p with ⟨u,_|_⟩ <;> first | exact False.elim (denied rfl) | rfl)
      (by decide)
    rw [if_neg denied]
    exact atSuccess cap full code g topics data left tag

theorem visits_ok (ok : p.Funded x) (view : m.read = read (p.tape cls) x) :
    issued m (p.ctx x) p.stop 0 places (p.ops x) := by
  have enough : 75440 ≤ x.budget - p.shift :=
    Nat.le_trans (show 75440 ≤ p.floor by unfold floor; split <;> decide) (available ok)
  have cap := ok.ready.budget
  have keyBound : p.key < 2^251-256 := by rw [key_eq]; exact grant_lt _ _
  have first : pointer m ⟨1,3⟩ = some ⟨3,0⟩ := by unfold pointer; rw [view]; rfl
  have second : pointer m ⟨1,43⟩ = some ⟨3,5⟩ := by unfold pointer; rw [view]; rfl
  have third : pointer m ⟨1,69⟩ = some ⟨3,19⟩ := by unfold pointer; rw [view]; rfl
  have a : record m (p.ctx x) 0 =
      some (.info (p.gas x 64440) p.payer.val x.address approveEntry.selector) := by
    apply info (ctx := p.ctx x) (gas := p.gas x 64440) ((Nat.sub_le ..).trans_lt cap)
      (by rw [gas,← Nat.sub_sub]; omega) (p.payer.isLt.trans (by decide))
      (ok.ready.owner.trans (by decide)) (by change approveEntry.selector < feltModulus; decide)
    unfold infoPacket
    rw [view,gas,Nat.sub_sub,Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have b : record m (p.ctx x) 5 = some (.write (p.gas x 65440) p.key x.payer) := by
    apply storage (i := 5) (write := true) (gas := p.gas x 65440) (key := p.key)
      (value := x.payer) ((Nat.sub_le ..).trans_lt cap) (by rw [gas,← Nat.sub_sub]; omega)
      (by omega) (ok.ready.payer.trans (by decide))
    unfold storagePacket; rw [view,gas,Nat.sub_sub,Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have c : record m (p.ctx x) 12 = some (.write (p.gas x 70440) (p.key+1) x.recipient) := by
    apply storage (i := 12) (write := true) (gas := p.gas x 70440) (key := p.key+1)
      (value := x.recipient) ((Nat.sub_le ..).trans_lt cap) (by rw [gas,← Nat.sub_sub]; omega)
      (by omega) (ok.ready.recipient.trans (by decide))
    unfold storagePacket; rw [view,gas,Nat.sub_sub,Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have d := publish ok view
  cases h : p.late <;> simp [h] at d <;>
    simp [places,ops,stop,h,issued,first,second,third,Op.size,a,b,c,d]

#print axioms seen
#print axioms visits_ok
end MeteredOZ.Approval.Plan
