import MeteredOZRotationReceipt

/-! The visited sites and gas responses are forced by the candidate store.
The last syscall can fail after the two storage writes. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress

namespace MeteredOZ.Rotation.Track
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def places (p : Track) : MeteredOZ.Places :=
  [some (⟨1,21⟩,0),some (⟨1,21⟩,7)] ++ if p.route = .denied then [] else
    [some (⟨1,44⟩,0),some (⟨1,44⟩,7),some (⟨1,44⟩,14),some (⟨1,70⟩,0)]

def sightings (p : Track) (cls : Class) : MeteredOZ.Places :=
  ((initial entry :: p.rows).dropLast.flatMap fun r =>
    ((cls.sites.filter fun s => r.pc.segment == 0 && s.pc == r.pc.offset).map (Site.atStep r)))

variable {p : Track} {cls : Class} {m : Store} {x : Data}

theorem seen (s : World) (limit : Nat) (found : p.sightings cls = p.places) :
    visits cls.sites (p.witness cls s x limit).fixture = p.places := by
  change (initial entry :: p.rows.toArray.toList).dropLast.flatMap _ = _
  rw [List.toList_toArray]
  exact found

theorem paid (ok : p.Funded x) : 145500 ≤ x.budget := by
  have h := ok.ready.paid
  rcases p with ⟨_|_|_,n⟩ <;> exact h

private theorem atInfo {q : Context} {b : Nat} (bound : b < 2^64) (full : 1000 ≤ b)
    (k : scalar m ⟨3,7⟩ = some (ascii "GetExecutionInfo"))
    (g : scalar m ⟨3,8⟩ = some b) (left : scalar m ⟨3,9⟩ = some (b-1000))
    (z : scalar m ⟨3,10⟩ = some 0) (ptr : pointer m ⟨3,11⟩ = some ⟨32,0⟩)
    (u : m.read ⟨32,0⟩ = none) (v : m.read ⟨32,1⟩ = none)
    (who : scalar m ⟨32,2⟩ = some q.caller) (address : scalar m ⟨32,3⟩ = some q.address)
    (sel : scalar m ⟨32,4⟩ = some q.selector) :
    record m q 7 = some (.info b q.caller q.address q.selector) := by
  simp only [Nat.reducePow] at bound
  simp [record,k,g,left,z,ptr,u,v,who,address,sel,ascii,full,bound]

private theorem atFailure {q : Context} {b : Nat} {ks : List Nat}
    (bound : b < 2^64) (little : b < 1000)
    (code : scalar m ⟨3,33⟩ = some (ascii "EmitEvent"))
    (g : scalar m ⟨3,34⟩ = some b) (keys : span m 3 35 = some ks)
    (data : span m 3 37 = some [])
    (panic : eventError m 39 b) : record m q 33 = some (.eventFailure b ks []) := by
  simp only [Nat.reducePow] at bound
  simp [record,code,g,ascii,bound,little,panic,keys,data]

private theorem atSuccess {q : Context} {b : Nat} {ks : List Nat}
    (bound : b < 2^64) (full : 1000 ≤ b)
    (code : scalar m ⟨3,33⟩ = some (ascii "EmitEvent"))
    (g : scalar m ⟨3,34⟩ = some b) (keys : span m 3 35 = some ks)
    (data : span m 3 37 = some []) (left : scalar m ⟨3,39⟩ = some (b-1000))
    (tag : scalar m ⟨3,40⟩ = some 0) : record m q 33 = some (.emit b ks []) := by
  simp only [Nat.reducePow] at bound
  simp [record,code,g,ascii,bound,full,Nat.not_lt.mpr full,left,tag,keys,data]

theorem coordinate (p : Track) :
    p.shift = match p.route with | .success => 47280 | .late => 47990 | .denied => 62990 := by
  unfold shift minimum
  cases p.route <;> decide

theorem coordinateBound (p : Track) : p.shift ≤ 62990 := by
  rw [coordinate]
  split <;> decide

private theorem executionInfo (ok : p.Funded x)
    (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    record m (ctx x) 7 = some (.info (p.gas x 81510) x.caller x.address entry.selector) := by
  have enough := paid ok
  have cap := ok.ready.budget
  have shift : p.shift ≤ 62990 := coordinateBound p
  have bound : p.gas x 81510 < 2^64 := (Nat.sub_le ..).trans_lt cap
  have small : p.gas x 81510 < feltModulus := bound.trans (by decide)
  have full : 1000 ≤ p.gas x 81510 := by unfold gas; omega
  have k : scalar m ⟨3,7⟩ = some (ascii "GetExecutionInfo") :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> rfl) (by decide)
  have g : scalar m ⟨3,8⟩ = some (p.gas x 81510) :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> rfl) small
  have left : scalar m ⟨3,9⟩ = some (p.gas x 81510 - 1000) :=
    numeric (by rw [view,gas,Nat.sub_sub,Nat.add_assoc]; rcases p with ⟨_|_|_,n⟩ <;> rfl) (by omega)
  have z : scalar m ⟨3,10⟩ = some 0 :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> rfl) (by decide)
  have ptr : pointer m ⟨3,11⟩ = some ⟨32,0⟩ := by
    unfold pointer; rw [view]; rcases p with ⟨_|_|_,n⟩ <;> rfl
  have u : m.read ⟨32,0⟩ = none := by rw [view]; rfl
  have v : m.read ⟨32,1⟩ = none := by rw [view]; rfl
  have who : scalar m ⟨32,2⟩ = some x.caller :=
    numeric (by rw [view]; rfl) (ok.ready.caller.trans (by decide))
  have address : scalar m ⟨32,3⟩ = some x.address :=
    numeric (by rw [view]; rfl) (ok.ready.owner.trans (by decide))
  have sel : scalar m ⟨32,4⟩ = some entry.selector :=
    numeric (by rw [view]; rfl) (by decide)
  exact atInfo (q := ctx x) bound full k g left z ptr u v who address sel

private theorem publish (ok : p.Funded x) (entered : p.route ≠ .denied)
    (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    let keys := [topic,x.spender,p.replacement]
    record m (ctx x) 33 = some (if p.route = .late then
      .eventFailure (p.gas x 97220) keys [] else .emit (p.gas x 97220) keys []) := by
  have bound : p.gas x 97220 < 2^64 := (Nat.sub_le ..).trans_lt ok.ready.budget
  have small : p.gas x 97220 < feltModulus := bound.trans (by decide)
  have code : scalar m ⟨3,33⟩ = some (ascii "EmitEvent") :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (entered rfl) | rfl) (by decide)
  have g : scalar m ⟨3,34⟩ = some (p.gas x 97220) :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (entered rfl) | rfl) small
  have ptrs : pointer m ⟨3,35⟩ = some ⟨33,0⟩ ∧ pointer m ⟨3,36⟩ = some ⟨33,3⟩ ∧
      pointer m ⟨3,37⟩ = some ⟨34,0⟩ ∧ pointer m ⟨3,38⟩ = some ⟨34,0⟩ := by
    unfold pointer
    rw [view]
    rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (entered rfl) | exact ⟨rfl,rfl,rfl,rfl⟩
  have t : scalar m ⟨33,0⟩ = some topic :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (entered rfl) | rfl) (by decide)
  have old : scalar m ⟨33,1⟩ = some x.spender :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (entered rfl) | rfl)
      (ok.ready.spender.trans (by decide))
  have new : scalar m ⟨33,2⟩ = some p.replacement :=
    numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (entered rfl) | rfl)
      (ok.typed.trans (by decide))
  have keys : span m 3 35 = some [topic,x.spender,p.replacement] := by
    simp [span,ptrs.1,ptrs.2.1,words,t,old,new]
  have data : span m 3 37 = some [] := by simp [span,ptrs.2.2,words]
  by_cases late : p.route = .late
  · have little : p.gas x 97220 < 1000 := by
      have := ok.low late
      rw [gas,← Nat.sub_sub]
      omega
    have left : scalar m ⟨3,39⟩ = some (p.gas x 97220) :=
      numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | (solve | cases late) | rfl) small
    have tag : scalar m ⟨3,40⟩ = some 1 :=
      numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | (solve | cases late) | rfl) (by decide)
    have failure : span m 3 41 = some [ascii "Syscall out of gas"] := by
      have error : scalar m ⟨35,0⟩ = some (ascii "Syscall out of gas") :=
        numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | (solve | cases late) | rfl) (by decide)
      have addresses : pointer m ⟨3,41⟩ = some ⟨35,0⟩ ∧ pointer m ⟨3,42⟩ = some ⟨35,1⟩ := by
        unfold pointer; rw [view]
        rcases p with ⟨_|_|_,n⟩ <;> first | (solve | cases late) | exact ⟨rfl,rfl⟩
      simp [span,addresses,words,error]
    dsimp only
    rw [if_pos late]
    exact atFailure bound little code g keys data (eventError_iff.mpr ⟨little,left,tag,failure⟩)
  · have full : 1000 ≤ p.gas x 97220 := by
      have enough := paid ok
      have h : p.route = .success := by
        cases e : p.route with
        | success => rfl
        | late => exact False.elim (late e)
        | denied => exact False.elim (entered e)
      have shift : p.shift = 47280 := by rw [coordinate,h]
      rw [gas,shift]
      omega
    have left : scalar m ⟨3,39⟩ = some (p.gas x 97220-1000) :=
      numeric (by rw [view,gas,Nat.sub_sub,Nat.add_assoc]; rcases p with ⟨_|_|_,n⟩ <;>
        first | exact False.elim (entered rfl) | exact False.elim (late rfl) | rfl) (by omega)
    have tag : scalar m ⟨3,40⟩ = some 0 :=
      numeric (by rw [view]; rcases p with ⟨_|_|_,n⟩ <;> first | exact False.elim (entered rfl) | exact False.elim (late rfl) | rfl) (by decide)
    dsimp only
    rw [if_neg late]
    exact atSuccess bound full code g keys data left tag

#print axioms seen
#print axioms paid
end MeteredOZ.Rotation.Track
