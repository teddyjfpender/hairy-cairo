import MeteredOZPayPackets

/-! Each proposed operation needs the complete request and response in
the immutable System segment. Event topics and data have their own
bounded spans. The symbolic amount and balances may vary after checking. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress

namespace MeteredOZ.Pay
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m : Store} {t : Tape} {x : Data} {b : Branch} {ctx : Context}

def Packet.checked (t : Tape) (ctx : Context) (i : Nat) : Packet → Bool
  | .info gas => decide (i = 0 ∧ 1000 ≤ gas ∧ gas < 2^64 ∧
      ctx.caller < feltModulus ∧ ctx.address < feltModulus ∧ ctx.selector < feltModulus ∧
      t ⟨3,0⟩ = some (k (ascii "GetExecutionInfo")) ∧ t ⟨3,1⟩ = some (k gas) ∧
      t ⟨3,2⟩ = some (k (gas-1000)) ∧ t ⟨3,3⟩ = some (k 0) ∧ t ⟨3,4⟩ = some (addr 32 0) ∧
      t ⟨32,0⟩ = none ∧ t ⟨32,1⟩ = none ∧
      t ⟨32,2⟩ = some (k ctx.caller) ∧ t ⟨32,3⟩ = some (k ctx.address) ∧
      t ⟨32,4⟩ = some (k ctx.selector))
  | .access w gas key v => decide (5000 ≤ gas ∧ gas < 2^64 ∧ key < 2^251 ∧
      t ⟨3,i⟩ = some (k (ascii (if w then "StorageWrite" else "StorageRead"))) ∧
      t ⟨3,i+1⟩ = some (k gas) ∧ t ⟨3,i+2⟩ = some (k 0) ∧ t ⟨3,i+3⟩ = some (k key) ∧
      t ⟨3,i+(if w then 5 else 4)⟩ = some (k (gas-5000)) ∧
      t ⟨3,i+(if w then 6 else 5)⟩ = some (k 0) ∧
      t ⟨3,i+(if w then 4 else 6)⟩ = some v.cell)
  | .log seg gas topic a d lo hi => decide (1000 ≤ gas ∧ gas < 2^64 ∧
      topic < feltModulus ∧ a < feltModulus ∧ d < feltModulus ∧
      t ⟨3,i⟩ = some (k (ascii "EmitEvent")) ∧ t ⟨3,i+1⟩ = some (k gas) ∧
      t ⟨3,i+2⟩ = some (addr seg 0) ∧ t ⟨3,i+3⟩ = some (addr seg 3) ∧
      t ⟨3,i+4⟩ = some (addr (seg+1) 0) ∧ t ⟨3,i+5⟩ = some (addr (seg+1) 2) ∧
      t ⟨3,i+6⟩ = some (k (gas-1000)) ∧ t ⟨3,i+7⟩ = some (k 0) ∧
      t ⟨seg,0⟩ = some (k topic) ∧ t ⟨seg,1⟩ = some (k a) ∧ t ⟨seg,2⟩ = some (k d) ∧
      t ⟨seg+1,0⟩ = some lo.cell ∧ t ⟨seg+1,1⟩ = some hi.cell)

private theorem cell {a : Address} {d : Cell}
    (view : m.read = MeteredPayment.Progress.read t x) (h : t a = some d) :
    m.read a = some (d.eval x) := by simp [view,MeteredPayment.Progress.read,h]

private theorem pointer_read {a : Address} {s : Int} {n : Nat}
    (view : m.read = MeteredPayment.Progress.read t x) (h : t a = some (addr s n)) :
    pointer m a = some ⟨s,n⟩ := by unfold pointer; rw [cell view h]; rfl

private theorem part_read {a : Address} {v : Part}
    (view : m.read = MeteredPayment.Progress.read t x) (h : t a = some v.cell) :
    m.read a = some (word (v.value x)) := by rw [cell view h,Part.word_eq]

private theorem number_read {a : Address} {v : Nat}
    (view : m.read = MeteredPayment.Progress.read t x) (h : t a = some (k v))
    (bound : v < feltModulus) : scalar m a = some v := numeric (cell view h) bound

private theorem publication {i gas topic src dst : Nat} {seg : Int} {lo hi : Part}
    (fit : Fits b x) (view : m.read = MeteredPayment.Progress.read t x)
    (ok : Packet.checked t ctx i (.log seg gas topic src dst lo hi)) :
    record m ctx i = some (.emit gas [topic,src,dst] [lo.value x,hi.value x]) := by
  obtain ⟨paid,cap,tc,sc,dc,tag,g,k1,k2,d1,d2,rem,z,t0,t1,t2,l,h⟩ := of_decide_eq_true ok
  have small : gas < feltModulus := cap.trans (by decide)
  have keys : span m 3 (i+2) = some [topic,src,dst] := by
    simp [span,pointer_read view k1,pointer_read view k2,words,
      number_read view t0 tc,number_read view t1 sc,number_read view t2 dc]
  have values : span m 3 (i+4) = some [lo.value x,hi.value x] := by
    simp [span,pointer_read view d1,pointer_read view d2,words,
      numeric (part_read view l) (lo.small fit),numeric (part_read view h) (hi.small fit)]
  have left := number_read view rem (by omega)
  simp only [Nat.reducePow] at cap
  simp [record,number_read view tag (by decide),number_read view g small,ascii,
    cap,paid,Nat.not_lt.mpr paid,left,number_read view z (by decide),keys,values]

theorem Packet.checked_ok {i : Nat} {w : Packet} (fit : Fits b x)
    (view : m.read = MeteredPayment.Progress.read t x) (ok : w.checked t ctx i) :
    record m ctx i = some (w.eval ctx x) := by
  cases w with
  | info gas =>
    obtain ⟨rfl,paid,cap,c,a,s,d,g,l,z,u,h0,h1,h2,h3,h4⟩ := of_decide_eq_true ok
    have empty {loc} (e : t loc = none) : m.read loc = none :=
      by simp [view,MeteredPayment.Progress.read,e]
    exact MeteredPayment.Progress.info cap paid c a s ⟨cell view d,cell view g,cell view l,
      cell view z,cell view u,empty h0,empty h1,cell view h2,cell view h3,cell view h4⟩
  | access write gas key v =>
    obtain ⟨paid,cap,small,d,g,z,k,l,f,a⟩ := of_decide_eq_true ok
    exact storage (write := write) cap paid small (v.small fit)
      ⟨cell view d,cell view g,cell view z,cell view k,cell view l,cell view f,part_read view a⟩
  | log => exact publication fit view ok

abbrev Places := List (Option (Address × Nat))

def issuedCheck (t : Tape) (ctx : Context) (stop : Nat) :
    Nat → Places → List Packet → Bool
  | i,[],[] => i == stop
  | i,some (loc,d) :: sites,w :: ws =>
    d ≤ i && decide (t loc = some (addr 3 (i-d))) && w.checked t ctx i &&
      issuedCheck t ctx stop (i+w.size) sites ws
  | _,_,_ => false

theorem issued_ok {stop i : Nat} {sites : Places} {ws : List Packet}
    (fit : Fits b x) (view : m.read = MeteredPayment.Progress.read t x)
    (ok : issuedCheck t ctx stop i sites ws) :
    issued m ctx stop i sites (ws.map (Packet.eval ctx x)) := by
  induction ws generalizing i sites with
  | nil =>
    cases sites with
    | nil => exact ok
    | cons hd _ => cases hd <;> contradiction
  | cons w ws ih =>
    rcases sites with _ | ⟨_|⟨loc,d⟩,rest⟩
    · contradiction
    · contradiction
    simp only [issuedCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨offset,ptr⟩,head⟩,tail⟩ := ok
    simp only [List.map_cons,issued,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Packet.size_eq]
    exact ⟨⟨⟨offset,pointer_read view ptr⟩,Packet.checked_ok fit view head⟩,ih tail⟩

#print axioms Packet.checked_ok
#print axioms issued_ok
end MeteredOZ.Pay
