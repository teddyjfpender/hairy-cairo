import MeteredPaymentReceipt

/-! Host readbacks from the exact assigned words, including each gas guard
and reply counter, the sparse execution-info packet and both event spans. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


variable {m : Store} {ctx : Context} {n : Nat}

theorem numeric {addr : Address} (h : m.read addr = some (word n))
    (small : n < feltModulus) : scalar m addr = some n := by
  simp [scalar,h,word,Felt.ofNat,Nat.mod_eq_of_lt small]

def storagePacket (m : Store) (i gas key value : Nat) (write : Bool) :=
  m.read ⟨3,i⟩ = some (word (ascii (if write then "StorageWrite" else "StorageRead"))) ∧
  m.read ⟨3,i+1⟩ = some (word gas) ∧ m.read ⟨3,i+2⟩ = some (word 0) ∧
  m.read ⟨3,i+3⟩ = some (word key) ∧
  m.read ⟨3,i+(if write then 5 else 4)⟩ = some (word (gas-5000)) ∧
  m.read ⟨3,i+(if write then 6 else 5)⟩ = some (word 0) ∧
  m.read ⟨3,i+(if write then 4 else 6)⟩ = some (word value)

theorem storage {i gas key value : Nat} {write : Bool} (hg : gas < 2^64) (paid : 5000 ≤ gas)
    (k : key < 2^251) (small : value < feltModulus)
    (h : storagePacket m i gas key value write) :
    record m ctx i = some (if write then .write gas key value else .read gas key value) := by
  obtain ⟨d,g,z,b,l,t,v⟩ := h
  have hd := numeric d (by cases write <;> decide)
  have hp : gas < feltModulus := hg.trans (by decide)
  have hgas := numeric g hp
  have hz := numeric z (by decide)
  have hb := numeric b (k.trans (by decide))
  have hl := numeric l (by omega)
  have ht := numeric t (by decide)
  have hv := numeric v small
  simp only [Nat.reducePow] at hg k
  cases write <;> simp only [Bool.false_eq_true,↓reduceIte] at hd hl ht hv <;>
    simp [record,hd,hgas,hg,hz,hb,k,Nat.not_lt.mpr paid,ascii] <;>
    simp [hl,ht,hv]

def infoPacket (m : Store) (ctx : Context) (gas : Nat) :=
  m.read ⟨3,0⟩ = some (word (ascii "GetExecutionInfo")) ∧
  m.read ⟨3,1⟩ = some (word gas) ∧ m.read ⟨3,2⟩ = some (word (gas-1000)) ∧
  m.read ⟨3,3⟩ = some (word 0) ∧ m.read ⟨3,4⟩ = some (ptr 32 0) ∧
  m.read ⟨32,0⟩ = none ∧ m.read ⟨32,1⟩ = none ∧
  m.read ⟨32,2⟩ = some (word ctx.caller) ∧ m.read ⟨32,3⟩ = some (word ctx.address) ∧
  m.read ⟨32,4⟩ = some (word ctx.selector)

theorem info {gas : Nat} (hg : gas < 2^64) (paid : 1000 ≤ gas)
    (c : ctx.caller < feltModulus) (a : ctx.address < feltModulus)
    (s : ctx.selector < feltModulus) (h : infoPacket m ctx gas) :
    record m ctx 0 = some (.info gas ctx.caller ctx.address ctx.selector) := by
  obtain ⟨d,g,l,z,p,u,v,w,i,j⟩ := h
  have hd := numeric d (by decide)
  have hp : gas < feltModulus := hg.trans (by decide)
  have hgas := numeric g hp
  have hz := numeric z (by decide)
  have hl := numeric l (by omega)
  have ptr : pointer m ⟨3,4⟩ = some ⟨32,0⟩ := by unfold pointer; rw [p]; rfl
  simp only [Nat.reducePow] at hg
  simp [record,hd,hgas,hg,hl,hz,ptr,u,v,numeric w c,numeric i a,numeric j s,ascii,paid]

def eventPacket (m : Store) (gas amount : Nat) :=
  m.read ⟨3,47⟩ = some (word (ascii "EmitEvent")) ∧
  m.read ⟨3,48⟩ = some (word gas) ∧ m.read ⟨3,53⟩ = some (word (gas-1000)) ∧
  m.read ⟨3,54⟩ = some (word 0) ∧
  m.read ⟨3,49⟩ = some (ptr 33 0) ∧ m.read ⟨3,50⟩ = some (ptr 33 1) ∧
  m.read ⟨3,51⟩ = some (ptr 34 0) ∧ m.read ⟨3,52⟩ = some (ptr 34 1) ∧
  m.read ⟨33,0⟩ = some (word layout.topic) ∧ m.read ⟨34,0⟩ = some (word amount)

theorem event {gas amount : Nat} (hg : gas < 2^64) (paid : 1000 ≤ gas)
    (a : amount < feltModulus) (h : eventPacket m gas amount) :
    record m ctx 47 = some (.emit gas [layout.topic] [amount]) := by
  obtain ⟨d,g,l,z,ks,kt,ds,dt,k,v⟩ := h
  have hd := numeric d (by decide)
  have hp : gas < feltModulus := hg.trans (by decide)
  have hgas := numeric g hp
  have hz := numeric z (by decide)
  have hl := numeric l (by omega)
  have keys : span m 3 49 = some [layout.topic] := by
    simp [span,pointer,ks,kt,ptr,words,numeric k (by decide)]
  have data : span m 3 51 = some [amount] := by
    simp [span,pointer,ds,dt,ptr,words,numeric v a]
  simp only [Nat.reducePow] at hg
  simp [record,hd,hgas,hg,hl,hz,keys,data,ascii,paid,Nat.not_lt_of_ge paid]

#print axioms numeric
#print axioms storage
#print axioms info
#print axioms event
end MeteredPayment.Progress
