import HairyCairoChecker.SierraCasm.MeteredStorage

/-! # Funded getter up to its single allocation

An existing, coherent System record selects success. The actual storage
word selects the narrow arm of u128s_from_felt252. This derives the gas
refund, exactly two range cells and a seven-cell System advance. -/

namespace HairyCairoChecker.V1.MeteredRead

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {P : Nat → Option PStmt} {H : RunContext} {sys owner : Felt} {b : Nat} {s : Storage}

/-- The request in Sierra value order, before the ABI writes its selector. -/
def operands (sys : Felt) (b : Nat) : List Sierra.Value := [[incoming b],[sys],[0],[slot]]

/-- The exact System selection. The reverse direction uses positive placement.
The forward direction uses coherence across every lift of the System pointer. -/
theorem Paid.syscall {heap : Heap} (paid : Paid heap sys b s owner)
    (branch : Nat) (out : List Sierra.Value) :
    (syscallFrame op heap).rel branch (operands sys b) out ↔
      branch = 0 ∧ out = [[Felt.ofNat' (b-19480)],[sys+7],[s owner slot]] := by
  constructor
  · rintro ⟨gas,ptr,xs,a,r,h,addr,req,resp,rfl,rfl⟩
    simp only [operands,List.cons.injEq,and_true] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    have eq := resp.unique (paid.reply _ addr req)
    subst r
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨a,addr,input⟩ := paid.present
    exact ⟨_,_,_,a,_,rfl,addr,input,paid.reply _ addr input,rfl,rfl⟩

private def afterRead (rc sys g v : Felt) : Refine.Env Sierra.Value :=
  [(24,[v]),(23,[sys+7]),(22,[g]),(4,[rc+1])]

private theorem read (m : Success P) (paid : Paid H.heap sys b s owner) (rc : Felt) :
    Forced P H 27 (request rc (incoming b) sys) 28
      (afterRead rc sys (Felt.ofNat' (b-19480)) (s owner slot)) := by
  have site : P 27 = some (.invoke (syscallFrame op).atRun [5,2,21,20] routes) :=
    m.start 27 (by decide)
  exact .one (b := 0) (xs := [22,23,24]) (ins := operands sys b)
    (ys := [[Felt.ofNat' (b-19480)],[sys+7],[s owner slot]]) site rfl ⟨_,_,_,rfl,rfl⟩
    ((paid.syscall _ _).mpr ⟨rfl,rfl⟩) (fun _ _ => (paid.syscall _ _).mp) rfl rfl

/-- Live bindings at statement 35, just before allocation. -/
def ready (rc g sys v : Felt) : Refine.Env Sierra.Value :=
  [(34,[v]),(33,[g]),(28,[rc]),(23,[sys])]

private theorem narrow (m : Success P) (rc g sys v : Felt) (fits : v.val < 2^128) :
    Forced P H 28 (afterRead rc sys g v) 35 (ready (rc+1+1) (g+1640) (sys+7) v) := by
  refine (next (s := nothing) (args := []) (xs := []) (ins := []) (ys := [])
    (m.resume 28 (by decide)) rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl).trans ?_
  refine (keep (x := 24) (y := 24) [v] (m.resume 29 (by decide)) rfl).trans ?_
  have cast : P 30 = some (.invoke (fun _ => uint128sFromFelt) [4,24]
    [(31,[28,29]),(47,[30,31,32])]) := m.resume 30 (by decide)
  refine (advance (ins := [[rc+1],[v]]) (ys := [[rc+1+1],[v]]) (b := 0) (t := 31) (xs := [28,29])
    cast rfl ⟨_,_,rfl⟩ uint128sFromFelt_det ⟨_,_,rfl,.inl ⟨rfl,rfl,fits⟩⟩ rfl rfl).trans ?_
  refine (next (s := nothing) (args := []) (xs := []) (ins := []) (ys := [])
    (m.resume 31 (by decide)) rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl).trans ?_
  refine (keep (x := 22) (y := 22) [g] (m.resume 32 (by decide)) rfl).trans ?_
  refine (next (s := redepositGas 1640) (args := [22]) (xs := [33]) (ins := [[g]]) (ys := [[g+1640]])
    (m.resume 33 (by decide)) rfl ⟨_,rfl⟩ (redepositGas_det _) ⟨rfl,g,rfl,rfl⟩ rfl).trans ?_
  exact next (s := passthrough) (args := [29]) (xs := [34]) (ins := [[v]]) (ys := [[v]])
    (m.resume 34 (by decide)) rfl trivial passthrough_det ⟨rfl,rfl⟩ rfl

/-- Budget after admission, withdrawal, StorageRead and the refund. -/
def left (b : Nat) := Felt.ofNat' (b-17840)

/-- The natural balance is exact, including the smallest admitted budget. -/
theorem Paid.balance {heap : Heap} (paid : Paid heap sys b s owner) :
    (initial b).val = b-10000 ∧ (incoming b).val = b-14480 ∧
    (response b (s owner slot)).gas.val = b-19480 ∧ (left b).val = b-17840 ∧
    (response b (s owner slot)).gas + 1640 = left b := by
  have lo := paid.funded
  have hi := paid.limit
  have prime := PRIME_eq
  have small (k : Nat) : (Felt.ofNat' (b-k)).val = b-k := by
    rw [Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
  refine ⟨small _,small _,small _,small _,?_⟩
  apply Fin.ext
  change (Felt.ofNat' (b-19480)+1640).val = (Felt.ofNat' (b-17840)).val
  rw [Felt.val_add,small,small,show (1640 : Felt).val = 1640 by decide,
      Nat.mod_eq_of_lt (show b-19480+1640 < PRIME by omega)]
  omega

/-- The complete prefix, for any initial range-check pointer and any
empty calldata span. Neither a return nor a selected address is assumed. -/
theorem toAllocation (m : Success P) (paid : Paid H.heap sys b s owner) (rc a : Felt) :
    Forced P H 0 (args rc (initial b) sys a) 35
      (ready (rc+2) (left b) (sys+7) (s owner slot)) := by
  obtain ⟨gas,charged,_,_,refund⟩ := paid.balance
  have lo := paid.funded
  have hi := paid.limit
  refine (funded m.start rc (initial b) sys a (incoming b) (by omega) (by omega) (by rw [charged,gas,Nat.sub_sub])).trans ?_
  refine (read m paid rc).trans ?_
  change Felt.ofNat' (b-19480) + 1640 = left b at refund
  rw [← refund,show rc+2 = rc+1+1 by rw [Felt.add_assoc']; rfl]
  exact narrow m _ _ _ _ paid.fits

end HairyCairoChecker.V1.MeteredRead
