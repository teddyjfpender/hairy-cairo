import MeteredOZGoals
import MeteredPaymentTranscript

/-! The original external ERC20Upgradeable transfer_ownership entry. Its
event builder handles several event types. Rule out the other routes by
the actual discriminant and the JNZ operand, including arbitrary hints. -/
open CairoVM CairoVM.Contracts
open CairoVM.Contracts.Metered (word)
open CairoVM.Execution.Base
open MeteredTrace MeteredPrice MeteredExit MeteredPayment MeteredPayment.Flow

namespace MeteredOZ.Rotation
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open private inspect from MeteredPaymentFlow

variable {cls : Metered.Class} {t : Goal}

private def conflict (fs : List Fact) (d lo hi : Nat) : Test (∀ m, All m fs → False) := do
  let ⟨first⟩ ← ensure (Fact.lit d lo ∈ fs)
  let ⟨second⟩ ← ensure (Fact.lit d hi ∈ fs)
  let ⟨ne⟩ ← ensure (word lo ≠ word hi)
  return ⟨fun _ facts => ne (Eq.trans (Eq.symm (facts _ first)) (facts _ second))⟩

/-- A literal zero written before the conditional rules out the taken arm.
The same decoder and one-step theorem used by the general flow checker
verify the destination address, target and register updates. -/
private def zeroBranch (next : Reader cls t) : Reader cls t := fun pc ap f ks fs => do
  let i := opcode (code cls) pc
  let inc := i.apUpdate == .add1
  let regs := reg pc ap f
  let d := ((registerAddress regs i.dstRegister).offset + i.off0).toNat
  let x := ((registerAddress regs i.op0Register).offset + i.off1).toNat
  let ⟨known⟩ ← ensure (Fact.lit d 0 ∈ fs)
  let ⟨win⟩ ← window (code cls) pc ap f d x
  let ⟨src⟩ ← ensure (source regs i = some (.cell ⟨0,pc+1⟩))
  let v := nextWord cls pc
  let ⟨value⟩ ← imm cls (pc+1) v
  let ⟨how⟩ ← ensure (Uses i .unconstrained .nop .regular
    (if inc then .add1 else .regular) .jnz)
  let ⟨size⟩ ← ensure (i.size = 2)
  let ⟨delta⟩ ← ensure ((Fin.ofNat feltModulus pc + Felt.ofNat v).val = pc + v)
  let ⟨fall⟩ ← next (pc+2) (ap+inc.toNat) f ks fs
  return ⟨by
    rintro m last prog tag saved seen ⟨_,walk⟩
    obtain ⟨dst,k,rd,tail,_⟩ := jumpIf prog walk d x v inc win src (value prog) how size delta
    have zero : dst = word 0 := (slot_eq rd).symm.trans (seen _ known)
    rw [if_pos zero] at tail
    exact fall prog tag saved seen ⟨k,tail⟩⟩

/-- The positions here are search hints, not trusted cut points.
A mismatch against the image, equations or return stack fails closed. -/
private def prove (cls : Metered.Class) (t : Goal) : Nat → Reader cls t
  | 0 => fun _ _ _ _ _ => none
  | n+1 => fun pc ap f ks fs => do
    if pc = 6539 then return ← zeroBranch (prove cls t n) pc ap f ks fs
    if pc = 6529 || pc = 6533 then
      let ⟨bad⟩ ← conflict fs 71 (if pc = 6529 then 1 else 3) 5
      return ⟨fun _ _ _ seen _ => False.elim (bad _ seen)⟩
    inspect (prove cls t n) pc ap f ks fs

open Metered

def entry : Entry :=
  ⟨.external,1193913221996100586630682738210637098446332112132923139134524553775904843594,
    226,[.rc]⟩

def pendingKey := 1014900818724271728842439076957192829503821588950108430443072887165436450886
def topic := 553132481214675521502977957974509639062080100631756862105218886163371506175

def interfaceFacts : List Fact :=
  [.load 10 3 0,.copy 22 10,.copy 45 22,.copy 21 2,.plus 44 21 12,.plus 70 44 21,
   .plus 93 70 8,.copy 99 93,.copy 106 99,.copy 108 103,.copy 109 103,.lit 50 0]

def permissionFacts : List Fact :=
  [.lit 36 (ascii "GetExecutionInfo"),.load 36 21 7,.load 38 21 11,.load 39 38 2,
   .sum 39 40 29,.lit 40 0]

def publishedFacts : List Fact :=
  [.copy 75 58,.copy 76 45,.lit 83 topic,.load 83 79 0,.load 75 79 1,.load 76 79 2,
   .copy 85 79,.plus 86 79 3,.copy 87 80,.copy 88 80,
   .lit 89 (ascii "EmitEvent"),.load 89 70 0,.load 85 70 2,.load 86 70 3,
   .load 87 70 4,.load 88 70 5,.lit 90 0,.load 90 70 7]

def successGoal : Goal :=
  ⟨110,interfaceFacts ++ (permissionFacts ++ (publishedFacts ++
    (storageAt 21 false 0 27 26 28 29 ownerKey ++
    (storageAt 44 true 0 51 49 52 50 pendingKey ++
    (storageAt 44 false 7 56 55 57 58 ownerKey ++
     storageAt 44 true 14 67 66 68 45 ownerKey))))),[],[]⟩

def recognizes (cls : Class) :=
  decide (entry ∈ cls.entries) && (prove cls successGoal 256 entry.offset 7 7 [] []).isSome

theorem enforced {q : Request} {r : Receipt} {w : Witness} {m : Store}
    (ok : recognizes q.cls) (c : Certified q entry r w m) (success : r.outcome.panic = false) :
    successGoal.Valid m w.fixture.final.ap := by
  have tag := c.tag
  rw [success] at tag
  have walk : At m w.fixture.final.ap entry.offset 7 7 := ⟨_,_,_,rfl,rfl,c.execution.steps,rfl⟩
  have proof : Bound q.cls successGoal entry.offset 7 7 [] [] :=
    ((prove q.cls successGoal 256 entry.offset 7 7 [] []).get (Bool.and_eq_true_iff.mp ok).2).down
  exact proof (program ⟨q,rfl,c⟩) (slot_eq tag)
    ⟨inputFor c rfl 5 _ rfl,inputFor c rfl 6 _ rfl⟩ (by simp [All]) walk

#print axioms enforced
end MeteredOZ.Rotation
