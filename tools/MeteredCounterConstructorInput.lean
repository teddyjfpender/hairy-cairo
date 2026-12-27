import MeteredCounterArg
import MeteredCounterAddressPath
import MeteredCounterWrite

/-! Execute the constructor's two deserializations on arbitrary valid
typed calldata, then follow the system stream up to each write site. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Constructor
set_option maxRecDepth 8192

def calldata (counter account : Nat) : Array Felt := #[Felt.ofNat counter,Felt.ofNat account]

variable {m : Store} {last n g counter account : Nat}
local notation "ctxType" => Entered m (calldata counter account) (g+15750)
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

/-- The u128 and ContractAddress selectors can be supplied by unrelated
private witnesses. The original arguments must occupy both stack slots. -/
private theorem decode (ctx : ctxType) (run : Walk m last n (reg 344 7 7))
    (amount : counter < 2^128) (valid : account < 2^251) :
    Read m 8 (word g) ∧ Read m 10 (word counter) ∧ Read m 15 (word account) ∧
      ∃ k, Walk m last k (reg 433 24 7) ∧ n = k+25 := by
  have p := ctx.program
  obtain ⟨args,_,r387,t0⟩ := Method.argument (meth := .initialize) (g := g)
    ctx run (.inr rfl) rfl amount
  obtain ⟨_,_,test,tail,t387⟩ := jumpIf p r387 14 6 4 false win rfl
    (immediate p 388 4 (by decide) rfl) rfl rfl rfl
  have one : Read m 14 (word 1) := args.remaining
  rw [stack test one,if_neg (by decide)] at tail
  obtain ⟨_,_,owner,cell,r392,t391⟩ := relative p tail 15 12 4 1 0 true args.next win rfl rfl rfl rfl
  have second : m.read ⟨4,1⟩ = some (word account) := ctx.data ⟨1,by simp [calldata]⟩
  rw [fixed cell second] at owner
  have env : AddressTest.Site.argument.Env m := ⟨p,ctx.rc,ctx.checked⟩
  obtain ⟨_,r414,t392⟩ := AddressTest.proceed env r392 valid owner
  obtain ⟨_,_,_,next,b,inc,r416,t414⟩ := addCell p r414 21 12 ⟨0,415⟩ win rfl
    (immediate p 415 1 (by decide) rfl) rfl 416 rfl
  rw [stack b args.next] at inc
  rw [plusOne inc] at next
  obtain ⟨_,hi,r417,t416⟩ := copyCell p r416 22 6 ⟨1,13⟩ win rfl args.endPtr rfl 417 rfl
  obtain ⟨_,_,_,h,d,dist,r418,t417⟩ := addCell p r417 22 23 ⟨1,21⟩ win rfl next rfl 418 rfl
  rw [stack h hi] at dist
  have zero := distance (a := 2) (b := 0) (by decide) dist
  rw [zero] at d
  obtain ⟨_,_,remaining,r420,t418⟩ := jumpIf p r418 23 6 4 false win rfl
    (immediate p 419 4 (by decide) rfl) rfl rfl rfl
  rw [stack remaining d,if_pos rfl] at r420
  obtain ⟨k,r433,t420⟩ := jumpRel p r420 6 6 13 win rfl
    (immediate p 421 13 (by decide) rfl) rfl rfl
  exact ⟨args.gas,args.value,owner,k,r433,by omega⟩

theorem first (ctx : ctxType) (run : Walk m last n (reg 344 7 7))
    (amount : counter < 2^128) (valid : account < 2^251) :
    WriteAt m 0 g key counter ∧ Read m 15 (word account) ∧
      ∃ k, Walk m last k (reg 444 27 7) ∧ n = k+33 := by
  have p := ctx.program
  obtain ⟨gas,read,owner,_,r433,t0⟩ := decode ctx run amount valid
  obtain ⟨_,domain,r435,t433⟩ := copyCell p r433 24 6 ⟨0,434⟩ win rfl
    (immediate p 434 0 (by decide) rfl) rfl 435 rfl
  obtain ⟨_,address,r437,t435⟩ := copyCell p r435 25 6 ⟨0,436⟩ win rfl
    (immediate p 436 key (by decide) rfl) rfl 437 rfl
  obtain ⟨_,kind,r439,t437⟩ := copyCell p r437 26 6 ⟨0,438⟩ win rfl
    (immediate p 438 (ascii "StorageWrite") (by decide) rfl) rfl 439 rfl
  obtain ⟨_,_,ka,v0,r440,t439⟩ := indexed p r439 26 2 3 0 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,ga,v1,r441,t440⟩ := indexed p r440 8 2 3 1 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,da,v2,r442,t441⟩ := indexed p r441 24 2 3 2 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,aa,v3,r443,t442⟩ := indexed p r442 25 2 3 3 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,k,va,v4,r444,t443⟩ := indexed p r443 10 2 3 4 false ctx.system win rfl rfl rfl rfl
  rw [stack ka kind] at v0
  rw [stack ga gas] at v1
  rw [stack da domain] at v2
  rw [stack aa address] at v3
  rw [stack va read] at v4
  have small : g < 2^64 := (Nat.le_add_right ..).trans_lt ctx.bound
  exact ⟨⟨v0,v1,v2,v3,v4,small,by decide,amount.trans (by decide)⟩,owner,k,r444,by omega⟩

theorem second (ctx : ctxType) (run : Walk m last n (reg 444 27 7))
    (owner : Read m 15 (word account)) (valid : account < 2^251)
    (left : m.read ⟨3,5⟩ = some (word (g-5000))) (tag : m.read ⟨3,6⟩ = some (word 0)) :
    WriteAt m 7 (g-5000) ownerKey account ∧
      ∃ k, Walk m last k (reg 459 32 7) ∧ n = k+11 := by
  have p := ctx.program
  obtain ⟨_,_,rd,t,r445,t444⟩ := indexed p run 27 2 3 6 true ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,flag,r447,t445⟩ := jumpIf p r445 27 6 40 false win rfl
    (immediate p 446 40 (by decide) rfl) rfl rfl rfl
  rw [stack flag rd,fixed t tag,if_pos rfl] at r447
  obtain ⟨_,_,gas,cell,r448,t447⟩ := indexed p r447 28 2 3 5 true ctx.system win rfl rfl rfl rfl
  rw [fixed cell left] at gas
  obtain ⟨_,domain,r450,t448⟩ := copyCell p r448 29 6 ⟨0,449⟩ win rfl
    (immediate p 449 0 (by decide) rfl) rfl 450 rfl
  obtain ⟨_,address,r452,t450⟩ := copyCell p r450 30 6 ⟨0,451⟩ win rfl
    (immediate p 451 ownerKey (by decide) rfl) rfl 452 rfl
  obtain ⟨_,kind,r454,t452⟩ := copyCell p r452 31 6 ⟨0,453⟩ win rfl
    (immediate p 453 (ascii "StorageWrite") (by decide) rfl) rfl 454 rfl
  obtain ⟨_,_,ka,v0,r455,t454⟩ := indexed p r454 31 2 3 7 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,ga,v1,r456,t455⟩ := indexed p r455 28 2 3 8 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,da,v2,r457,t456⟩ := indexed p r456 29 2 3 9 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,aa,v3,r458,t457⟩ := indexed p r457 30 2 3 10 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,k,va,v4,r459,t458⟩ := indexed p r458 15 2 3 11 false ctx.system win rfl rfl rfl rfl
  rw [stack ka kind] at v0
  rw [stack ga gas] at v1
  rw [stack da domain] at v2
  rw [stack aa address] at v3
  rw [stack va owner] at v4
  have small : g < 2^64 := (Nat.le_add_right ..).trans_lt ctx.bound
  exact ⟨⟨v0,v1,v2,v3,v4,(Nat.sub_le ..).trans_lt small,by decide,
    valid.trans (by decide)⟩,k,r459,by omega⟩

#print axioms first
#print axioms second
end MeteredCounter.Constructor
