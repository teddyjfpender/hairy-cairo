import HairyCairoChecker.Starknet.OsDispatch
import HairyCairoSpec.Trust.OsLoaderSchedule

/-! # Recheck direct loader frames in a supplied CPU trace

This checker uses a relocated simple loader at address one and ordinary
December OS tasks with eleven builtins. The input rows are suggestions.
A successful check plus CPU validity supplies the cuts consumed by
`OsLoaderSchedule.Trace` on the very same memory. Program identity beyond
the checked fragments and inclusion in a proof remain separate. -/

namespace HairyCairoChecker.V1.OsLoaderCuts

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust
open OsLoaderSchedule
open OsDispatch (loaded loaded_sound)

/-- The actual loader addresses in the joined memory. -/
abbrev loader := InRange 1 1182

/-- All code premises used by the direct OS call. -/
def caller (m : Memory) : Bool :=
  loaded m 7 OsValidateFrame.apWords && loaded m 13 OsLoaderSelect.words &&
  loaded m 42 OsLoaderSelect.inputWords && loaded m 59 OsValidate.words &&
  loaded m 622 OsLoaderSelect.siteWords && loaded m 631 OsLoaderSelect.callWords &&
  loaded m 632 OsLoaderSelect.resultWords && loaded m 680 OsLoaderTables.words

/-- Setup, dispatch, recursive returns, relocation and bit check. -/
def code (m : Memory) : Bool :=
  caller m && loaded m 671 OsLoaderSelect.splitWords && loaded m 724 OsLoaderSelect.setupWords &&
  loaded m 613 OsLoaderSelect.carryWords && loaded m 657 OsLoaderSelect.finishWords &&
  loaded m 786 OsLoaderSelect.loopWords && loaded m 747 OsLoaderSelect.closingWords &&
  loaded m 664 OsLoaderSelect.relocateWords && loaded m 753 OsLoader.beginWords &&
  loaded m 770 OsLoader.testWords

/-- Closing code for the ordinary OS at its own base. -/
def closing (m : Memory) (os : Nat) : Bool :=
  loaded m (os+14) OsExit.neqWords && loaded m (os+284) OsExit.relocateWords &&
  loaded m (os+16148) OsExit.exitWords

variable {m : Memory} {tr : Nat → Registers} {n i j os p : Nat}

private theorem caller_image (h : caller m = true) : OsLoaderLink.Image m 1 := by
  simp only [caller,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩ := h
  exact ⟨loaded_sound a,loaded_sound b,loaded_sound c,loaded_sound d,loaded_sound e,
    loaded_sound f,loaded_sound g,loaded_sound h⟩

/-- The checker supplies every loader fragment used by the proof. -/
theorem image (h : code m = true) : OsLoaderSchedule.Image m 1 := by
  simp only [code,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩ := h
  exact ⟨caller_image a,loaded_sound b,loaded_sound c,loaded_sound d,loaded_sound e,
    loaded_sound f,loaded_sound g,loaded_sound h,loaded_sound i,loaded_sound j⟩

private theorem exit_image (h : closing m os = true) : OsExit.Image m os := by
  simp only [closing,Bool.and_eq_true] at h
  exact ⟨loaded_sound h.1.1,loaded_sound h.1.2,loaded_sound h.2⟩

/-- Check only the short loader and closing intervals. The intervening
OS body has its own execution semantics and may invoke external code. -/
def within (tr : Nat → Registers) (b len i j : Nat) : Bool :=
  decide (i ≤ j) && (List.range (j-i)).all fun k => decide (InRange b len (tr (i+k)).pc)

/-- The half-open interval of this trace checked by `within`. -/
theorem cut {b len : Nat} (cpu : Casm.Trace m n tr) (le : j ≤ n)
    (h : within tr b len i j = true) : RunIn m (InRange b len) (j-i) (tr i) (tr j) := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at h
  have fit := h.1
  have run := OsTrace.window (region := InRange b len) (i := i) (count := j-i)
    cpu (by omega) (fun k lo hi => by
      have at_ := of_decide_eq_true (List.all_eq_true.mp h.2 (k-i) (List.mem_range.mpr (by omega)))
      rwa [Nat.add_sub_of_le lo] at at_)
  rwa [Nat.add_sub_of_le fit] at run

/-- Candidate CPU row positions for one call, with the proposed number
of pre-validation range cells consumed by its loader. -/
structure Visit where
  /-- Starting the program load at loader PC 587. -/
  load : Nat
  /-- The carry at loader PC 612. -/
  copy : Nat
  /-- Preparation for the absolute call at loader PC 621. -/
  call : Nat
  /-- First step of the ordinary OS. -/
  enter : Nat
  /-- First closing step at OS PC 16148. -/
  close : Nat
  /-- Return from this OS to its loader. -/
  back : Nat
  /-- Range cells consumed during this load. -/
  gap : Nat
  deriving Inhabited

/-- Derive stack addresses from the proposed trace cuts. -/
def Visit.task (v : Visit) (tr : Nat → Registers) : OsLoaderSchedule.Task :=
  ⟨(tr v.enter).pc-16090,(tr v.call).ap,(tr v.close).ap,v.gap⟩

/-- Test the common frame, documented builtin count, program address,
and range pointer before and after the supplied charge. -/
def frame (m : Memory) (p : Nat) (t : OsLoaderSchedule.Task) : Bool :=
  let c := (m (p+21)).getD 0
  let d := (m (p+32)).getD 0
  decide (1183 ≤ t.os ∧ t.os+16376 < 2^64 ∧ p+57 < 2^64 ∧
    t.a+154 < 2^64 ∧ 3 ≤ t.z ∧ t.z+328 < 2^64 ∧
    m (p+21) = some c ∧ m (p+28) = some (c + Felt.ofNat' t.gap) ∧
    m (p+30) = some (Felt.ofNat' (p+28)) ∧ m (p+32) = some d ∧
    m (p+33) = some (Felt.ofNat' 11) ∧ m (p+34) = some (Felt.ofNat' (t.os+16090)))

/-- Check the entire connected path from program load through the
loader's next exit. The caller supplies the endpoint, which can be the
next task's main or the loader's terminal row. -/
def valid (m : Memory) (tr : Nat → Registers) (n p stop : Nat) (v : Visit)
    (t : OsLoaderSchedule.Task) : Bool :=
  frame m p t && closing m t.os &&
  decide (v.load ≤ v.copy ∧ v.copy ≤ v.call ∧ v.call ≤ v.enter ∧ v.enter ≤ v.close ∧
    v.close ≤ v.back ∧ v.back ≤ stop ∧ stop ≤ n ∧
    tr v.load = ⟨588,p+28,p+28⟩ ∧ tr v.copy = ⟨613,(tr v.copy).ap,p+28⟩ ∧
    tr v.call = ⟨622,t.a,p+28⟩ ∧ ¬loader (tr v.enter).pc ∧
    tr v.close = ⟨t.os+16148,t.z,t.a+154⟩ ∧ ¬InRange t.os 16376 (tr v.back).pc ∧
    ¬loader (tr stop).pc) &&
  within tr 1 1182 v.load v.copy && within tr 1 1182 v.copy v.call &&
  within tr 1 1182 v.call v.enter && within tr t.os 16376 v.close v.back &&
  within tr 1 1182 v.back stop

/-- From successful checks, extract the loader runs, complete OS body
and first-exit runs required by the compiled instruction proofs. -/
theorem execution {t : OsLoaderSchedule.Task} {stop : Nat} {v : Visit} (cpu : Casm.Trace m n tr)
    (h : valid m tr n p stop v t = true) : Execution m 1 p t := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨slots,image⟩,order⟩,before⟩,carry⟩,prepare⟩,leave⟩,after⟩ := h
  simp only [frame,decide_eq_true_eq] at slots
  obtain ⟨apart,room,address,stack,lo,hi,old,charged,self,chosen,num,target⟩ := slots
  obtain ⟨_,c1,c2,c3,c4,c5,c6,load,copy,call,external,close,away,out⟩ := order
  have short : Casm.Trace m v.close tr := fun j lt => cpu j (by omega)
  have body := short.run c3
  have init := cut cpu (by omega) before
  have mid := cut cpu (by omega) carry
  have enter := cut cpu (by omega) prepare
  have exit := cut cpu (by omega) leave
  have tail := cut cpu c6 after
  rw [load,copy] at init
  rw [copy,call] at mid
  rw [call] at enter
  rw [close] at body exit
  refine ⟨exit_image image,.inl apart,⟨room,address⟩,⟨stack,lo,hi⟩,?_,self,⟨_,chosen⟩,num,target,
    ⟨_,_,_,init,mid⟩,⟨_,_,_,_,_,_,_,enter,external,body,exit,away,tail,out⟩⟩
  intro c atCell
  cases atCell.symm.trans old
  exact charged

end HairyCairoChecker.V1.OsLoaderCuts
