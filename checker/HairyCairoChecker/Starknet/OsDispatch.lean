import HairyCairoChecker.Starknet.OsWindows
import HairyCairoSpec.Trust.OsInvocation

/-! # Executed fragments of the December OS

The caller supplies a trace, a memory and candidate row numbers. Recheck the
relevant instructions on that memory. Slice runs out of the checked trace,
including a suffix ending exactly at the runner return. No commitment to
these bytes or correspondence to an outer proof is asserted here.
-/

namespace HairyCairoChecker.V1.OsDispatch

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust

/-- The December program starts at 1 in the relocated PIE. -/
abbrev region := InRange 1 16376

/-- Candidate positions of the common table initializer and closing code. -/
structure Cuts where
  /-- First name assertion. -/
  init : Nat
  /-- First instruction of the relocation and return sequence. -/
  close : Nat

private def seek (tr : Nat → Registers) (pc i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if (tr i).pc = pc then i else seek tr pc (i+1) n

/-- Row discovery is outside the proof. Every row used below is rechecked. -/
def locate (tr : Nat → Registers) (n : Nat) : Cuts :=
  ⟨seek tr 1455 0 n, seek tr 16149 0 n⟩

/-- Test a signed instruction list, including immediate words. -/
def loaded (m : Memory) (pc : Nat) (ws : List Int) : Bool :=
  (List.range ws.length).all fun i => decide (m (pc+i) = some (Felt.ofInt (ws.getD i 0)))

/-- All compiled fragments used for initialization, execution and closing. -/
def code (m : Memory) : Bool :=
  loaded m 1 OsValidateFrame.apWords &&
  loaded m 1348 OsSelect.words &&
  loaded m 1383 OsValidate.words &&
  loaded m 1502 OsSelect.prefixWords &&
  loaded m 1513 OsValidate.updateWords &&
  loaded m 2405 OsSelect.inputWords &&
  loaded m 6906 OsSelect.siteWords &&
  loaded m 6914 OsValidateFrame.frameWords &&
  loaded m 8907 OsValidateFrame.legacyWords &&
  loaded m 1455 OsNames.nameWords &&
  loaded m 1475 OsValidate.widthWords &&
  loaded m 15 OsExit.neqWords &&
  loaded m 285 OsExit.relocateWords &&
  loaded m 16149 OsExit.exitWords

/-- All subroutine proofs use words in one memory at one base. -/
structure Image (m : Memory) : Prop where
  /-- Modern dispatch and shared selector and validator. -/
  invoke : OsInvocation.Image m 1
  /-- Legacy dispatch. -/
  legacy : Loaded m 8907 OsValidateFrame.legacyWords
  /-- Builtin name assertions. -/
  names : Loaded m 1455 OsNames.nameWords
  /-- Builtin width assertions. -/
  widths : Loaded m 1475 OsValidate.widthWords
  /-- End of main and both calls. -/
  exit : OsExit.Image m 1

variable {m : Memory} {tr : Nat → Registers} {n i j : Nat} {c : Cuts} {r : OsRange}

/-- Every tested instruction word, with its original signed immediate, is present in memory. -/
theorem loaded_sound {pc : Nat} {ws : List Int} (h : loaded m pc ws = true) :
    Loaded m pc ws := by
  intro k lt
  have hk := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr lt))
  simpa only [List.getD, List.getElem?_eq_getElem lt, Option.getD_some] using hk

/-- The executable word comparison supplies each loaded-code premise. -/
theorem image (h : code m = true) : Image m := by
  simp only [code, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩,h⟩,k⟩,l⟩,o⟩,p⟩,q⟩,s⟩,t⟩ := h
  exact ⟨⟨loaded_sound a,loaded_sound b,loaded_sound d,loaded_sound e,loaded_sound f,
    loaded_sound g,loaded_sound h,loaded_sound k⟩,loaded_sound l,loaded_sound o,
    loaded_sound p,⟨loaded_sound q,loaded_sound s,loaded_sound t⟩⟩

/-- Check a short interval before a known boundary. -/
def within (tr : Nat → Registers) (i j : Nat) : Bool :=
  decide (i ≤ j) && (List.range (j-i)).all fun k => decide (region (tr (i+k)).pc)

/-- A successful interval test cuts out exactly the specified run. -/
theorem cut (cpu : Trace m n tr) (le : j ≤ n) (h : within tr i j = true) :
    RunIn m region (j-i) (tr i) (tr j) := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
  have fit := h.1
  have run := OsTrace.window (region := region) (i := i) (count := j-i) cpu
    (by omega) (fun k lo hi => by
      have hk := of_decide_eq_true (List.all_eq_true.mp h.2 (k-i) (List.mem_range.mpr (by omega)))
      rwa [Nat.add_sub_of_le lo] at hk)
  rwa [Nat.add_sub_of_le fit] at run

/-- Every prefix starting at a trace row can be continued to its *first*
departure from the OS. The departure may be the next contract entry. -/
theorem untilOutside (cpu : Trace m n tr) (outside : ¬region (tr n).pc) (le : i ≤ n) :
    ∃ k, i+k ≤ n ∧ RunIn m region k (tr i) (tr (i+k)) ∧ ¬region (tr (i+k)).pc := by
  generalize eq : n-i = room
  induction room generalizing i with
  | zero =>
    have same : i = n := by omega
    subst i
    exact ⟨0,le,.done _,outside⟩
  | succ room ih =>
    by_cases inside : region (tr i).pc
    · obtain ⟨k,fit,run,out⟩ := ih (i := i+1) (by omega) (by omega)
      refine ⟨k+1,by omega,?_⟩
      rw [show i+(k+1) = i+1+k by omega]
      exact ⟨.step inside (cpu i (by omega)) run,out⟩
    · exact ⟨0,le,.done _,inside⟩

/-- Require the real main frame, an internal initialization row and the
final uninterrupted exit, with range endpoints read from this frame. -/
def setup (m : Memory) (tr : Nat → Registers) (n : Nat) (c : Cuts) (r : OsRange) : Bool :=
  let f := (tr 0).fp
  code m &&
  decide (tr 0 = ⟨16091,f,f⟩ ∧ 13 ≤ f ∧ f < 2^64 ∧
    c.init < c.close ∧ c.close < n ∧ (tr c.init).pc = 1455 ∧ (tr c.init).fp + 20 < PRIME ∧
    (tr c.close).pc = 16149 ∧ (tr c.close).fp = f ∧ 3 ≤ (tr c.close).ap ∧
    ¬region (tr n).pc ∧ (tr n).pc < PRIME ∧ m (f-1) = some (Felt.ofNat' (tr n).pc) ∧
    m (f-11) = some r.received ∧ m (f+5) = some r.split ∧ m ((tr n).ap-9) = some r.returned) &&
  within tr c.close n

/-- The same initializer, main frame and final registers supply the table,
all seven tracked outputs, relocation and both O6 facts. -/
structure Executed (m : Memory) (tr : Nat → Registers) (n : Nat) (c : Cuts) (r : OsRange) : Prop where
  /-- The pinned fragments in this memory. -/
  program : Image m
  /-- The final row is outside the program. -/
  outside : ¬region (tr n).pc
  /-- Initializer before the final check. -/
  order : c.init < c.close ∧ c.close < n
  /-- Names and widths came from the same initializer frame. -/
  names : OsNames.Names m (Felt.ofNat' ((tr c.init).fp+1))
  /-- Actual execution of the width assertions. -/
  widths : OsComposition.Initialized m 1 (Felt.ofNat' ((tr c.init).fp+11))
  /-- Range input at the entry slot. -/
  input : m ((tr 0).fp-11) = some r.received
  /-- Main frame retains the split. -/
  split : m ((tr 0).fp+5) = some r.split
  /-- Relocation equates the final OS cursor with that split. -/
  relocation : m ((tr c.close).ap-3) = some r.split
  /-- Main returns the final contract pointer. -/
  last : m ((tr 0).fp+8) = some r.returned
  /-- Returned range slot. -/
  output : m ((tr n).ap-9) = some r.returned
  /-- Every other tracked output is copied from its concrete source. -/
  outputs : OsExit.Outputs m (tr c.close).ap (tr 0).fp (tr n).ap
  /-- O6 movement. -/
  moved : r.received ≠ r.returned
  /-- O6 range length. -/
  first : m r.received.val = some (r.returned - r.split)

/-- Derive the assertions from trace transitions, including the final
return. Neither O6 assertion is an input to the executable test. -/
theorem executed (cpu : Trace m n tr) (h : setup m tr n c r = true) : Executed m tr n c r := by
  simp only [setup, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨p,_,lo,bound,order,lt,init,room,close,fp,ap,out,small,ret,input,split,output⟩,ok⟩ := h
  have im := image p
  obtain ⟨k,_,run,ext⟩ := untilOutside (i := c.init) cpu out (by omega)
  have tables : RunIn m region k ⟨1455,(tr c.init).ap,(tr c.init).fp⟩ (tr (c.init+k)) := by
    rw [← init]
    exact run
  obtain ⟨names,widths⟩ := OsNames.tables (b := 1) im.names im.widths room tables ext
  have finish : RunIn m region (n-c.close) ⟨16149,(tr c.close).ap,(tr 0).fp⟩ (tr n) := by
    rw [← close,← fp]
    exact cut cpu (Nat.le_refl _) ok
  have caller : ¬region (Felt.ofNat' (tr n).pc).val := by
    rwa [Felt.val_ofNat', Nat.mod_eq_of_lt small]
  obtain ⟨B,T,E,hb,ht,rel,final,_,he,_,outputs,ne,len,_⟩ :=
    OsExit.exit_frame im.exit (by decide) bound (by omega) ap finish out ret caller
  cases input.symm.trans hb
  cases split.symm.trans ht
  cases output.symm.trans he
  exact ⟨im,out,⟨order,lt⟩,names,widths,input,split,rel,final,output,outputs,ne,len⟩

end HairyCairoChecker.V1.OsDispatch
