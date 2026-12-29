import HairyCairoSpec.Trust.OsTasks
import HairyCairoSpec.Refine.Block

/-! # The bit check in the registered 1182-word bootloader

From entry into the check until a run leaves the code region, extract the
bit equations of the actual recursive instructions. No hint values are assumed.
This is a local result about one simple-loader invocation. Its output pointer
can precede the final public stop when the outer loader does further work. -/

namespace HairyCairoSpec.Trust.OsLoader

open HairyCairoSpec.Casm HairyCairoSpec.Refine

private abbrev ap (k : Int) : CellRef := ⟨.ap,k⟩
private abbrev fp (k : Int) : CellRef := ⟨.fp,k⟩
private abbrev jump : Instr := ⟨.jnz (.imm 5) (fp (-3)), false⟩
private abbrev done : Instr := ⟨.assertEq (fp (-4)) (.imm 0), false⟩
private abbrev reserve : Instr := ⟨.addAp (.imm 1), false⟩
private abbrev recurse : Instr := ⟨.call (.imm (-13)) true, false⟩
private def step : List Instr := [
  ⟨.assertEq (ap 0) (.binOp .add (ap (-1)) (.deref (ap (-1)))), true⟩,
  ⟨.assertEq (fp (-4)) (.binOp .add (ap 0) (.deref (ap (-1)))), true⟩,
  ⟨.assertEq (ap (-1)) (.binOp .mul (ap (-1)) (.deref (ap (-1)))), false⟩,
  ⟨.assertEq (ap 0) (.deref (ap (-3))), true⟩,
  ⟨.assertEq (ap 0) (.binOp .add (fp (-3)) (.imm (-1))), true⟩]
private def header : List Instr := [
  ⟨.assertEq (ap (-1)) (.binOp .add (ap 0) (.deref (ap (-7)))), true⟩,
  ⟨.assertEq (ap 0) (.imm 64), true⟩]
private def testCode : List Instr := [jump,done,⟨.ret,false⟩,reserve] ++ (step ++ [recurse,⟨.ret,false⟩])
private def beginCode : List Instr := header ++ [⟨.call (.imm 14) true,false⟩]

/-- Registered words 752–756. -/
def beginWords : List Int := [
  0x48307ff980007fff, 0x480680017fff8000, 64, 0x1104800180018000,
  14]

/-- Registered words 769–784. -/
def testWords : List Int := [
  0x20780017fff7ffd, 5, 0x400780017fff7ffc, 0,
  0x208b7fff7fff7ffe, 0x40780017fff7fff, 1, 0x48307fff7fff8000,
  0x48317fff80007ffc, 0x40507fff7fff7fff, 0x48127ffd7fff8000, 0x482680017ffd8000,
  -1, 0x1104800180018000, -13, 0x208b7fff7fff7ffe]

private theorem bytes : testWords = wordsOf testCode ∧ beginWords = wordsOf beginCode := by decide +kernel

variable {m : Memory} {b k a : Nat} {u : Registers} {x : Felt}

private theorem rdFp {pc a f j : Nat} {i : Int} (h : (f : Int) + i = j) :
    CellRef.read m ⟨pc,a,f⟩ (fp i) = m j := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]; congr 1; simp only [Option.bind_some]; congr 1; omega

private theorem digit {n : Nat} (arg : m a = some x) (counter : m (a+1) = some (Felt.ofNat' (n+1)))
    (holds : AssertsHold m step ⟨b+776,a+5,a+4⟩) :
    ∃ q : Felt, x - (q+q) = (x - (q+q)) * (x - (q+q)) ∧
      m (a+7) = some q ∧ m (a+8) = some (Felt.ofNat' n) := by
  obtain ⟨⟨d,wd,hd⟩,⟨v,hv,r⟩,⟨t,wt,ht⟩,⟨q,wq,hq⟩,⟨j,wj,hj⟩,_⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, ResOperand.eval,
    DerefOrImm.eval, Operation.apply] at wd hd hv r wt ht wq hq wj hj
  rw [rdFp (j := a) (by omega), arg] at hv
  cases hv
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at hq
  rw [rdAp _ _ _ _ _ (a+5) (by omega)] at wd
  rw [rdAp _ _ _ _ _ (a+4) (by omega),hq] at hd
  rw [rdAp _ _ _ _ _ (a+6) (by omega)] at wt
  rw [rdAp _ _ _ _ _ (a+6) (by omega),wt] at ht
  rw [rdAp _ _ _ _ _ (a+6) (by omega), wt, rdAp _ _ _ _ _ (a+5) (by omega),wd] at r
  rw [rdAp _ _ _ _ _ (a+7) (by omega)] at wq
  rw [rdAp _ _ _ _ _ (a+8) (by omega)] at wj
  rw [rdFp (j := a+1) (by omega), counter] at hj
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hd ht r hj
  rw [Felt.ofNat'_add, Felt.add_assoc', show Felt.ofNat' 1 + Felt.ofInt (-1) = 0 by decide,
    Fin.add_zero] at hj
  have e : x - (q+q) = t := CairoPrime.add_cancel (z := q+q) (by rw [CairoPrime.sub_add,hd,r])
  rw [← hj] at wj
  exact ⟨q, by rw [e, ht], wq, wj⟩

private theorem recursive_pc (addr : b + 1182 < 2^64) :
    (b + 782 + (Felt.ofInt (-13)).val) % PRIME = b + 769 := by
  have := two_pow_251_lt_PRIME
  have small : b + 769 < PRIME := by omega
  have neg : (Felt.ofInt (-13)).val = PRIME - 13 := by decide +kernel
  rw [neg, show b+782+(PRIME-13) = b+769+PRIME by omega, Nat.add_mod_right, Nat.mod_eq_of_lt small]

/-- Every terminating descent through `verify_non_negative` enforces its bit
equations. The argument need not have been computed by the supplied hint. -/
theorem verify (code : Loaded m (b+769) testWords) (addr : b + 1182 < 2^64)
    (out : ¬InRange (b+752) 33 u.pc) {n : Nat} (small : n ≤ 64)
    (room : a + 7*n + 4 < PRIME)
    (arg : m a = some x) (counter : m (a+1) = some (Felt.ofNat' n))
    (run : RunIn m (InRange (b+752) 33) k ⟨b+769,a+4,a+4⟩ u) : BitSteps n x := by
  rw [bytes.1] at code
  obtain ⟨first, tail⟩ := loaded_appendCode.mp code
  obtain ⟨l0,ls⟩ := loaded_cons.mp first
  obtain ⟨l1,ls⟩ := loaded_cons.mp ls
  have l2 := (loaded_cons.mp (loaded_cons.mp ls).2).1
  obtain ⟨l3,l4⟩ := loaded_appendCode.mp tail
  induction n generalizing k a x
  all_goals
    obtain ⟨⟨p,v,f⟩,_,_,⟨d,hd,zero,pos,hv,hf⟩,rest⟩ :=
      run.stepAt ⟨by simp, by simp⟩ out (ins := jump) (by decide) l0
    rw [rdFp (j := a+1) (by omega), counter] at hd
    cases hd
    change v = a+4 at hv
    change f = a+4 at hf
    subst v f
    first
    | have h : p = b+771 := zero (by decide)
      subst p
      obtain ⟨_,_,_,⟨⟨w,hw,r⟩,_,_,_⟩,_⟩ :=
        rest.stepAt ⟨by simp, by simp⟩ out (ins := done) (by decide) l1
      rw [rdFp (j := a) (by omega),arg] at hw
      cases hw
      exact (Option.some.inj (show some (0 : Felt) = some x from r)).symm
    | skip
  rename_i n ih _ _
  have nz : Felt.ofNat' (n+1) ≠ 0 := by
    intro bad
    have h := congrArg Fin.val bad
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)] at h
    change n+1 = 0 at h
    omega
  obtain ⟨imm,hi,hp⟩ := pos nz
  change some (Felt.ofInt 5) = some imm at hi
  cases hi
  change p = (b+769 + (Felt.ofInt 5).val) % PRIME at hp
  rw [relJump_small (by omega) (by decide) (by decide)] at hp
  have hpc : p = b+774 := hp
  clear hp
  subst p
  obtain ⟨⟨pc,v,f⟩,_,_,⟨r,hr,hp,hv,hf⟩,more⟩ :=
    rest.stepAt ⟨by simp, by simp⟩ out (ins := reserve) (by decide) l2
  change some (Felt.ofInt 1) = some r at hr
  cases hr
  change pc = b+776 at hp
  change f = a+4 at hf
  change v = (a+4+1) % PRIME at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  subst pc v f
  obtain ⟨h,j,_,go⟩ := more.asserts (code := step) (by decide) (by decide) l3
    (fun i hi => by have : i < 6 := hi; exact ⟨by simp; omega, by simp; omega⟩) out
  obtain ⟨q,bit,copy,next⟩ := digit arg counter h
  change RunIn m _ j ⟨b+782,a+9,a+4⟩ u at go
  obtain ⟨⟨pc,v,f⟩,_,_,⟨d,hd,_,_,hp,hv,hf⟩,last⟩ :=
    go.stepAt ⟨by simp, by simp⟩ out (ins := recurse) (by decide) (loaded_cons.mp l4).1
  simp only [DerefOrImm.eval, Option.some.injEq] at hd
  subst hd
  simp only [jumpTarget, ↓reduceIte] at hp
  rw [recursive_pc addr] at hp
  change v = a+11 at hv
  change f = a+11 at hf
  subst pc v f
  exact ⟨q,bit,ih (a := a+7) (by omega) (by omega) copy next last⟩

/-- Word 752 asserts the difference, word 753 fixes the number of bits, and
word 755 calls the check. The two stack cells are the extra input here. -/
theorem additional {f : Nat} {T E : Felt}
    (code : Loaded m (b+769) testWords) (site : Loaded m (b+752) beginWords)
    (addr : b + 1182 < 2^64) (room : 7 ≤ a ∧ a + 452 < PRIME)
    (start : m (a-7) = some T) (stop : m (a-1) = some E)
    (run : RunIn m (InRange (b+752) 33) k ⟨b+752,a,f⟩ u) (out : ¬InRange (b+752) 33 u.pc) :
    BitSteps 64 (E-T) := by
  rw [bytes.2] at site
  obtain ⟨h,c⟩ := loaded_appendCode.mp site
  obtain ⟨⟨⟨v,hv,hr⟩,⟨w,hw,hi⟩,_⟩,j,_,next⟩ := run.asserts (code := header)
    (by decide) (by decide) h (fun i hi => by have : i < 3 := hi; exact ⟨by simp <;> omega, by simp <;> omega⟩) out
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, DerefOrImm.eval, Operation.apply]
    at hv hr hw hi
  rw [rdAp _ _ _ _ _ (a-1) (by omega), stop] at hv
  cases hv
  rw [rdAp _ _ _ _ _ a (by omega), rdAp _ _ _ _ _ (a-7) (by omega), start] at hr
  simp only [Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at hr
  obtain ⟨d,hd,eq⟩ := hr
  have diff : d = E-T := CairoPrime.add_cancel (z := T) (by rw [eq,CairoPrime.sub_add])
  rw [diff] at hd
  rw [rdAp _ _ _ _ _ (a+1) (by omega)] at hw
  cases hi
  change RunIn m _ j ⟨b+755,a+2,f⟩ u at next
  obtain ⟨⟨pc,v,g⟩,_,_,⟨t,ht,_,_,hp,hv,hg⟩,tail⟩ :=
    next.stepAt ⟨by simp, by simp⟩ out (ins := ⟨.call (.imm 14) true,false⟩) (by decide) (loaded_cons.mp c).1
  change some (Felt.ofInt 14) = some t at ht
  cases ht
  change pc = (b + 755 + (Felt.ofInt 14).val) % PRIME at hp
  rw [relJump_small (by omega) (by decide) (by decide)] at hp
  change v = a+4 at hv
  change g = a+4 at hg
  subst pc v g
  exact verify code addr out (by decide : 64 ≤ 64) room.2 hd hw tail

end HairyCairoSpec.Trust.OsLoader
