import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Refine.Field

/-! # The compiled Starknet OS range-check exit

The rebuilt OS enters this suffix at word 16148. `exit_sound` takes steps
of the VM, including the calls to relocation and assert_not_equal. It identifies
the input, split, returned slot and first cell in one memory. Reaching this suffix
with the OS frame and binding its input to a task are separate obligations.
`tools/check_os_snapshot.py` compares all three code fragments to the rebuild. -/

namespace HairyCairoSpec.Trust.OsExit

open HairyCairoSpec.Casm HairyCairoSpec.Refine

private abbrev ap (k : Int) : CellRef := ⟨.ap, k⟩
private abbrev fp (k : Int) : CellRef := ⟨.fp, k⟩
private abbrev push (x : CellRef) : Instr := ⟨.assertEq (ap 0) (.deref x), true⟩
private abbrev call (d : Int) : Instr := ⟨.call (.imm d) true, false⟩
private abbrev back : Instr := ⟨.ret, false⟩

private def relocate : List Instr := [⟨.assertEq (fp (-4)) (.deref (fp (-3))), false⟩, back]
private def neq : List Instr := [
  ⟨.assertEq (fp (-4)) (.binOp .add (ap 0) (.deref (fp (-3)))), true⟩,
  ⟨.jnz (.imm 4) (ap (-1)), false⟩,
  ⟨.assertEq (fp (-4)) (.binOp .add (fp (-4)) (.imm 1)), false⟩, back]
private def results : List Instr := [
  ⟨.assertEq (fp 8) (.binOp .add (ap 0) (.deref (ap (-12)))), true⟩,
  ⟨.assertEq (ap (-1)) (.doubleDeref (fp (-11)) 0), false⟩,
  push (ap (-14)), push (fp 9), push (fp 8), push (fp 10), push (fp 11), push (ap (-17)),
  push (fp 12), push (ap (-18)), push (fp 13), push (fp 14), push (fp 15)]
private def tailCode : List Instr :=
  [push (fp 5), push (ap (-4)), call (-15866), push (fp (-11)), push (fp 8), call (-16140)] ++
    (results ++ [back])

/-- Words 14–19. -/
def neqWords : List Int := [
  0x48297ffd80007ffc, 0x20680017fff7fff, 4, 0x402780017ffc7ffc,
  1, 0x208b7fff7fff7ffe]

/-- Words 284–285. -/
def relocateWords : List Int := [
  0x400b7ffd7fff7ffc, 0x208b7fff7fff7ffe]

/-- Words 16148–16169. -/
def exitWords : List Int := [
  0x480a80057fff8000, 0x48127ffc7fff8000, 0x1104800180018000, -15866,
  0x480a7ff57fff8000, 0x480a80087fff8000, 0x1104800180018000, -16140,
  0x48317ff480008008, 0x400280007ff57fff, 0x48127ff27fff8000, 0x480a80097fff8000,
  0x480a80087fff8000, 0x480a800a7fff8000, 0x480a800b7fff8000, 0x48127fef7fff8000,
  0x480a800c7fff8000, 0x48127fee7fff8000, 0x480a800d7fff8000, 0x480a800e7fff8000,
  0x480a800f7fff8000, 0x208b7fff7fff7ffe]

private theorem bytes : wordsOf neq = neqWords ∧ wordsOf relocate = relocateWords ∧
    wordsOf tailCode = exitWords := by decide +kernel

/-- Instructions used by the proof, relative to one program base. -/
structure Image (m : Memory) (b : Nat) : Prop where
  /-- The loaded inequality check. -/
  test : Loaded m (b + 14) neqWords
  /-- The loaded relocation equality. -/
  reloc : Loaded m (b + 284) relocateWords
  /-- The end of main, including its return. -/
  main : Loaded m (b + 16148) exitWords

private abbrev region (b : Nat) := InRange b 16376
variable {m : Memory} {b n a f : Nat} {u : Registers}

private theorem readFp {pc a f k : Nat} {i : Int} (h : (f : Int) + i = k) :
    CellRef.read m ⟨pc,a,f⟩ (fp i) = m k := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]; congr 1; simp only [Option.bind_some]; congr 1; omega

private theorem enter {at_ dest : Nat} {delta : Int}
    (small : b + 16376 < 2 ^ 64) (site : at_ + 2 < 16376)
    (target : (at_ : Int) + delta = dest) (neg : -16376 < delta ∧ delta < 0)
    (code : Loaded m (b + at_) (call delta).words)
    (run : RunIn m (region b) n ⟨b + at_, a, f⟩ u) (out : ¬region b u.pc) :
    m a = some (Felt.ofNat' f) ∧ m (a+1) = some (Felt.ofNat' (b+at_+2)) ∧
    ∃ k, RunIn m (region b) k ⟨b + dest, a+2, a+2⟩ u := by
  have good : (call delta).valid = true := rfl
  obtain ⟨⟨p,x,y⟩, k, _, ⟨v, hv, h0, h1, hp, hx, hy⟩, rest⟩ :=
    run.stepAt ⟨by simp, by simp; omega⟩ out good code
  change some (Felt.ofInt delta) = some v at hv
  cases hv
  change p = (b + at_ + (Felt.ofInt delta).val) % PRIME at hp
  rw [Felt.val_ofInt_of_neg neg.2 (by rw [PRIME_eq]; omega)] at hp
  have eq : p = b + dest := by
    rw [PRIME_eq] at hp
    omega
  change x = a + 2 at hx
  change y = a + 2 at hy
  subst x y
  rw [eq] at rest
  exact ⟨h0, h1, k, rest⟩

private theorem leave {pc sp ret : Nat}
    (code : Loaded m pc back.words) (where_ : region b pc)
    (addr : m (sp + 1) = some (Felt.ofNat' ret)) (frame : m sp = some (Felt.ofNat' f))
    (pr : ret < 2^64) (pf : f < 2^64)
    (run : RunIn m (region b) n ⟨pc, a, sp + 2⟩ u) (out : ¬region b u.pc) :
    ∃ k, RunIn m (region b) k ⟨ret, a, f⟩ u := by
  obtain ⟨⟨p,x,y⟩, k, _, ⟨v,w,hv,hw,hp,hx,hy⟩, rest⟩ :=
    run.stepAt where_ out (ins := back) (by decide) code
  rw [readFp (k := sp+1) (by omega), addr] at hv
  rw [readFp (k := sp) (by omega), frame] at hw
  cases hv; cases hw
  simp only [Felt.val_ofNat', Nat.mod_eq_of_lt (show ret < PRIME by rw [PRIME_eq]; omega),
    Nat.mod_eq_of_lt (show f < PRIME by rw [PRIME_eq]; omega)] at hp hy
  change x = a at hx
  subst p x y
  exact ⟨k, rest⟩

private theorem inequality {B E : Felt} (im : Image m b) (small : b + 16376 < 2 ^ 64)
    (fst : m a = some B) (snd : m (a+1) = some E)
    (run : RunIn m (region b) n ⟨b+14,a+4,a+4⟩ u) (out : ¬region b u.pc) :
    B ≠ E ∧ ∃ k, RunIn m (region b) k ⟨b+19,a+5,a+4⟩ u := by
  have code := im.test
  rw [← bytes.1] at code
  obtain ⟨l0, tail⟩ := loaded_cons.mp code
  obtain ⟨l1, tail⟩ := loaded_cons.mp tail
  obtain ⟨l2, _⟩ := loaded_cons.mp tail
  obtain ⟨⟨p,x,y⟩, _, _, ⟨⟨v,hv,add⟩,hp,hx,hy⟩, r1⟩ :=
    run.stepAt ⟨by simp, by simp⟩ out (ins := ⟨.assertEq (fp (-4)) (.binOp .add (ap 0) (.deref (fp (-3)))), true⟩)
      (by decide) l0
  rw [readFp (k := a) (by omega), fst] at hv
  cases hv
  simp only [ResOperand.eval, DerefOrImm.eval, rdAp m _ (a+4) _ 0 (a+4) (by omega),
    readFp (k := a+1) (i := -3) (f := a+4) (by omega), snd, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq,
    Operation.apply] at add
  obtain ⟨d,hd,sum⟩ := add
  change p = b+15 at hp
  change x = a+5 at hx
  change y = a+4 at hy
  subst p x y
  obtain ⟨⟨q,c,g⟩, k, _, ⟨w,hw,zero,pos,hc,hg⟩, r2⟩ :=
    r1.stepAt ⟨by simp, by simp⟩ out (ins := ⟨.jnz (.imm 4) (ap (-1)), false⟩) (by decide) l1
  rw [rdAp m _ _ _ _ (a+4) (by omega), hd] at hw
  cases hw
  change c = a+5 at hc
  change g = a+4 at hg
  subst c g
  have diff : d ≠ 0 := by
    intro hz
    have next : q = b+17 := zero hz
    subst q
    obtain ⟨_,_,_,⟨⟨v,hv,bad⟩,_,_,_⟩,_⟩ :=
      r2.stepAt ⟨by simp, by simp⟩ out
        (ins := ⟨.assertEq (fp (-4)) (.binOp .add (fp (-4)) (.imm 1)), false⟩) (by decide) l2
    rw [readFp (k := a) (by omega), fst] at hv
    cases hv
    simp only [ResOperand.eval, readFp (k := a) (i := -4) (f := a+4) (by omega), fst, Option.bind_some, DerefOrImm.eval,
      Option.map_some, Option.some.injEq, Operation.apply, show Felt.ofInt 1 = 1 by decide] at bad
    have : (1 : Felt) ≠ 0 := by decide
    apply this
    apply CairoPrime.add_cancel (z := B)
    rw [Fin.zero_add, show (1 : Felt) + B = B + 1 by apply Fin.ext; rw [Felt.val_add, Felt.val_add, Nat.add_comm], bad]
  obtain ⟨v,hv,pc⟩ := pos diff
  change some (Felt.ofInt 4) = some v at hv
  cases hv
  change q = (b+15 + (Felt.ofInt 4).val) % PRIME at pc
  rw [relJump_small (by omega) (by decide) (by decide)] at pc
  subst q
  refine ⟨?_, k, r2⟩
  intro eq
  apply diff
  apply CairoPrime.add_cancel (z := E)
  rw [sum, Fin.zero_add, eq]

private def start : List Instr := [push (fp 5), push (ap (-4))]
private def args : List Instr := [push (fp (-11)), push (fp 8)]

private theorem first_part (im : Image m b) (small : b + 16376 < 2^64)
    (frame : f < 2^64) (room : 3 ≤ a)
    (run : RunIn m (region b) n ⟨b+16148, a, f⟩ u) (out : ¬region b u.pc) :
    ∃ T k, m (f+5) = some T ∧ m (a-3) = some T ∧
      RunIn m (region b) k ⟨b+16152, a+4, f⟩ u := by
  have code := im.main
  rw [← bytes.2.2] at code
  change Loaded m (b+16148) (wordsOf (start ++ [call (-15866)] ++
    (args ++ [call (-16140)] ++ (results ++ [back])))) at code
  obtain ⟨l,_⟩ := loaded_appendCode.mp code
  obtain ⟨left, right⟩ := loaded_appendCode.mp l
  obtain ⟨⟨⟨v,w0,r0⟩,⟨t,w1,r1⟩,_⟩,k,_,rest⟩ := run.asserts (code := start) (by decide) (by decide) left
    (fun j hj => by have : j < 2 := hj; exact ⟨by simp; omega, by simp; omega⟩) out
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval] at r0 w1 r1
  rw [readFp (k := f+5) (by omega)] at r0
  rw [rdAp _ _ _ _ _ (a-3) (by omega)] at r1
  rw [rdAp _ _ _ _ _ a (by omega)] at w0
  rw [rdAp _ _ _ _ _ (a+1) (by omega)] at w1
  change RunIn m _ k ⟨b+16150,a+2,f⟩ u at rest
  obtain ⟨save,pc,j,body⟩ := enter (at_ := 16150) (dest := 284) (delta := -15866)
    small (by decide) (by decide) (by decide) (loaded_cons.mp right).1 rest out
  have rel := im.reloc
  rw [← bytes.2.1] at rel
  obtain ⟨l0,l1⟩ := loaded_cons.mp rel
  obtain ⟨⟨p,x,y⟩, _, _, ⟨⟨z,hz,eq⟩,hp,hx,hy⟩, last⟩ :=
    body.stepAt ⟨by simp, by simp⟩ out (by decide) l0
  rw [readFp (k := a) (by omega), w0] at hz
  cases hz
  simp only [ResOperand.eval] at eq
  rw [readFp (k := a+1) (by omega), w1] at eq
  cases eq
  change p = b+285 at hp
  change x = a+4 at hx
  change y = a+4 at hy
  subst p x y
  obtain ⟨l,r⟩ := leave (pc := b+285) (loaded_cons.mp l1).1 ⟨by simp, by simp⟩ pc save
    (by omega) frame last out
  exact ⟨_, l, r0, r1, r⟩

/-- The seven tracked non-range outputs. The two AP-relative sources
are the EC-op and Poseidon results. Modular entries describe headers only. -/
structure Outputs (m : Memory) (a f endAp : Nat) : Prop where
  /-- pedersen at output index 1. -/
  pedersen : m (endAp-10) = m (f+9)
  /-- bitwise at output index 4. -/
  bitwise : m (endAp-7) = m (f+11)
  /-- ecOp at output index 5. -/
  ecOp : m (endAp-6) = m (a-2)
  /-- poseidon at output index 7. -/
  poseidon : m (endAp-4) = m (a-1)
  /-- rc96 at output index 8. -/
  rc96 : m (endAp-3) = m (f+13)
  /-- addMod at output index 9. -/
  addMod : m (endAp-2) = m (f+14)
  /-- mulMod at output index 10. -/
  mulMod : m (endAp-1) = m (f+15)

/-- Every run through the compiled closing code checks O6. The transaction
range start is the relocated split. The final pointer in the third of eleven
output slots is exactly the endpoint compared to the incoming pointer.
The final ret also restores the saved caller frame pointer. -/
theorem exit_frame (im : Image m b) (small : b + 16376 < 2^64)
    (frame : f < 2^64) (input : 11 ≤ f) (room : 3 ≤ a)
    (run : RunIn m (InRange b 16376) n ⟨b+16148,a,f⟩ u) (out : ¬InRange b 16376 u.pc)
    {caller : Felt} (ret : m (f-1) = some caller) (external : ¬InRange b 16376 caller.val) :
    ∃ B T E : Felt, m (f-11) = some B ∧ m (f+5) = some T ∧ m (a-3) = some T ∧
      m (f+8) = some E ∧ u.ap = a+21 ∧ m (u.ap-9) = some E ∧ u.pc = caller.val ∧
      Outputs m a f u.ap ∧ B ≠ E ∧ m B.val = some (E-T) ∧
      ∃ saved : Felt, m (f-2) = some saved ∧ u.fp = saved.val := by
  obtain ⟨T,k,temp,t,rest⟩ := first_part im small frame room run out
  have code := im.main
  rw [← bytes.2.2] at code
  change Loaded m (b+16148) (wordsOf (start ++ [call (-15866)] ++
    (args ++ [call (-16140)] ++ (results ++ [back])))) at code
  have mid := (loaded_appendCode.mp code).2
  obtain ⟨l12,l16⟩ := loaded_appendCode.mp mid
  obtain ⟨left,right⟩ := loaded_appendCode.mp l12
  obtain ⟨⟨⟨B,w0,r0⟩,⟨E,w1,r1⟩,_⟩,j,_,next⟩ := rest.asserts (code := args) (by decide) (by decide) left
    (fun i hi => by have : i < 2 := hi; exact ⟨by simp; omega, by simp; omega⟩) out
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval] at r0 w1 r1
  rw [readFp (k := f-11) (by omega)] at r0
  rw [readFp (k := f+8) (by omega)] at r1
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at w0
  rw [rdAp _ _ _ _ _ (a+5) (by omega)] at w1
  change RunIn m _ j ⟨b+16154,a+6,f⟩ u at next
  obtain ⟨save,pc,_,body⟩ := enter (at_ := 16154) (dest := 14) (delta := -16140)
    small (by decide) (by decide) (by decide) (loaded_cons.mp right).1 next out
  obtain ⟨ne,_,last⟩ := inequality im small w0 w1 body out
  have check := im.test
  rw [← bytes.1] at check
  have l19 := (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp check).2).2).2).1
  obtain ⟨_,fin⟩ := leave (pc := b+19) l19 ⟨by simp, by simp⟩ pc save (by omega) frame last out
  obtain ⟨lres,lret⟩ := loaded_appendCode.mp l16
  obtain ⟨holds,steps,_,r⟩ := fin.asserts (code := results) (by decide) (by decide) lres
    (fun i hi => by have : i < 13 := hi; exact ⟨by simp; omega, by simp; omega⟩) out
  obtain ⟨⟨x,wh,rh⟩,⟨y,wy,ry⟩,_,⟨_,w11,r11⟩,⟨z,wz,rz⟩,_,⟨_,w14,r14⟩,⟨_,w15,r15⟩,_,
    ⟨_,w17,r17⟩,⟨_,w18,r18⟩,⟨_,w19,r19⟩,⟨_,w20,r20⟩,_⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, ResOperand.eval,
    DerefOrImm.eval, Operation.apply] at wh rh wy ry wz rz
  rw [readFp (k := f+8) (by omega), r1] at wh rz
  cases wh; cases rz
  rw [rdAp _ _ _ _ _ (a+12) (by omega)] at wz
  rw [rdAp _ _ _ _ _ (a+9) (by omega)] at wy
  rw [rdAp _ _ _ _ _ (a+9) (by omega), wy, rdAp _ _ _ _ _ (a-3) (by omega), t] at rh
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at rh
  have eq : y = E-T := CairoPrime.add_cancel (z := T) (by rw [rh, CairoPrime.sub_add])
  rw [readFp (k := f-11) (by omega), r0, eq] at ry
  simp [Casm.addr] at ry
  change RunIn m _ steps ⟨b+16169,a+21,f⟩ u at r
  obtain ⟨⟨p,c,g⟩,_,_,⟨v,saved,hv,hsaved,hp,hc,hg⟩,tail⟩ :=
    r.stepAt ⟨by simp, by simp⟩ out (ins := back) (by decide) (loaded_cons.mp lret).1
  rw [readFp (k := f-1) (by omega), ret] at hv
  cases hv
  rw [readFp (k := f-2) (by omega)] at hsaved
  change g = saved.val at hg
  change p = caller.val at hp
  change c = a+21 at hc
  subst p c
  obtain ⟨_, rfl⟩ := tail.stop external
  refine ⟨B,T,E,r0,temp,t,r1,rfl,wz,rfl,?_,ne,ry,saved,hsaved,hg⟩
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, ResOperand.eval]
    at w11 r11 w14 r14 w15 r15 w17 r17 w18 r18 w19 r19 w20 r20
  constructor
  · rw [rdAp _ _ _ _ _ (a+11) (by omega)] at w11
    rw [readFp (k := f+9) (by omega)] at r11
    exact w11.trans r11.symm
  · rw [rdAp _ _ _ _ _ (a+14) (by omega)] at w14
    rw [readFp (k := f+11) (by omega)] at r14
    exact w14.trans r14.symm
  · rw [rdAp _ _ _ _ _ (a+15) (by omega)] at w15
    rw [rdAp _ _ _ _ _ (a-2) (by omega)] at r15
    exact w15.trans r15.symm
  · rw [rdAp _ _ _ _ _ (a+17) (by omega)] at w17
    rw [rdAp _ _ _ _ _ (a-1) (by omega)] at r17
    exact w17.trans r17.symm
  · rw [rdAp _ _ _ _ _ (a+18) (by omega)] at w18
    rw [readFp (k := f+13) (by omega)] at r18
    exact w18.trans r18.symm
  · rw [rdAp _ _ _ _ _ (a+19) (by omega)] at w19
    rw [readFp (k := f+14) (by omega)] at r19
    exact w19.trans r19.symm
  · rw [rdAp _ _ _ _ _ (a+20) (by omega)] at w20
    rw [readFp (k := f+15) (by omega)] at r20
    exact w20.trans r20.symm

/-- Every run through the compiled closing code checks O6. The transaction
range start is the relocated split. The final pointer in the third of eleven
output slots is exactly the endpoint compared to the incoming pointer.
No range, order, hint behaviour or count premise is needed for these checks. -/
theorem exit_sound (im : Image m b) (small : b + 16376 < 2^64)
    (frame : f < 2^64) (input : 11 ≤ f) (room : 3 ≤ a)
    (run : RunIn m (InRange b 16376) n ⟨b+16148,a,f⟩ u) (out : ¬InRange b 16376 u.pc)
    {caller : Felt} (ret : m (f-1) = some caller) (external : ¬InRange b 16376 caller.val) :
    ∃ B T E : Felt, m (f-11) = some B ∧ m (f+5) = some T ∧ m (a-3) = some T ∧
      m (f+8) = some E ∧ u.ap = a+21 ∧ m (u.ap-9) = some E ∧ u.pc = caller.val ∧
      Outputs m a f u.ap ∧ B ≠ E ∧ m B.val = some (E-T) := by
  obtain ⟨B,T,E,x0,x1,x2,x3,x4,x5,x6,outputs,ne,len,_⟩ :=
    exit_frame im small frame input room run out ret external
  exact ⟨B,T,E,x0,x1,x2,x3,x4,x5,x6,outputs,ne,len⟩

end HairyCairoSpec.Trust.OsExit
