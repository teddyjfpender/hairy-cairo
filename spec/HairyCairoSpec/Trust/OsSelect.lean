import HairyCairoSpec.Trust.OsValidate
import HairyCairoSpec.Trust.OsValidateFrame
import HairyCairoSpec.Refine.Field

/-! # Ordered subset selection in the compiled OS

The recursive helper checks a bit for every row it visits. When that bit
is set it also checks both the name and the pointer. The wrapper checks
the final length. Together these instructions imply an order-preserving
injection, with no assumptions about the hint or sorting. The meaning of
the supplied name table remains a separate obligation.
-/

namespace HairyCairoSpec.Trust.OsSelect

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- OS words 1347–1381, including both the recursive helper and its wrapper. -/
def words : List Int :=
  [0x20780017fff7ffd, 4, 0x480a7ffb7fff8000, 0x208b7fff7fff7ffe, 0x40780017fff7fff, 3,
   0x404b800080008000, 0x400380007ff98001, 0x400380007ffa8002, 0x20780017fff8000, 4,
   0x10780017fff7fff, 4, 0x400380007ffb8001, 0x400380007ffc8002, 0x482680017ff98000, 1,
   0x482680017ffa8000, 1, 0x482a80007ffb8000, 0x482a80007ffc8000, 0x482680017ffd8000, -1,
   0x1104800180018000, -23, 0x208b7fff7fff7ffe, 0x480a7ff97fff8000, 0x480a7ffa7fff8000,
   0x480a7ffc7fff8000, 0x480a7ffd7fff8000, 0x480a7ff87fff8000, 0x1104800180018000, -31,
   0x402a7ffc7ffb7fff, 0x208b7fff7fff7ffe]

private abbrev ap (i : Int) : CellRef := ⟨.ap,i⟩
private abbrev fp (i : Int) : CellRef := ⟨.fp,i⟩
private abbrev push (i : Int) : Instr := ⟨.assertEq (ap 0) (.deref (fp i)), true⟩
private abbrev branch (i : Int) : Instr := ⟨.jnz (.imm 4) (fp i), false⟩
private abbrev back : Instr := ⟨.ret, false⟩
private abbrev skipRow : Instr := ⟨.jump (.imm 4) true, false⟩
private abbrev localSpace (i : Int) : Instr := ⟨.addAp (.imm i), false⟩
private abbrev call (i : Int) : Instr := ⟨.call (.imm i) true, false⟩
private def test : List Instr :=
  [⟨.assertEq (fp 0) (.binOp .mul (fp 0) (.deref (fp 0))), false⟩,
   ⟨.assertEq (fp 1) (.doubleDeref (fp (-7)) 0), false⟩,
   ⟨.assertEq (fp 2) (.doubleDeref (fp (-6)) 0), false⟩]
private def compareRow : List Instr :=
  [⟨.assertEq (fp 1) (.doubleDeref (fp (-5)) 0), false⟩,
   ⟨.assertEq (fp 2) (.doubleDeref (fp (-4)) 0), false⟩]
private def advance : List Instr :=
  [⟨.assertEq (ap 0) (.binOp .add (fp (-7)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-6)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-5)) (.deref (fp 0))), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-4)) (.deref (fp 0))), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-3)) (.imm (-1))), true⟩]
private def args : List Instr := [push (-7),push (-6),push (-4),push (-3),push (-8)]
private abbrev check : Instr :=
  ⟨.assertEq (ap (-1)) (.binOp .add (fp (-5)) (.deref (fp (-4)))),false⟩

private theorem bytes : words = wordsOf
    (branch (-3) :: push (-5) :: back :: localSpace 3 :: (test ++
     (branch 0 :: skipRow :: (compareRow ++ (advance ++
     (call (-23) :: back :: (args ++ [call (-31), check, back]))))))) := by decide +kernel

variable {m : Memory} {b k f n s : Nat} {inside : Nat → Prop} {u : Registers}
variable {e p d q old ret : Felt}

/-- Both memory reads are defined and agree. -/
def Paired (m : Memory) (a b : Felt) : Prop := ∃ x, m a.val = some x ∧ m b.val = some x

/-- Every selected slot is bound to a distinct full slot in order. Addresses
are field offsets. No assumption that either vector is disjoint from other memory. -/
def Selection (m : Memory) (e p d q : Felt) (n s : Nat) : Prop :=
  s ≤ n ∧ ∃ idx : Nat → Nat, ∀ j, j < s →
    idx j < n ∧
    Paired m (e + Felt.ofNat' (idx j)) (d + Felt.ofNat' j) ∧
    Paired m (p + Felt.ofNat' (idx j)) (q + Felt.ofNat' j) ∧
    ∀ i, i < j → idx i < idx j

private theorem shift (x : Felt) (i : Nat) : x + Felt.ofNat' (i+1) = x + 1 + Felt.ofNat' i := by
  rw [Nat.add_comm, Felt.ofNat'_add, ← Felt.add_assoc']; rfl

private theorem skipped (h : Selection m (e+1) (p+1) d q n s) :
    Selection m e p d q (n+1) s := by
  obtain ⟨le,idx,h⟩ := h
  refine ⟨by omega,fun j => idx j + 1,fun j hj => ?_⟩
  obtain ⟨lt,hn,hp,ord⟩ := h j hj
  simp only [shift]
  exact ⟨by omega,hn,hp,fun i hi => Nat.succ_lt_succ (ord i hi)⟩

private theorem selected (name : Paired m e d) (ptr : Paired m p q)
    (h : Selection m (e+1) (p+1) (d+1) (q+1) n s) :
    Selection m e p d q (n+1) (s+1) := by
  obtain ⟨le,idx,h⟩ := h
  refine ⟨by omega,fun j => Nat.casesOn j 0 (fun i => idx i + 1),fun j hj => ?_⟩
  cases j with
  | zero =>
    change 0 < n+1 ∧ Paired m (e + Felt.ofNat' 0) (d + Felt.ofNat' 0) ∧ Paired m (p + Felt.ofNat' 0) (q + Felt.ofNat' 0) ∧ _
    simp only [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero]
    exact ⟨Nat.zero_lt_succ _,name,ptr,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j =>
    obtain ⟨lt,hn,hp,ord⟩ := h j (by omega)
    simp only [shift]
    refine ⟨Nat.succ_lt_succ lt,hn,hp,fun i hi => ?_⟩
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ord i (by omega))

/-- All instructions of the selector are within the run region. -/
def Region (inside : Nat → Prop) (b : Nat) : Prop := ∀ j, j < 35 → inside (b+j)

private structure Frame (m : Memory) (f : Nat) (e p d q : Felt) (n : Nat) (old ret : Felt) : Prop where
  names : m f = some e
  ptrs : m (f+1) = some p
  chosen : m (f+2) = some d
  subset : m (f+3) = some q
  count : m (f+4) = some (Felt.ofNat' n)
  save : m (f+5) = some old
  resume : m (f+6) = some ret

private theorem readFp {pc a j : Nat} {i : Int} (h : (f : Int) + i = j) :
    CellRef.read m ⟨pc,a,f⟩ (fp i) = m j := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]; congr 1; simp only [Option.bind_some]; congr 1; omega

private theorem read0 (x : Felt) : (addr x.val 0).bind m = m x.val := by
  rw [addr_eq (by omega)]; simp

private theorem returning {pc a : Nat} (loaded : Loaded m pc back.words)
    (save : m f = some old) (resume : m (f+1) = some ret)
    (run : RunIn m inside k ⟨pc,a,f+2⟩ u) (here : inside pc) (out : ¬inside u.pc) :
    ∃ l, k = l+1 ∧ RunIn m inside l ⟨ret.val,a,old.val⟩ u := by
  obtain ⟨⟨x,y,z⟩, l, rfl, ⟨r,t,hr,ht,hpc,hap,hfp⟩, tail⟩ :=
    run.stepAt here out (ins := back) (by decide) loaded
  rw [readFp (j := f+1) (by omega), resume] at hr
  rw [readFp (j := f) (by omega), save] at ht
  cases hr; cases ht
  change x = ret.val at hpc
  change y = a at hap
  change z = old.val at hfp
  subst x y z
  exact ⟨l,rfl,tail⟩

private theorem invoke {i j a : Nat} {delta : Int}
    (small : b+j < PRIME) (dest : (i : Int) + delta = j) (neg : -10000 < delta ∧ delta < 0)
    (loaded : Loaded m (b+i) (call delta).words) (site : inside (b+i))
    (run : RunIn m inside k ⟨b+i,a,f⟩ u) (out : ¬inside u.pc) :
    m a = some (Felt.ofNat' f) ∧ m (a+1) = some (Felt.ofNat' (b+i+2)) ∧
    ∃ l, k = l+1 ∧ RunIn m inside l ⟨b+j,a+2,a+2⟩ u := by
  obtain ⟨⟨z,x,y⟩,l,rfl,⟨v,hv,sv,t,pc,ha,hf⟩,rest⟩ :=
    run.stepAt site out (ins := call delta) rfl loaded
  have big := two_pow_251_lt_PRIME
  change some (Felt.ofInt delta) = some v at hv
  cases hv
  change z = (b+i+(Felt.ofInt delta).val) % PRIME at pc
  rw [Felt.val_ofInt_of_neg neg.2 (by omega), show b+i+((PRIME : Int)+delta).toNat = b+j+PRIME by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at pc
  change x = a+2 at ha
  change y = a+2 at hf
  rw [pc,ha,hf] at rest
  exact ⟨sv,t,l,rfl,rest⟩

private theorem branchAt {v : Felt} {a i : Nat} {off : Int}
    (valid : (branch off).valid = true) (code : Loaded m (b+i) (branch off).words) (site : inside (b+i)) (small : b+i+4 < PRIME)
    (read : CellRef.read m ⟨b+i,a,f⟩ (fp off) = some v)
    (run : RunIn m inside k ⟨b+i,a,f⟩ u) (out : ¬inside u.pc) :
    ∃ l, k = l+1 ∧ RunIn m inside l ⟨if v = 0 then b+i+2 else b+i+4,a,f⟩ u := by
  obtain ⟨⟨p,x,y⟩,l,rfl,⟨z,hz,zero,pos,ha,hf⟩,tail⟩ :=
    run.stepAt site out (ins := branch off) valid code
  rw [read] at hz
  cases hz
  change x = a at ha
  change y = f at hf
  subst x y
  refine ⟨l,rfl,?_⟩
  split
  · rename_i h
    rw [show p = b+i+2 from zero h] at tail
    exact tail
  · rename_i h
    obtain ⟨w,hw,pc⟩ := pos h
    change some (Felt.ofInt 4) = some w at hw
    cases hw
    change p = (b+i+4) % PRIME at pc
    rw [Nat.mod_eq_of_lt small] at pc
    rw [pc] at tail
    exact tail

private theorem one (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (stack : f+10 < PRIME)
    (frame : Frame m f e p d q n old ret)
    (run : RunIn m inside k ⟨b+4,f+7,f+7⟩ u) (out : ¬inside u.pc) :
    ∃ v l, m (f+7) = some v ∧
      ((v = 0 ∧ k = l+6) ∨ (v = 1 ∧ k = l+7 ∧ Paired m e d ∧ Paired m p q)) ∧
      RunIn m inside l ⟨b+15,f+10,f+7⟩ u := by
  rw [bytes] at code
  obtain ⟨alloc,more⟩ := loaded_cons.mp (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp code).2).2).2
  obtain ⟨block,more⟩ := loaded_appendCode.mp more
  obtain ⟨jump,more⟩ := loaded_cons.mp more
  obtain ⟨skip,more⟩ := loaded_cons.mp more
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨w,hw,hpc,ha,hf⟩,rest⟩ :=
    run.stepAt (region 4 (by decide)) out (ins := localSpace 3) (by decide) alloc
  change some (Felt.ofInt 3) = some w at hw
  cases hw
  change i = b+6 at hpc
  change j = (f+10) % PRIME at ha
  rw [Nat.mod_eq_of_lt stack] at ha
  change h = f+7 at hf
  subst i j h
  obtain ⟨holds,l,rfl,tail⟩ := rest.asserts (code := test) (by decide) (by decide) block
    (fun j hj => by have : j < 3 := hj; exact Nat.add_assoc b 6 j ▸ region (6+j) (by omega)) out
  obtain ⟨⟨v,d0,r0⟩,⟨x,d1,r1⟩,⟨y,d2,r2⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, Bool.false_eq_true, ↓reduceIte, ResOperand.eval,
    DerefOrImm.eval, Operation.apply, read0] at d0 r0 d1 r1 d2 r2
  rw [readFp (j := f+7) (by omega)] at d0
  simp only [readFp (j := f+7) (i := 0) (f := f+7) (by omega),d0, Option.bind_some,
    Option.map_some, Option.some.injEq] at r0
  rw [readFp (j := f+8) (by omega)] at d1
  rw [readFp (j := f+9) (by omega)] at d2
  rw [readFp (j := f) (by omega), frame.names, Option.bind_some] at r1
  rw [readFp (j := f+1) (by omega), frame.ptrs, Option.bind_some] at r2
  change RunIn m inside l ⟨b+9,f+10,f+7⟩ u at tail
  obtain ⟨l,rfl,follow⟩ := branchAt (off := 0) (i := 9) (by decide) jump (region 9 (by decide))
    (by omega) ((readFp (by omega)).trans d0) tail out
  have len : test.length = 3 := rfl
  rcases CairoPrime.idempotent r0.symm with z | z
  · rw [ite_eq_left z] at follow
    obtain ⟨⟨i,j,h⟩,l,rfl,⟨w,hw,hpc,ha,hf⟩,last⟩ :=
      follow.stepAt (region 11 (by decide)) out (ins := skipRow) (by decide) skip
    change some (Felt.ofInt 4) = some w at hw
    cases hw
    change i = (b+15) % PRIME at hpc
    rw [Nat.mod_eq_of_lt (by omega)] at hpc
    change j = f+10 at ha
    change h = f+7 at hf
    subst i j h
    exact ⟨v,l,d0,.inl ⟨z,by omega⟩,last⟩
  · rw [ite_eq_right (show v ≠ 0 by rw [z]; decide)] at follow
    obtain ⟨holds,l,rfl,last⟩ := follow.asserts (code := compareRow) (by decide) (by decide)
      (loaded_appendCode.mp more).1
      (fun j hj => by have : j < 2 := hj; exact Nat.add_assoc b 13 j ▸ region (13+j) (by omega)) out
    obtain ⟨⟨w,d3,r3⟩,⟨t,d4,r4⟩,-⟩ := holds
    simp only [Registers.afterAssert, incApBy, Bool.false_eq_true, ↓reduceIte, ResOperand.eval] at d3 r3 d4 r4
    rw [readFp (j := f+8) (by omega), d1] at d3
    rw [readFp (j := f+9) (by omega), d2] at d4
    cases d3; cases d4
    rw [readFp (j := f+2) (by omega), frame.chosen, Option.bind_some, read0] at r3
    rw [readFp (j := f+3) (by omega), frame.subset, Option.bind_some, read0] at r4
    have : compareRow.length = 2 := rfl
    exact ⟨v,l,d0,.inr ⟨z,by omega,⟨x,r1,r3⟩,⟨y,r2,r4⟩⟩,last⟩

private theorem progress {v : Felt} (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (frame : Frame m f e p d q (n+1) old ret) (bit : m (f+7) = some v)
    (run : RunIn m inside k ⟨b+15,f+10,f+7⟩ u) (out : ¬inside u.pc) :
    Frame m (f+10) (e+1) (p+1) (d+v) (q+v) n (Felt.ofNat' (f+7)) (Felt.ofNat' (b+25)) ∧
      ∃ l, k = l+6 ∧ RunIn m inside l ⟨b,f+17,f+17⟩ u := by
  rw [bytes] at code
  have at6 := (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp code).2).2).2).2
  have at13 := (loaded_cons.mp (loaded_cons.mp (loaded_appendCode.mp at6).2).2).2
  obtain ⟨block,more⟩ := loaded_appendCode.mp (loaded_appendCode.mp at13).2
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := advance) (by decide) (by decide) block
    (fun j hj => by have : j < 8 := hj; exact Nat.add_assoc b 15 j ▸ region (15+j) (by omega)) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨w,d4,r4⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval,
    DerefOrImm.eval, Operation.apply] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4
  rw [readFp (j := f) (by omega), frame.names] at r0
  rw [readFp (j := f+1) (by omega), frame.ptrs] at r1
  rw [readFp (j := f+2) (by omega), frame.chosen, readFp (j := f+7) (by omega), bit] at r2
  rw [readFp (j := f+3) (by omega), frame.subset, readFp (j := f+7) (by omega), bit] at r3
  rw [readFp (j := f+4) (by omega), frame.count] at r4
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at r0 r1 r2 r3 r4
  rw [rdAp _ _ _ _ _ (f+10) (by omega), ← r0] at d0
  rw [rdAp _ _ _ _ _ (f+11) (by omega), ← r1] at d1
  rw [rdAp _ _ _ _ _ (f+12) (by omega), ← r2] at d2
  rw [rdAp _ _ _ _ _ (f+13) (by omega), ← r3] at d3
  rw [rdAp _ _ _ _ _ (f+14) (by omega), ← r4, Felt.ofNat'_add, Felt.add_assoc',
    show Felt.ofNat' 1 + Felt.ofInt (-1) = 0 by decide +kernel, Fin.add_zero] at d4
  change RunIn m inside l ⟨b+23,f+15,f+7⟩ u at tail
  obtain ⟨save,resume,l,rfl,rest⟩ := invoke (i := 23) (j := 0) (delta := -23)
    (by omega) (by decide) (by decide) (loaded_cons.mp more).1 (region 23 (by decide)) tail out
  have : advance.length = 5 := rfl
  exact ⟨⟨d0,d1,d2,d3,d4,save,resume⟩,l,by omega,rest⟩

private theorem endCode (code : Loaded m b words) :
    Loaded m (b+25) back.words ∧ Loaded m (b+26) (wordsOf args) ∧
    Loaded m (b+31) (call (-31)).words ∧ Loaded m (b+33) check.words ∧
    Loaded m (b+34) back.words := by
  rw [bytes] at code
  have at6 := (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp code).2).2).2).2
  have at13 := (loaded_cons.mp (loaded_cons.mp (loaded_appendCode.mp at6).2).2).2
  have at23 := (loaded_appendCode.mp (loaded_appendCode.mp at13).2).2
  obtain ⟨last,more⟩ := loaded_cons.mp (loaded_cons.mp at23).2
  obtain ⟨block,more⟩ := loaded_appendCode.mp more
  obtain ⟨invoke,more⟩ := loaded_cons.mp more
  obtain ⟨compare_,more⟩ := loaded_cons.mp more
  exact ⟨last,block,invoke,compare_,(loaded_cons.mp more).1⟩

private theorem inner (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (stack : f+7+10*n < PRIME) (count : n < PRIME)
    (frame : Frame m f e p d q n old ret)
    (run : RunIn m inside k ⟨b,f+7,f+7⟩ u) (out : ¬inside u.pc) :
    ∃ s l, Selection m e p d q n s ∧ m (f+7+10*n) = some (d + Felt.ofNat' s) ∧
      k = 14*n+3+s+l ∧ RunIn m inside l ⟨ret.val,f+7+10*n+1,old.val⟩ u := by
  have loaded := code
  rw [bytes] at loaded
  obtain ⟨start,more⟩ := loaded_cons.mp loaded
  induction n generalizing f e p d q old ret k with
  | zero =>
    obtain ⟨l,rfl,tail⟩ := branchAt (i := 0) (off := -3) (by decide) start (region 0 (by decide))
      (by omega) ((readFp (by omega)).trans frame.count) run out
    change RunIn m inside l ⟨b+2,f+7,f+7⟩ u at tail
    obtain ⟨⟨i,j,h⟩,l,rfl,⟨⟨x,dx,rx⟩,hp,ha,hf⟩,rest⟩ :=
      tail.stepAt (region 2 (by decide)) out (ins := push (-5)) (by decide) (loaded_cons.mp more).1
    change CellRef.read m _ (fp (-5)) = some x at rx
    rw [readFp (j := f+2) (by omega), frame.chosen] at rx
    cases rx
    rw [rdAp _ _ _ _ _ (f+7) (by omega)] at dx
    change i = b+3 at hp
    change j = f+8 at ha
    change h = f+7 at hf
    subst i j h
    obtain ⟨l,rfl,last⟩ := returning (loaded_cons.mp (loaded_cons.mp more).2).1 frame.save frame.resume
      rest (region 3 (by decide)) out
    refine ⟨0,l,⟨by decide,id,fun i hi => absurd hi (Nat.not_lt_zero _)⟩,?_,by omega,last⟩
    rw [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero]
    exact dx
  | succ n ih =>
    obtain ⟨l,rfl,tail⟩ := branchAt (i := 0) (off := -3) (by decide) start (region 0 (by decide))
      (by omega) ((readFp (by omega)).trans frame.count) run out
    have nz : Felt.ofNat' (n+1) ≠ 0 := by
      intro h
      have eq := congrArg Fin.val h
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt count] at eq
      exact Nat.succ_ne_zero n eq
    rw [ite_eq_right nz] at tail
    obtain ⟨v,l,bit,choice,rest⟩ := one code region small (by omega) frame tail out
    obtain ⟨recur,l,rfl,follow⟩ := progress code region small frame bit rest out
    obtain ⟨s,l,sel,value,cost,last⟩ := ih (f := f+10) (by omega) (by omega) recur follow
    rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+25 < PRIME by omega),
      Nat.mod_eq_of_lt (show f+7 < PRIME by omega)] at last
    obtain ⟨l,rfl,done⟩ := returning (endCode code).1 frame.save frame.resume last (region 25 (by decide)) out
    rw [show f+7+10*(n+1) = f+10+7+10*n by omega]
    rcases choice with ⟨rfl,steps⟩ | ⟨rfl,steps,hn,hp⟩
    · simp only [Fin.add_zero] at sel value
      exact ⟨s,l,skipped sel,value,by omega,done⟩
    · exact ⟨s+1,l,selected hn hp sel,by rw [shift]; exact value,by omega,done⟩

/-- The compiled wrapper requires the final name pointer to encode the
declared number of selected entries. This proves coverage even if the hint
omitted entries or declared more than ten. -/
theorem select (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (stack : f+15+10*n < PRIME) (count : n < PRIME) (size : s < PRIME)
    (all : m f = some (Felt.ofNat' n)) (names : m (f+1) = some e) (ptrs : m (f+2) = some p)
    (num : m (f+3) = some (Felt.ofNat' s)) (chosen : m (f+4) = some d) (subset : m (f+5) = some q)
    (save : m (f+6) = some old) (resume : m (f+7) = some ret)
    (run : RunIn m inside k ⟨b+26,f+8,f+8⟩ u) (out : ¬inside u.pc) :
    Selection m e p d q n s ∧
      ∃ l, k = 14*n+11+s+l ∧ RunIn m inside l ⟨ret.val,f+15+10*n+1,old.val⟩ u := by
  obtain ⟨-,block,invokeCode,checkCode,last⟩ := endCode code
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := args) (by decide) (by decide) block
    (fun j hj => by have : j < 5 := hj; exact Nat.add_assoc b 26 j ▸ region (26+j) (by omega)) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨w,d4,r4⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval,
    push] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4
  rw [readFp (j := f+1) (by omega), names] at r0
  rw [readFp (j := f+2) (by omega), ptrs] at r1
  rw [readFp (j := f+4) (by omega), chosen] at r2
  rw [readFp (j := f+5) (by omega), subset] at r3
  rw [readFp (j := f) (by omega), all] at r4
  cases r0; cases r1; cases r2; cases r3; cases r4
  rw [rdAp _ _ _ _ _ (f+8) (by omega)] at d0
  rw [rdAp _ _ _ _ _ (f+9) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (f+10) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (f+11) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (f+12) (by omega)] at d4
  change RunIn m inside l ⟨b+31,f+13,f+8⟩ u at tail
  obtain ⟨sv,r,l,rfl,rest⟩ := invoke (i := 31) (j := 0) (delta := -31)
    (by omega) (by decide) (by decide) invokeCode (region 31 (by decide)) tail out
  obtain ⟨c,l,sel,value,cost,more⟩ := inner (f := f+8) (e := e) (p := p) (d := d) (q := q)
    code region small stack count ⟨d0,d1,d2,d3,d4,sv,r⟩ rest out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+31+2 < PRIME by omega),
    Nat.mod_eq_of_lt (show f+8 < PRIME by omega)] at more
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨⟨v,dv,rv⟩,hp,ha,hf⟩,done⟩ :=
    more.stepAt (region 33 (by decide)) out (ins := check) (by decide) checkCode
  rw [rdAp _ _ _ _ _ (f+15+10*n) (by omega), value] at dv
  cases dv
  simp only [ResOperand.eval, DerefOrImm.eval, Operation.apply] at rv
  rw [readFp (j := f+3) (by omega), num, readFp (j := f+4) (by omega), chosen,
    Option.bind_some, Option.map_some, Option.some.injEq] at rv
  have comm : d + Felt.ofNat' c = Felt.ofNat' c + d := by grind
  rw [comm] at rv
  have bound := sel.1
  have eq := congrArg Fin.val (CairoPrime.add_cancel rv)
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt (by omega)] at eq
  subst c
  change i = b+34 at hp
  change j = f+15+10*n+1 at ha
  change h = f+8 at hf
  subst i j h
  obtain ⟨l,rfl,follow⟩ := returning last save resume done (region 34 (by decide)) out
  have : args.length = 5 := rfl
  exact ⟨sel,l,by omega,follow⟩

/-! ## The update path shared by Cairo 0 and Cairo 1 -/

/-- Words 1501–1511, immediately before `OsValidate.updateWords`. -/
def prefixWords : List Int :=
  [0x40780017fff7fff, 1, 0x480680017fff8000, 10, 0x480280007ff98000,
   0x480a80007fff8000, 0x480a7ffb7fff8000, 0x480a7ffc7fff8000, 0x480a7ffd7fff8000,
   0x1104800180018000, -137]

private def setup : List Instr :=
  [⟨.assertEq (ap 0) (.imm 10), true⟩,
   ⟨.assertEq (ap 0) (.doubleDeref (fp (-7)) 0), true⟩,
   push 0, push (-5), push (-4), push (-3)]

private theorem prefixBytes :
    prefixWords = wordsOf (localSpace 1 :: (setup ++ [call (-137)])) := by decide +kernel

variable {rc params w : Felt} {a : Nat}

/-- At entry to the validation suffix, the proposed new vector includes
every returned builtin in its declared order. The update candidate is
derived from the execution, with no need to trust the update hint. -/
theorem update_prefix (code : Loaded m (b+1347) words) (header : Loaded m (b+1501) prefixWords)
    (region : ∀ j, 1347 ≤ j → j < 1529 → inside (b+j))
    (small : b+1547 < PRIME) (stack : f+124 < PRIME) (size : s < PRIME)
    (frame : OsValidateFrame.Subset m f rc params p s d a) (names : m params.val = some e)
    (run : RunIn m inside k ⟨b+1501,f+8,f+8⟩ u) (out : ¬inside u.pc) :
    ∃ y l, m (f+8) = some y ∧ Selection m e y d (Felt.ofNat' a) 10 s ∧
      k = 159+s+l ∧ RunIn m inside l ⟨b+1512,f+125,f+8⟩ u := by
  rw [prefixBytes] at header
  obtain ⟨alloc,more⟩ := loaded_cons.mp header
  obtain ⟨block,more⟩ := loaded_appendCode.mp more
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨v,hv,hpc,ha,hf⟩,rest⟩ :=
    run.stepAt (region 1501 (by decide) (by decide)) out (ins := localSpace 1) (by decide) alloc
  change some (Felt.ofInt 1) = some v at hv
  cases hv
  change i = b+1503 at hpc
  change j = (f+9) % PRIME at ha
  rw [Nat.mod_eq_of_lt (by omega)] at ha
  change h = f+8 at hf
  subst i j h
  obtain ⟨holds,l,rfl,tail⟩ := rest.asserts (code := setup) (by decide) (by decide) block
    (fun j hj => by have : j < 7 := hj; exact Nat.add_assoc b 1503 j ▸ region (1503+j) (by omega) (by omega)) out
  obtain ⟨⟨x,d0,r0⟩,⟨z,d1,r1⟩,⟨y,d2,r2⟩,⟨t,d3,r3⟩,⟨v,d4,r4⟩,⟨r,d5,r5⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval,
    push,read0] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4 d5 r5
  rw [readFp (j := f+1) (by omega), frame.table, Option.bind_some, names] at r1
  rw [readFp (j := f+8) (by omega)] at r2
  rw [readFp (j := f+3) (by omega), frame.count] at r3
  rw [readFp (j := f+4) (by omega), frame.names] at r4
  rw [readFp (j := f+5) (by omega), frame.returned] at r5
  cases r0; cases r1; cases r3; cases r4; cases r5
  rw [rdAp _ _ _ _ _ (f+9) (by omega)] at d0
  rw [rdAp _ _ _ _ _ (f+10) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (f+11) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (f+12) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (f+13) (by omega)] at d4
  rw [rdAp _ _ _ _ _ (f+14) (by omega)] at d5
  change RunIn m inside l ⟨b+1510,f+15,f+8⟩ u at tail
  obtain ⟨sv,resume,l,rfl,next⟩ := invoke (b := b+1347) (i := 163) (j := 26) (delta := -137)
    (by omega) (by decide) (by decide) (loaded_cons.mp more).1 (region 1510 (by decide) (by decide)) tail out
  obtain ⟨sel,l,cost,last⟩ := select (f := f+9) (n := 10) code
    (fun j hj => Nat.add_assoc b 1347 j ▸ region (1347+j) (by omega) (by omega))
    small stack (by decide) size d0 d1 d2 d3 d4 d5 sv resume next out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+1347+163+2 < PRIME by omega),
    Nat.mod_eq_of_lt (show f+8 < PRIME by omega)] at last
  have : setup.length = 6 := rfl
  exact ⟨y,l,r2,sel,by omega,last⟩

/-- A complete compiled update. The same vector that contains the returned
subset is validated in all ten rows and returned to the caller. The other
selectable rows may advance. Instance widths and the meaning of names
still depend on the parameter table supplied by the caller. -/
theorem update (code : Loaded m (b+1347) words) (validator : Loaded m (b+1382) OsValidate.words)
    (body : Loaded m (b+1501) (prefixWords ++ OsValidate.updateWords))
    (region : ∀ j, 1347 ≤ j → j < 1529 → inside (b+j))
    (small : b+1547 < PRIME) (stack : f+282 < PRIME) (size : s < PRIME)
    (frame : OsValidateFrame.Subset m f rc params p s d a) (names : m params.val = some e)
    (sizes : m (params.val+1) = some w)
    (save : m (f+6) = some old) (resume : m (f+7) = some ret)
    (run : RunIn m inside k ⟨b+1501,f+8,f+8⟩ u) (out : ¬inside u.pc) :
    ∃ y l, Selection m e y d (Felt.ofNat' a) 10 s ∧ OsValidate.Rows m rc p y w 10 ∧
      m (f+286) = some (rc+10) ∧ m (f+287) = some y ∧ k = 347+s+l ∧
      RunIn m inside l ⟨ret.val,f+288,old.val⟩ u := by
  obtain ⟨header,suffix⟩ := Loaded.append.mp body
  obtain ⟨y,l,candidate,sel,cost,more⟩ :=
    update_prefix code header region small (by omega) size frame names run out
  obtain ⟨rows,start,result,l,rfl,last⟩ :=
    OsValidate.update (a := f+125) validator suffix
      (fun j hj => Nat.add_assoc b 1382 j ▸ region (1382+j) (by omega) (by omega))
      (fun j lo hi => Nat.add_assoc b 1382 j ▸ region (1382+j) (by omega) (by omega))
      (by omega) stack (by omega) frame.start frame.table frame.previous candidate sizes save resume more out
  exact ⟨y,l,sel,rows,start,result,by omega,last⟩

/-! ## Input selection on the Cairo 1 path -/

/-- The input selector, words 2404–2419. -/
def inputWords : List Int :=
  [0x1104800180018000, -2404, 0x484680017ffb8000, 10, 0x482480017fff8000, 12,
   0x480a7ff97fff8000, 0x480a7ffa7fff8000, 0x480a7ffc7fff8000, 0x48307ffc7ff98000,
   0x480a7ffb7fff8000, 0x1104800180018000, -1068, 0x402a7ffc7ffd7fff,
   0x40b7ffd7fff7fff, 0x208b7fff7fff7ffe]

private def inputArgs : List Instr :=
  [⟨.assertEq (ap 0) (.binOp .mul (fp (-5)) (.imm 10)),true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (ap (-1)) (.imm 12)),true⟩,
   push (-7), push (-6), push (-4),
   ⟨.assertEq (ap 0) (.binOp .add (ap (-7)) (.deref (ap (-4)))),true⟩,
   push (-5)]

private abbrev checkInput : Instr :=
  ⟨.assertEq (ap (-1)) (.binOp .add (fp (-3)) (.deref (fp (-4)))),false⟩
private abbrev skipInputs : Instr := ⟨.addAp (.deref (fp (-3))),false⟩

private theorem inputBytes :
    inputWords = wordsOf (call (-2404) :: (inputArgs ++ [call (-1068),checkInput,skipInputs,back])) := by
  decide +kernel

private theorem inputSlots (h : AssertsHold m inputArgs ⟨b+2406,f+9,f+7⟩)
    (snapshot : m (f+7) = some (Felt.ofNat' (f+7))) (names : m f = some e)
    (ptrs : m (f+1) = some p) (ten : m (f+2) = some (Felt.ofNat' 10)) (chosen : m (f+3) = some d) :
    m (f+11) = some e ∧ m (f+12) = some p ∧ m (f+13) = some d ∧
    m (f+14) = some (Felt.ofNat' (f+119)) ∧ m (f+15) = some (Felt.ofNat' 10) := by
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨w,d4,r4⟩,⟨v,d5,r5⟩,⟨u,d6,r6⟩,-⟩ := h
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push, Operation.apply,
    DerefOrImm.eval] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4 d5 r5 d6 r6
  rw [readFp (j := f+2) (by omega), ten, Option.bind_some, Option.map_some, Option.some.injEq] at r0
  rw [rdAp _ _ _ _ _ (f+9) (by omega), ← r0] at d0
  rw [rdAp _ _ _ _ _ (f+9) (by omega), d0, Option.bind_some, Option.map_some, Option.some.injEq] at r1
  rw [rdAp _ _ _ _ _ (f+10) (by omega), ← r1] at d1
  rw [readFp (j := f) (by omega), names] at r2
  rw [readFp (j := f+1) (by omega), ptrs] at r3
  rw [readFp (j := f+3) (by omega), chosen] at r4
  rw [readFp (j := f+2) (by omega), ten] at r6
  cases r2; cases r3; cases r4; cases r6
  rw [rdAp _ _ _ _ _ (f+7) (by omega), snapshot, rdAp _ _ _ _ _ (f+10) (by omega), d1,
    Option.bind_some, Option.map_some, Option.some.injEq,
    show Felt.ofNat' 10 * Felt.ofInt 10 + Felt.ofInt 12 = Felt.ofNat' 112 by decide,
    ← Felt.ofNat'_add] at r5
  rw [rdAp _ _ _ _ _ (f+11) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (f+12) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (f+13) (by omega)] at d4
  rw [rdAp _ _ _ _ _ (f+14) (by omega), ← r5] at d5
  rw [rdAp _ _ _ _ _ (f+15) (by omega)] at d6
  exact ⟨d2,d3,d4,d5,d6⟩

/-- The input wrapper computes the address of its return slots via an actual
call to `get_fp_and_pc`, enforces the selected count and advances AP over
exactly the selected cells. The ten-row case is the OS call at 6911. -/
theorem input (code : Loaded m (b+1347) words) (wrapper : Loaded m (b+2404) inputWords)
    (helper : Loaded m b OsValidateFrame.apWords)
    (region : ∀ j, j < 2420 → inside (b+j)) (small : b+2420 < PRIME)
    (stack : f+129 < PRIME) (size : s < PRIME)
    (names : m f = some e) (ptrs : m (f+1) = some p) (ten : m (f+2) = some (Felt.ofNat' 10))
    (chosen : m (f+3) = some d) (num : m (f+4) = some (Felt.ofNat' s))
    (save : m (f+5) = some old) (resume : m (f+6) = some ret)
    (run : RunIn m inside k ⟨b+2404,f+7,f+7⟩ u) (out : ¬inside u.pc) :
    Selection m e p d (Felt.ofNat' (f+119)) 10 s ∧
      ∃ l, k = 156+s+l ∧ RunIn m inside l ⟨ret.val,f+119+s,old.val⟩ u := by
  rw [inputBytes] at wrapper
  obtain ⟨first,more⟩ := loaded_cons.mp wrapper
  obtain ⟨block,more⟩ := loaded_appendCode.mp more
  obtain ⟨start,more⟩ := loaded_cons.mp more
  obtain ⟨testCode,more⟩ := loaded_cons.mp more
  obtain ⟨move,more⟩ := loaded_cons.mp more
  obtain ⟨snap,addr,l,rfl,tail⟩ := invoke (i := 2404) (j := 0) (delta := -2404)
    (by omega) (by decide) (by decide) first (region 2404 (by decide)) run out
  rw [show OsValidateFrame.apWords = back.words ++ OsValidateFrame.apWords.drop 1 by decide +kernel] at helper
  obtain ⟨l,rfl,rest⟩ := returning (Loaded.append.mp helper).1 snap addr tail (region 0 (by decide)) out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+2404+2 < PRIME by omega),
    Nat.mod_eq_of_lt (show f+7 < PRIME by omega)] at rest
  obtain ⟨holds,l,rfl,next⟩ := rest.asserts (code := inputArgs) (by decide) (by decide) block
    (fun j hj => by have : j < 9 := hj; exact Nat.add_assoc b 2406 j ▸ region (2406+j) (by omega)) out
  obtain ⟨d0,d1,d2,d3,d4⟩ := inputSlots (b := b) holds snap names ptrs ten chosen
  change RunIn m inside l ⟨b+2415,f+16,f+7⟩ u at next
  obtain ⟨sv,r,l,rfl,enter⟩ := invoke (i := 2415) (j := 1347) (delta := -1068)
    (by omega) (by decide) (by decide) start (region 2415 (by decide)) next out
  obtain ⟨c,l,sel,value,cost,follow⟩ := inner (f := f+11) (e := e) (p := p) (d := d)
    (q := Felt.ofNat' (f+119)) (n := 10) code
    (fun j hj => Nat.add_assoc b 1347 j ▸ region (1347+j) (by omega)) (by omega)
    (by omega) (by decide) ⟨d0,d1,d2,d3,d4,sv,r⟩ enter out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+2415+2 < PRIME by omega),
    Nat.mod_eq_of_lt (show f+7 < PRIME by omega)] at follow
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨⟨v,dv,rv⟩,hp,ha,hf⟩,done⟩ :=
    follow.stepAt (region 2417 (by decide)) out (ins := checkInput) (by decide) testCode
  rw [rdAp _ _ _ _ _ (f+118) (by omega), value] at dv
  cases dv
  simp only [ResOperand.eval, DerefOrImm.eval, Operation.apply] at rv
  rw [readFp (j := f+4) (by omega), num, readFp (j := f+3) (by omega), chosen,
    Option.bind_some, Option.map_some, Option.some.injEq] at rv
  have comm : d + Felt.ofNat' c = Felt.ofNat' c + d := by grind
  rw [comm] at rv
  have bound := sel.1
  have eq := congrArg Fin.val (CairoPrime.add_cancel rv)
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt (by omega)] at eq
  subst c
  change i = b+2418 at hp
  change j = f+119 at ha
  change h = f+7 at hf
  subst i j h
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨v,hv,hp,ha,hf⟩,last⟩ :=
    done.stepAt (region 2418 (by decide)) out (ins := skipInputs) (by decide) move
  change CellRef.read m _ (fp (-3)) = some v at hv
  rw [readFp (j := f+4) (by omega), num] at hv
  cases hv
  change i = b+2419 at hp
  change j = (f+119+(Felt.ofNat' s).val) % PRIME at ha
  rw [Felt.val_ofNat',Nat.mod_eq_of_lt size,Nat.mod_eq_of_lt (by omega)] at ha
  change h = f+7 at hf
  subst i j h
  obtain ⟨l,rfl,result⟩ := returning (loaded_cons.mp more).1 save resume last (region 2419 (by decide)) out
  have : inputArgs.length = 7 := rfl
  exact ⟨sel,l,by omega,result⟩

/-- The argument setup and call at 6905–6912. -/
def siteWords : List Int :=
  [0x48028000800a8000, 0x480a80097fff8000, 0x480680017fff8000, 10,
   0x480a800f7fff8000, 0x480a800e7fff8000, 0x1104800180018000, -4507]

private def siteArgs : List Instr :=
  [⟨.assertEq (ap 0) (.doubleDeref (fp 10) 0), true⟩, push 9,
   ⟨.assertEq (ap 0) (.imm 10), true⟩, push 15, push 14]

/-- From the OS frame before input selection to the exact state required by
`OsValidateFrame.entry`. The same frame slots supply the old vector, names,
count and parameter table used on the return path. -/
theorem input_site (code : Loaded m (b+1347) words) (wrapper : Loaded m (b+2404) inputWords)
    (helper : Loaded m b OsValidateFrame.apWords) (site : Loaded m (b+6905) siteWords)
    (region : ∀ j, j < 6913 → inside (b+j)) (small : b+6913 < PRIME)
    (stack : a+129 < PRIME) (frame : f < PRIME) (size : s < PRIME)
    (ptrs : m (f+9) = some p) (table : m (f+10) = some params) (names : m params.val = some e)
    (num : m (f+14) = some (Felt.ofNat' s)) (chosen : m (f+15) = some d)
    (run : RunIn m inside k ⟨b+6905,a,f⟩ u) (out : ¬inside u.pc) :
    Selection m e p d (Felt.ofNat' (a+119)) 10 s ∧
      ∃ l, k = 162+s+l ∧ RunIn m inside l ⟨b+6913,a+119+s,f⟩ u := by
  rw [show siteWords = wordsOf (siteArgs ++ [call (-4507)]) by decide +kernel] at site
  obtain ⟨block,more⟩ := loaded_appendCode.mp site
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := siteArgs) (by decide) (by decide) block
    (fun j hj => by have : j < 6 := hj; exact Nat.add_assoc b 6905 j ▸ region (6905+j) (by omega)) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨w,d4,r4⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push, read0]
    at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4
  rw [readFp (j := f+10) (by omega), table, Option.bind_some, names] at r0
  rw [readFp (j := f+9) (by omega), ptrs] at r1
  rw [readFp (j := f+15) (by omega), chosen] at r3
  rw [readFp (j := f+14) (by omega), num] at r4
  cases r0; cases r1; cases r2; cases r3; cases r4
  rw [rdAp _ _ _ _ _ a (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+1) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+2) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (a+3) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at d4
  change RunIn m inside l ⟨b+6911,a+5,f⟩ u at tail
  obtain ⟨sv,r,l,rfl,next⟩ := invoke (i := 6911) (j := 2404) (delta := -4507)
    (by omega) (by decide) (by decide) (loaded_cons.mp more).1 (region 6911 (by decide)) tail out
  obtain ⟨sel,l,cost,last⟩ := input code wrapper helper (fun j hj => region j (by omega))
    (by omega) stack size d0 d1 d2 d3 d4 sv r next out
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (show b+6911+2 < PRIME by omega),
    Nat.mod_eq_of_lt frame] at last
  have : siteArgs.length = 5 := rfl
  exact ⟨sel,l,by omega,last⟩

end HairyCairoSpec.Trust.OsSelect
