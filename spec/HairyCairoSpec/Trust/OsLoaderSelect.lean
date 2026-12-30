import HairyCairoSpec.Refine.Env
import HairyCairoSpec.Trust.OsLoaderTables

/-! # Direct-task builtin selection in the deployed outer loader

The loader has a six-argument selector with a previous-pointer vector.
An omitted row checks that its pointer is unchanged. In the full eleven-row
case each task slot agrees with the corresponding loader slot. The wrappers
check the actual count on both paths. The identity of the calling frames
and the link between the input and return cuts remain explicit. -/

namespace HairyCairoSpec.Trust.OsLoaderSelect

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsSelect

/-- Outer loader words 12–40, including both branches and the recursive call. -/
def words : List Int :=
  [0x20780017fff7ffd, 4, 0x480a7ffb7fff8000, 0x208b7fff7fff7ffe, 0x40780017fff7fff, 3,
   0x404b800080008000, 0x400380007ff88001, 0x400380007ff98002, 0x20780017fff8000, 5,
   0x400380007ffa8002, 0x10780017fff7fff, 4, 0x400380007ffb8001, 0x400380007ffc8002,
   0x482680017ff88000, 1, 0x482680017ff98000, 1, 0x482680017ffa8000, 1,
   0x482a80007ffb8000, 0x482a80007ffc8000, 0x482680017ffd8000, -1,
   0x1104800180018000, -26, 0x208b7fff7fff7ffe]

private abbrev ap (i : Int) : CellRef := ⟨.ap,i⟩
private abbrev fp (i : Int) : CellRef := ⟨.fp,i⟩
private abbrev push (i : Int) : Instr := ⟨.assertEq (ap 0) (.deref (fp i)), true⟩
private abbrev branch (i : Int) (δ : Nat) : Instr := ⟨.jnz (.imm δ) (fp i), false⟩
private abbrev back : Instr := ⟨.ret, false⟩
private abbrev skipRow : Instr := ⟨.jump (.imm 4) true, false⟩
private abbrev localSpace (i : Int) : Instr := ⟨.addAp (.imm i), false⟩
private abbrev call (i : Int) : Instr := ⟨.call (.imm i) true, false⟩
private def test : List Instr :=
  [⟨.assertEq (fp 0) (.binOp .mul (fp 0) (.deref (fp 0))), false⟩,
   ⟨.assertEq (fp 1) (.doubleDeref (fp (-8)) 0), false⟩,
   ⟨.assertEq (fp 2) (.doubleDeref (fp (-7)) 0), false⟩]
private abbrev omitted : Instr := ⟨.assertEq (fp 2) (.doubleDeref (fp (-6)) 0), false⟩
private def compareRow : List Instr :=
  [⟨.assertEq (fp 1) (.doubleDeref (fp (-5)) 0), false⟩,
   ⟨.assertEq (fp 2) (.doubleDeref (fp (-4)) 0), false⟩]
private def advance : List Instr :=
  [⟨.assertEq (ap 0) (.binOp .add (fp (-8)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-7)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-6)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-5)) (.deref (fp 0))), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-4)) (.deref (fp 0))), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-3)) (.imm (-1))), true⟩]

private theorem bytes : words = wordsOf
    (branch (-3) 4 :: push (-5) :: back :: localSpace 3 :: (test ++
     (branch 0 5 :: omitted :: skipRow :: (compareRow ++ (advance ++
     [call (-26), back]))))) := by decide +kernel

variable {m : Memory} {b k f n s : Nat} {inside : Nat → Prop} {u : Registers}
variable {e p prev d q old ret : Felt}

/-- Each row either preserves the previous pointer or supplies a selected pair.
The five vectors are names, full pointers, previous pointers, chosen names and chosen pointers. -/
inductive Choices (m : Memory) : Felt → Felt → Felt → Felt → Felt → Nat → Nat → Prop
  /-- No full rows remain. -/
  | done {e p prev d q : Felt} : Choices m e p prev d q 0 0
  /-- The omitted pointer has not advanced. -/
  | skip {e p prev d q : Felt} {n s : Nat} (unchanged : Paired m p prev)
      (tail : Choices m (e+1) (p+1) (prev+1) d q n s) : Choices m e p prev d q (n+1) s
  /-- The selected name and pointer agree in both arrays. -/
  | take {e p prev d q : Felt} {n s : Nat} (name : Paired m e d) (ptr : Paired m p q)
      (tail : Choices m (e+1) (p+1) (prev+1) (d+1) (q+1) n s) :
      Choices m e p prev d q (n+1) (s+1)

/-- Each selected row consumes one full row. -/
theorem Choices.le (h : Choices m e p prev d q n s) : s ≤ n := by
  induction h <;> omega

private theorem shift (x : Felt) (i : Nat) : x + Felt.ofNat' (i+1) = x + 1 + Felt.ofNat' i := by
  rw [Nat.add_comm, Felt.ofNat'_add, ← Felt.add_assoc']; rfl

/-- A program with all eleven names uses all eleven pointers in their original order. -/
theorem Choices.full (h : Choices m e p prev d q n s) (all : s = n) :
    ∀ i, i < n → Paired m (e + Felt.ofNat' i) (d + Felt.ofNat' i) ∧
                   Paired m (p + Felt.ofNat' i) (q + Felt.ofNat' i) := by
  induction h with
  | done => simp
  | skip _ tail _ => have := tail.le; omega
  | take name ptr _ ih =>
    intro i lt
    cases i with
    | zero =>
      simp only [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero]
      exact ⟨name, ptr⟩
    | succ i =>
      simp only [shift]
      exact ih (by omega) i (by omega)

/-- If no selected name is equal to the given name, the full pointer equals the previous one. -/
theorem Choices.absent (h : Choices m e p prev d q n s) {i : Nat} (lt : i < n)
    (missing : ∀ j, j < s → m (e + Felt.ofNat' i).val ≠ m (d + Felt.ofNat' j).val) :
    Paired m (p + Felt.ofNat' i) (prev + Felt.ofNat' i) := by
  induction h generalizing i with
  | done => omega
  | skip same _ ih =>
    cases i with
    | zero =>
      simp only [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero]
      exact same
    | succ i =>
      simp only [shift] at missing ⊢
      exact ih (by omega) missing
  | take name _ _ ih =>
    cases i with
    | zero =>
      obtain ⟨_,a,b⟩ := name
      apply False.elim (missing 0 (Nat.zero_lt_succ _) ?_)
      simp only [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero, a, b]
    | succ i =>
      simp only [shift]
      apply ih (by omega)
      intro j hj
      simpa only [shift] using missing (j+1) (Nat.succ_lt_succ hj)

/-- All instructions of the selector lie in the run region. -/
def Region (inside : Nat → Prop) (b : Nat) : Prop := ∀ j, j < 29 → inside (b+j)

/-- The six arguments and the call's two saved cells, starting at FP − 8. -/
structure Frame (m : Memory) (f : Nat) (e p prev d q : Felt) (n : Nat) (old ret : Felt) : Prop where
  /-- Full name vector. -/
  names : m f = some e
  /-- Full pointer vector. -/
  ptrs : m (f+1) = some p
  /-- Pointer vector used for omitted rows. -/
  previous : m (f+2) = some prev
  /-- Selected name vector. -/
  chosen : m (f+3) = some d
  /-- Selected pointer vector. -/
  subset : m (f+4) = some q
  /-- Number of full rows. -/
  count : m (f+5) = some (Felt.ofNat' n)
  /-- Saved caller frame. -/
  save : m (f+6) = some old
  /-- Return address. -/
  resume : m (f+7) = some ret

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

private theorem branchAt {v : Felt} {a i : Nat} {off : Int} {δ : Nat}
    (valid : (branch off δ).valid = true) (code : Loaded m (b+i) (branch off δ).words) (site : inside (b+i)) (small : b+i+δ < PRIME)
    (read : CellRef.read m ⟨b+i,a,f⟩ (fp off) = some v)
    (run : RunIn m inside k ⟨b+i,a,f⟩ u) (out : ¬inside u.pc) :
    ∃ l, k = l+1 ∧ RunIn m inside l ⟨if v = 0 then b+i+2 else b+i+δ,a,f⟩ u := by
  obtain ⟨⟨p,x,y⟩,l,rfl,⟨z,hz,zero,pos,ha,hf⟩,tail⟩ :=
    run.stepAt site out (ins := branch off δ) valid code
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
    change some (Felt.ofInt (δ : Int)) = some w at hw
    cases hw
    change p = (b+i+(Felt.ofInt (δ : Int)).val) % PRIME at pc
    rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (show δ < PRIME by omega), Nat.mod_eq_of_lt small] at pc
    rw [pc] at tail
    exact tail

private theorem one (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (stack : f+11 < PRIME)
    (frame : Frame m f e p prev d q n old ret)
    (run : RunIn m inside k ⟨b+4,f+8,f+8⟩ u) (out : ¬inside u.pc) :
    ∃ v l, m (f+8) = some v ∧
      ((v = 0 ∧ k = l+7 ∧ Paired m p prev) ∨ (v = 1 ∧ k = l+7 ∧ Paired m e d ∧ Paired m p q)) ∧
      RunIn m inside l ⟨b+16,f+11,f+8⟩ u := by
  rw [bytes] at code
  obtain ⟨alloc,more⟩ := loaded_cons.mp (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp code).2).2).2
  obtain ⟨block,more⟩ := loaded_appendCode.mp more
  obtain ⟨jump,more⟩ := loaded_cons.mp more
  obtain ⟨samePtr,more⟩ := loaded_cons.mp more
  obtain ⟨skip,more⟩ := loaded_cons.mp more
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨w,hw,hpc,ha,hf⟩,rest⟩ :=
    run.stepAt (region 4 (by decide)) out (ins := localSpace 3) (by decide) alloc
  change some (Felt.ofInt 3) = some w at hw
  cases hw
  change i = b+6 at hpc
  change j = (f+11) % PRIME at ha
  rw [Nat.mod_eq_of_lt stack] at ha
  change h = f+8 at hf
  subst i j h
  obtain ⟨holds,l,rfl,tail⟩ := rest.asserts (code := test) (by decide) (by decide) block
    (fun j hj => by have : j < 3 := hj; exact Nat.add_assoc b 6 j ▸ region (6+j) (by omega)) out
  obtain ⟨⟨v,d0,r0⟩,⟨x,d1,r1⟩,⟨y,d2,r2⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, Bool.false_eq_true, ↓reduceIte, ResOperand.eval,
    DerefOrImm.eval, Operation.apply, read0] at d0 r0 d1 r1 d2 r2
  rw [readFp (j := f+8) (by omega)] at d0
  simp only [readFp (j := f+8) (i := 0) (f := f+8) (by omega),d0, Option.bind_some,
    Option.map_some, Option.some.injEq] at r0
  rw [readFp (j := f+9) (by omega)] at d1
  rw [readFp (j := f+10) (by omega)] at d2
  rw [readFp (j := f) (by omega), frame.names, Option.bind_some] at r1
  rw [readFp (j := f+1) (by omega), frame.ptrs, Option.bind_some] at r2
  change RunIn m inside l ⟨b+9,f+11,f+8⟩ u at tail
  obtain ⟨l,rfl,follow⟩ := branchAt (δ := 5) (off := 0) (i := 9) (by decide) jump (region 9 (by decide))
    (by omega) ((readFp (by omega)).trans d0) tail out
  have len : test.length = 3 := rfl
  rcases CairoPrime.idempotent r0.symm with z | z
  · rw [ite_eq_left z] at follow
    obtain ⟨⟨i,j,h⟩,l,rfl,⟨⟨w,dw,rw'⟩,hp,ha,hf⟩,next⟩ :=
      follow.stepAt (region 11 (by decide)) out (ins := omitted) (by decide) samePtr
    rw [readFp (j := f+10) (by omega), d2] at dw
    cases dw
    simp only [ResOperand.eval, read0] at rw'
    rw [readFp (j := f+2) (by omega), frame.previous, Option.bind_some] at rw'
    change i = b+12 at hp
    change j = f+11 at ha
    change h = f+8 at hf
    subst i j h
    obtain ⟨⟨i,j,h⟩,l,rfl,⟨w,hw,hpc,ha,hf⟩,last⟩ :=
      next.stepAt (region 12 (by decide)) out (ins := skipRow) (by decide) skip
    change some (Felt.ofInt 4) = some w at hw
    cases hw
    change i = (b+16) % PRIME at hpc
    rw [Nat.mod_eq_of_lt (by omega)] at hpc
    change j = f+11 at ha
    change h = f+8 at hf
    subst i j h
    exact ⟨v,l,d0,.inl ⟨z,by omega,⟨y,r2,rw'⟩⟩,last⟩
  · rw [ite_eq_right (show v ≠ 0 by rw [z]; decide)] at follow
    obtain ⟨holds,l,rfl,last⟩ := follow.asserts (code := compareRow) (by decide) (by decide)
      (loaded_appendCode.mp more).1
      (fun j hj => by have : j < 2 := hj; exact Nat.add_assoc b 14 j ▸ region (14+j) (by omega)) out
    obtain ⟨⟨w,d3,r3⟩,⟨t,d4,r4⟩,-⟩ := holds
    simp only [Registers.afterAssert, incApBy, Bool.false_eq_true, ↓reduceIte, ResOperand.eval] at d3 r3 d4 r4
    rw [readFp (j := f+9) (by omega), d1] at d3
    rw [readFp (j := f+10) (by omega), d2] at d4
    cases d3; cases d4
    rw [readFp (j := f+3) (by omega), frame.chosen, Option.bind_some, read0] at r3
    rw [readFp (j := f+4) (by omega), frame.subset, Option.bind_some, read0] at r4
    have : compareRow.length = 2 := rfl
    exact ⟨v,l,d0,.inr ⟨z,by omega,⟨x,r1,r3⟩,⟨y,r2,r4⟩⟩,last⟩


private theorem tailCode (code : Loaded m b words) :
    Loaded m (b+16) (wordsOf advance) ∧ Loaded m (b+26) (call (-26)).words ∧
    Loaded m (b+28) back.words := by
  rw [bytes] at code
  have at6 := (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp code).2).2).2).2
  have at14 := (loaded_cons.mp (loaded_cons.mp (loaded_cons.mp (loaded_appendCode.mp at6).2).2).2).2
  obtain ⟨block,more⟩ := loaded_appendCode.mp (loaded_appendCode.mp at14).2
  obtain ⟨jump,last⟩ := loaded_cons.mp more
  exact ⟨block,jump,(loaded_cons.mp last).1⟩

private theorem progress {v : Felt} (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (frame : Frame m f e p prev d q (n+1) old ret) (bit : m (f+8) = some v)
    (run : RunIn m inside k ⟨b+16,f+11,f+8⟩ u) (out : ¬inside u.pc) :
    Frame m (f+11) (e+1) (p+1) (prev+1) (d+v) (q+v) n (Felt.ofNat' (f+8)) (Felt.ofNat' (b+28)) ∧
      ∃ l, k = l+7 ∧ RunIn m inside l ⟨b,f+19,f+19⟩ u := by
  obtain ⟨block,jump,_⟩ := tailCode code
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := advance) (by decide) (by decide) block
    (fun j hj => by have : j < 10 := hj; exact Nat.add_assoc b 16 j ▸ region (16+j) (by omega)) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨a,d2,r2⟩,⟨z,d3,r3⟩,⟨t,d4,r4⟩,⟨w,d5,r5⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval,
    DerefOrImm.eval, Operation.apply] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4 d5 r5
  rw [readFp (j := f) (by omega), frame.names] at r0
  rw [readFp (j := f+1) (by omega), frame.ptrs] at r1
  rw [readFp (j := f+2) (by omega), frame.previous] at r2
  rw [readFp (j := f+3) (by omega), frame.chosen, readFp (j := f+8) (by omega), bit] at r3
  rw [readFp (j := f+4) (by omega), frame.subset, readFp (j := f+8) (by omega), bit] at r4
  rw [readFp (j := f+5) (by omega), frame.count] at r5
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at r0 r1 r2 r3 r4 r5
  rw [rdAp _ _ _ _ _ (f+11) (by omega), ← r0] at d0
  rw [rdAp _ _ _ _ _ (f+12) (by omega), ← r1] at d1
  rw [rdAp _ _ _ _ _ (f+13) (by omega), ← r2] at d2
  rw [rdAp _ _ _ _ _ (f+14) (by omega), ← r3] at d3
  rw [rdAp _ _ _ _ _ (f+15) (by omega), ← r4] at d4
  rw [rdAp _ _ _ _ _ (f+16) (by omega), ← r5, Felt.ofNat'_add, Felt.add_assoc',
    show Felt.ofNat' 1 + Felt.ofInt (-1) = 0 by decide +kernel, Fin.add_zero] at d5
  change RunIn m inside l ⟨b+26,f+17,f+8⟩ u at tail
  obtain ⟨save,resume,l,rfl,rest⟩ := invoke (i := 26) (j := 0) (delta := -26)
    (by omega) (by decide) (by decide) jump (region 26 (by decide)) tail out
  have : advance.length = 6 := rfl
  exact ⟨⟨d0,d1,d2,d3,d4,d5,save,resume⟩,l,by omega,rest⟩

/-- A run through the recursive helper yields the actual selection, including
the pointer checks on the skipped path, exact stack extent and return address. -/
theorem inner (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (stack : f+8+11*n < PRIME) (count : n < PRIME)
    (frame : Frame m f e p prev d q n old ret)
    (run : RunIn m inside k ⟨b,f+8,f+8⟩ u) (out : ¬inside u.pc) :
    ∃ s l, Choices m e p prev d q n s ∧ m (f+8+11*n) = some (d + Felt.ofNat' s) ∧
      k = 16*n+3+l ∧ RunIn m inside l ⟨ret.val,f+8+11*n+1,old.val⟩ u := by
  have loaded := code
  rw [bytes] at loaded
  obtain ⟨start,more⟩ := loaded_cons.mp loaded
  induction n generalizing f e p prev d q old ret k with
  | zero =>
    obtain ⟨l,rfl,tail⟩ := branchAt (δ := 4) (i := 0) (off := -3) (by decide) start (region 0 (by decide))
      (by omega) ((readFp (by omega)).trans frame.count) run out
    change RunIn m inside l ⟨b+2,f+8,f+8⟩ u at tail
    obtain ⟨⟨i,j,h⟩,l,rfl,⟨⟨x,dx,rx⟩,hp,ha,hf⟩,rest⟩ :=
      tail.stepAt (region 2 (by decide)) out (ins := push (-5)) (by decide) (loaded_cons.mp more).1
    change CellRef.read m _ (fp (-5)) = some x at rx
    rw [readFp (j := f+3) (by omega), frame.chosen] at rx
    cases rx
    rw [rdAp _ _ _ _ _ (f+8) (by omega)] at dx
    change i = b+3 at hp
    change j = f+9 at ha
    change h = f+8 at hf
    subst i j h
    obtain ⟨l,rfl,last⟩ := returning (loaded_cons.mp (loaded_cons.mp more).2).1 frame.save frame.resume
      rest (region 3 (by decide)) out
    refine ⟨0,l,.done,?_,by omega,last⟩
    rw [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero]
    exact dx
  | succ n ih =>
    obtain ⟨l,rfl,tail⟩ := branchAt (δ := 4) (i := 0) (off := -3) (by decide) start (region 0 (by decide))
      (by omega) ((readFp (by omega)).trans frame.count) run out
    have nz : Felt.ofNat' (n+1) ≠ 0 := by
      intro h
      have eq := congrArg Fin.val h
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt count] at eq
      exact Nat.succ_ne_zero n eq
    rw [ite_eq_right nz] at tail
    obtain ⟨v,l,bit,choice,rest⟩ := one code region small (by omega) frame tail out
    obtain ⟨recur,l,rfl,follow⟩ := progress code region small frame bit rest out
    obtain ⟨s,l,sel,value,cost,last⟩ := ih (f := f+11) (by omega) (by omega) recur follow
    rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+28 < PRIME by omega),
      Nat.mod_eq_of_lt (show f+8 < PRIME by omega)] at last
    obtain ⟨l,rfl,done⟩ := returning (tailCode code).2.2 frame.save frame.resume last (region 28 (by decide)) out
    rw [show f+8+11*(n+1) = f+11+8+11*n by omega]
    rcases choice with ⟨rfl,steps,unchanged⟩ | ⟨rfl,steps,hn,hp⟩
    · simp only [Fin.add_zero] at sel value
      exact ⟨s,l,.skip unchanged sel,value,by omega,done⟩
    · exact ⟨s+1,l,.take hn hp sel,by rw [shift]; exact value,by omega,done⟩


/-- Once the wrapper has checked the end pointer, the selection has exactly the
declared length. This statement also covers the zero-selected case. -/
theorem checked (code : Loaded m b words) (region : Region inside b)
    (small : b+200 < PRIME) (stack : f+8+11*n < PRIME) (count : n < PRIME) (size : s < PRIME)
    (frame : Frame m f e p prev d q n old ret)
    (run : RunIn m inside k ⟨b,f+8,f+8⟩ u) (out : ¬inside u.pc)
    (finish : m (f+8+11*n) = some (d + Felt.ofNat' s)) : Choices m e p prev d q n s := by
  obtain ⟨c,_,sel,value,_⟩ := inner code region small stack count frame run out
  rw [finish] at value
  have same : Felt.ofNat' s + d = Felt.ofNat' c + d := by
    have := Option.some.inj value
    grind
  have eq := congrArg Fin.val (CairoPrime.add_cancel same)
  have bound := sel.le
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt (by omega)] at eq
  subst c
  exact sel

/-- Outer loader words 41–57. -/
def inputWords : List Int :=
  [0x1104800180018000, -35, 0x484680017ffb8000, 11, 0x482480017fff8000, 13,
   0x480a7ff97fff8000, 0x480a7ffa7fff8000, 0x480a7ffa7fff8000, 0x480a7ffc7fff8000, 0x48307ffb7ff88000,
   0x480a7ffb7fff8000, 0x1104800180018000, -41, 0x402a7ffc7ffd7fff,
   0x40b7ffd7fff7fff, 0x208b7fff7fff7ffe]

private def inputArgs : List Instr :=
  [⟨.assertEq (ap 0) (.binOp .mul (fp (-5)) (.imm 11)),true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (ap (-1)) (.imm 13)),true⟩,
   push (-7), push (-6), push (-6), push (-4),
   ⟨.assertEq (ap 0) (.binOp .add (ap (-8)) (.deref (ap (-5)))),true⟩,
   push (-5)]

private abbrev checkInput : Instr :=
  ⟨.assertEq (ap (-1)) (.binOp .add (fp (-3)) (.deref (fp (-4)))),false⟩
private abbrev skipInputs : Instr := ⟨.addAp (.deref (fp (-3))),false⟩

private theorem inputBytes :
    inputWords = wordsOf (call (-35) :: (inputArgs ++ [call (-41),checkInput,skipInputs,back])) := by
  decide +kernel

private theorem inputSlots (h : AssertsHold m inputArgs ⟨b+43,f+9,f+7⟩)
    (snapshot : m (f+7) = some (Felt.ofNat' (f+7))) (names : m f = some e)
    (ptrs : m (f+1) = some p) (eleven : m (f+2) = some (Felt.ofNat' 11)) (chosen : m (f+3) = some d) :
    m (f+11) = some e ∧ m (f+12) = some p ∧ m (f+13) = some p ∧ m (f+14) = some d ∧
    m (f+15) = some (Felt.ofNat' (f+141)) ∧ m (f+16) = some (Felt.ofNat' 11) := by
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨w,d4,r4⟩,⟨v,d5,r5⟩,⟨u,d6,r6⟩,⟨u',d7,r7⟩,-⟩ := h
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push, Operation.apply,
    DerefOrImm.eval] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4 d5 r5 d6 r6 d7 r7
  rw [readFp (j := f+2) (by omega), eleven, Option.bind_some, Option.map_some, Option.some.injEq] at r0
  rw [rdAp _ _ _ _ _ (f+9) (by omega), ← r0] at d0
  rw [rdAp _ _ _ _ _ (f+9) (by omega), d0, Option.bind_some, Option.map_some, Option.some.injEq] at r1
  rw [rdAp _ _ _ _ _ (f+10) (by omega), ← r1] at d1
  rw [readFp (j := f) (by omega), names] at r2
  rw [readFp (j := f+1) (by omega), ptrs] at r3
  rw [readFp (j := f+1) (by omega), ptrs] at r4
  rw [readFp (j := f+3) (by omega), chosen] at r5
  rw [readFp (j := f+2) (by omega), eleven] at r7
  cases r2; cases r3; cases r4; cases r5; cases r7
  rw [rdAp _ _ _ _ _ (f+7) (by omega), snapshot, rdAp _ _ _ _ _ (f+10) (by omega), d1,
    Option.bind_some, Option.map_some, Option.some.injEq,
    show Felt.ofNat' 11 * Felt.ofInt 11 + Felt.ofInt 13 = Felt.ofNat' 134 by decide,
    ← Felt.ofNat'_add] at r6
  rw [rdAp _ _ _ _ _ (f+11) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (f+12) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (f+13) (by omega)] at d4
  rw [rdAp _ _ _ _ _ (f+14) (by omega)] at d5
  rw [rdAp _ _ _ _ _ (f+15) (by omega), ← r6] at d6
  rw [rdAp _ _ _ _ _ (f+16) (by omega)] at d7
  exact ⟨d2,d3,d4,d5,d6,d7⟩


/-- The input wrapper computes the exact address of the selected arguments, checks
the declared count and advances the allocation pointer past the selected cells. -/
theorem input (code : Loaded m (b+12) words) (wrapper : Loaded m (b+41) inputWords)
    (helper : Loaded m (b+6) OsValidateFrame.apWords)
    (region : ∀ j, j < 58 → inside (b+j)) (small : b+212 < PRIME)
    (stack : f+152 < PRIME) (size : s < PRIME)
    (names : m f = some e) (ptrs : m (f+1) = some p) (eleven : m (f+2) = some (Felt.ofNat' 11))
    (chosen : m (f+3) = some d) (num : m (f+4) = some (Felt.ofNat' s))
    (save : m (f+5) = some old) (resume : m (f+6) = some ret)
    (run : RunIn m inside k ⟨b+41,f+7,f+7⟩ u) (out : ¬inside u.pc) :
    Choices m e p p d (Felt.ofNat' (f+141)) 11 s ∧
      ∃ l, k = 193+l ∧ RunIn m inside l ⟨ret.val,f+141+s,old.val⟩ u := by
  rw [inputBytes] at wrapper
  obtain ⟨first,more⟩ := loaded_cons.mp wrapper
  obtain ⟨block,more⟩ := loaded_appendCode.mp more
  obtain ⟨start,more⟩ := loaded_cons.mp more
  obtain ⟨testCode,more⟩ := loaded_cons.mp more
  obtain ⟨move,more⟩ := loaded_cons.mp more
  obtain ⟨snap,addr,l,rfl,tail⟩ := invoke (i := 41) (j := 6) (delta := -35)
    (by omega) (by decide) (by decide) first (region 41 (by decide)) run out
  rw [show OsValidateFrame.apWords = back.words ++ OsValidateFrame.apWords.drop 1 by decide +kernel] at helper
  obtain ⟨l,rfl,rest⟩ := returning (Loaded.append.mp helper).1 snap addr tail (region 6 (by decide)) out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+41+2 < PRIME by omega),
    Nat.mod_eq_of_lt (show f+7 < PRIME by omega)] at rest
  obtain ⟨holds,l,rfl,next⟩ := rest.asserts (code := inputArgs) (by decide) (by decide) block
    (fun j hj => by have : j < 10 := hj; exact Nat.add_assoc b 43 j ▸ region (43+j) (by omega)) out
  obtain ⟨d0,d1,d2,d3,d4,d5⟩ := inputSlots (b := b) holds snap names ptrs eleven chosen
  change RunIn m inside l ⟨b+53,f+17,f+7⟩ u at next
  obtain ⟨sv,r,l,rfl,enter⟩ := invoke (i := 53) (j := 12) (delta := -41)
    (by omega) (by decide) (by decide) start (region 53 (by decide)) next out
  obtain ⟨c,l,sel,value,cost,follow⟩ := inner (f := f+11) (e := e) (p := p) (d := d)
    (q := Felt.ofNat' (f+141)) (prev := p) (n := 11) code
    (fun j hj => Nat.add_assoc b 12 j ▸ region (12+j) (by omega)) (by omega)
    (by omega) (by decide) ⟨d0,d1,d2,d3,d4,d5,sv,r⟩ enter out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+53+2 < PRIME by omega),
    Nat.mod_eq_of_lt (show f+7 < PRIME by omega)] at follow
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨⟨v,dv,rv⟩,hp,ha,hf⟩,done⟩ :=
    follow.stepAt (region 55 (by decide)) out (ins := checkInput) (by decide) testCode
  rw [rdAp _ _ _ _ _ (f+140) (by omega), value] at dv
  cases dv
  simp only [ResOperand.eval, DerefOrImm.eval, Operation.apply] at rv
  rw [readFp (j := f+4) (by omega), num, readFp (j := f+3) (by omega), chosen,
    Option.bind_some, Option.map_some, Option.some.injEq] at rv
  have comm : d + Felt.ofNat' c = Felt.ofNat' c + d := by grind
  rw [comm] at rv
  have bound := sel.le
  have eq := congrArg Fin.val (CairoPrime.add_cancel rv)
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt (by omega)] at eq
  subst c
  change i = b+56 at hp
  change j = f+141 at ha
  change h = f+7 at hf
  subst i j h
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨v,hv,hp,ha,hf⟩,last⟩ :=
    done.stepAt (region 56 (by decide)) out (ins := skipInputs) (by decide) move
  change CellRef.read m _ (fp (-3)) = some v at hv
  rw [readFp (j := f+4) (by omega), num] at hv
  cases hv
  change i = b+57 at hp
  change j = (f+141+(Felt.ofNat' s).val) % PRIME at ha
  rw [Felt.val_ofNat',Nat.mod_eq_of_lt size,Nat.mod_eq_of_lt (by omega)] at ha
  change h = f+7 at hf
  subst i j h
  obtain ⟨l,rfl,result⟩ := returning (loaded_cons.mp more).1 save resume last (region 57 (by decide)) out
  have : inputArgs.length = 8 := rfl
  exact ⟨sel,l,by omega,result⟩


/-- The five input arguments and the call at words 621–629. -/
def siteWords : List Int :=
  [0x480a7ffb7fff8000, 0x4826800180028000, 7, 0x480680017fff8000, 11,
   0x480a80047fff8000, 0x480a80057fff8000, 0x1104800180018000, -587]

private def siteArgs : List Instr :=
  [push (-5), ⟨.assertEq (ap 0) (.binOp .add (fp 2) (.imm 7)), true⟩,
   ⟨.assertEq (ap 0) (.imm 11), true⟩, push 4, push 5]

variable {a : Nat}

/-- The argument area at the task call comes from this frame's pre-execution
vector. The actual task being called still needs to be identified. -/
theorem input_site (code : Loaded m (b+12) words) (wrapper : Loaded m (b+41) inputWords)
    (helper : Loaded m (b+6) OsValidateFrame.apWords) (site : Loaded m (b+621) siteWords)
    (region : ∀ j, j < 630 → inside (b+j)) (small : b+630 < PRIME)
    (stack : a+152 < PRIME) (frame : 5 ≤ f ∧ f < PRIME) (size : s < PRIME)
    (names : m (f-5) = some e) (self : m (f+2) = some (Felt.ofNat' f))
    (chosen : m (f+4) = some d) (num : m (f+5) = some (Felt.ofNat' s))
    (run : RunIn m inside k ⟨b+621,a,f⟩ u) (out : ¬inside u.pc) :
    Choices m e (Felt.ofNat' (f+7)) (Felt.ofNat' (f+7)) d (Felt.ofNat' (a+141)) 11 s ∧
      ∃ l, k = 199+l ∧ RunIn m inside l ⟨b+630,a+141+s,f⟩ u := by
  rw [show siteWords = wordsOf (siteArgs ++ [call (-587)]) by decide +kernel] at site
  obtain ⟨block,more⟩ := loaded_appendCode.mp site
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := siteArgs) (by decide) (by decide) block
    (fun j hj => by have : j < 7 := hj; exact Nat.add_assoc b 621 j ▸ region (621+j) (by omega)) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨w,d4,r4⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push, Operation.apply,
    DerefOrImm.eval] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4
  rw [readFp (j := f-5) (by omega), names] at r0
  rw [readFp (j := f+2) (by omega), self, Option.bind_some, Option.map_some] at r1
  rw [readFp (j := f+4) (by omega), chosen] at r3
  rw [readFp (j := f+5) (by omega), num] at r4
  cases r0; cases r1; cases r2; cases r3; cases r4
  rw [rdAp _ _ _ _ _ a (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+1) (by omega), show Felt.ofInt 7 = Felt.ofNat' 7 by rfl, ← Felt.ofNat'_add] at d1
  rw [rdAp _ _ _ _ _ (a+2) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (a+3) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at d4
  change RunIn m inside l ⟨b+628,a+5,f⟩ u at tail
  obtain ⟨sv,r,l,rfl,next⟩ := invoke (i := 628) (j := 41) (delta := -587)
    (by omega) (by decide) (by decide) (loaded_cons.mp more).1 (region 628 (by decide)) tail out
  obtain ⟨sel,l,cost,last⟩ := input code wrapper helper (fun j hj => region j (by omega))
    (by omega) stack size d0 d1 d2 d3 d4 sv r next out
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (show b+628+2 < PRIME by omega),
    Nat.mod_eq_of_lt frame.2] at last
  have : siteArgs.length = 5 := rfl
  exact ⟨sel,l,by omega,last⟩

/-- The absolute call at outer word 630. -/
def callWords : List Int := [0x1088800680018000]

private def absolute : Instr := ⟨.call (.deref (fp 6)) false, false⟩

/-- For a direct eleven-builtin task, each pre-execution cell is the corresponding
argument at the actual callee frame. The target remains a caller-supplied field
element. A separate program binding must identify that target with OS main. -/
theorem enter {target : Felt} (code : Loaded m (b+12) words)
    (wrapper : Loaded m (b+41) inputWords) (helper : Loaded m (b+6) OsValidateFrame.apWords)
    (site : Loaded m (b+621) siteWords) (invokeCode : Loaded m (b+630) callWords)
    (small : b+1182 < PRIME) (stack : a+154 < PRIME) (frame : 5 ≤ f ∧ f+29 < PRIME)
    (names : m (f-5) = some e) (self : m (f+2) = some (Felt.ofNat' f))
    (chosen : m (f+4) = some d) (num : m (f+5) = some (Felt.ofNat' 11))
    (addr : m (f+6) = some target)
    (run : RunIn m (InRange b 1182) k ⟨b+621,a,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    (∀ i, i < 11 → m (f+7+i) = m (a+141+i)) ∧
    m (a+152) = some (Felt.ofNat' f) ∧ m (a+153) = some (Felt.ofNat' (b+631)) ∧
    ∃ l, k = 200+l ∧ RunIn m (InRange b 1182) l ⟨target.val,a+154,a+154⟩ u := by
  obtain ⟨sel,l,cost,tail⟩ := input_site code wrapper helper site
    (fun j hj => ⟨by omega, by omega⟩) (by omega) (by omega) ⟨frame.1, by omega⟩
    (by decide) names self chosen num run out
  rw [show callWords = absolute.words by decide +kernel] at invokeCode
  obtain ⟨⟨t,x,y⟩,r,rfl,⟨v,hv,save,ret,hp,hx,hy⟩,rest⟩ :=
    tail.stepAt ⟨by simp, by simp⟩ out (ins := absolute) (by decide) invokeCode
  change CellRef.read m ⟨b+630,a+152,f⟩ (fp 6) = some v at hv
  rw [readFp (j := f+6) (by omega), addr] at hv
  cases hv
  change t = target.val at hp
  change x = a+154 at hx
  change y = a+154 at hy
  rw [hp,hx,hy] at rest
  refine ⟨?_,save,ret,r,by omega,rest⟩
  intro i hi
  obtain ⟨v,left,right⟩ := (sel.full rfl i hi).2
  rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at left right
  exact left.trans right.symm

/-- Words 631–655, from the task return through the call to the validator. -/
def resultWords : List Int :=
  [0x1104800180018000, -624, 0x402a800580127fff, 0x480a7ffb7fff8000,
   0x4826800180028000, 19, 0x4826800180028000, 7, 0x480a80047fff8000,
   0x480a80127fff8000, 0x480680017fff8000, 11, 0x1104800180018000, -631,
   0x402a800480057fff, 0x480a80007fff8000, 0x4826800180028000, 7,
   0x4826800180028000, 19, 0x480a7ffc7fff8000, 0x480680017fff8000, 11,
   0x1104800180018000, -590]

private def get : Instr := ⟨.assertEq (ap 0) (.binOp .add (ap (-2)) (.imm (-2))), true⟩

private def resultArgs : List Instr :=
  [⟨.assertEq (ap (-1)) (.binOp .add (fp 18) (.deref (fp 5))), false⟩,
   push (-5), ⟨.assertEq (ap 0) (.binOp .add (fp 2) (.imm 19)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp 2) (.imm 7)), true⟩, push 4, push 18,
   ⟨.assertEq (ap 0) (.imm 11), true⟩]

private def checkedCount : Instr :=
  ⟨.assertEq (ap (-1)) (.binOp .add (fp 5) (.deref (fp 4))), false⟩

private def validatorArgs : List Instr :=
  [push 0, ⟨.assertEq (ap 0) (.binOp .add (fp 2) (.imm 7)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp 2) (.imm 19)), true⟩, push (-4),
   ⟨.assertEq (ap 0) (.imm 11), true⟩]

private theorem resultBytes : resultWords = wordsOf
    (call (-624) :: (resultArgs ++ (call (-631) :: checkedCount :: (validatorArgs ++
      [call (-590)])))) := by decide +kernel

private theorem capture {atPc : Nat} {delta : Int} (pc : atPc+2 < 1182)
    (target : (atPc : Int) + delta = 7) (neg : -10000 < delta ∧ delta < 0)
    (code : Loaded m (b+atPc) (call delta).words)
    (helper : Loaded m (b+6) OsValidateFrame.apWords)
    (small : b+1182 < PRIME) (stack : a+2 < PRIME) (frame : f < PRIME)
    (run : RunIn m (InRange b 1182) k ⟨b+atPc,a,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+4) = some (Felt.ofNat' a) ∧
      ∃ l, k = l+5 ∧ RunIn m (InRange b 1182) l ⟨b+atPc+2,a+5,f⟩ u := by
  rw [show OsValidateFrame.apWords = wordsOf [back, call (-1), get, back] by decide +kernel] at helper
  obtain ⟨r0,h⟩ := loaded_cons.mp helper
  obtain ⟨c1,h⟩ := loaded_cons.mp h
  obtain ⟨get3,h⟩ := loaded_cons.mp h
  obtain ⟨s,t,l,rfl,rest⟩ := invoke (i := atPc) (j := 7) (delta := delta)
    (by omega) target neg code ⟨by omega, by omega⟩ run out
  obtain ⟨s',t',l,rfl,more⟩ := invoke (b := b) (i := 7) (j := 6) (delta := -1)
    (by omega) (by decide) (by decide) c1 ⟨by omega, by omega⟩ rest out
  obtain ⟨l,rfl,next⟩ := returning r0 s' t' more ⟨by omega, by omega⟩ out
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (show b+7+2 < PRIME by omega),
      Nat.mod_eq_of_lt stack] at next
  obtain ⟨⟨i,x,y⟩, l, rfl, ⟨⟨v,value,hv⟩,hpc,ha,hf⟩, tail⟩ :=
    next.stepAt ⟨by simp; omega, by simp⟩ out (ins := get) (by decide) get3
  simp only [ResOperand.eval, DerefOrImm.eval, Operation.apply, ap] at hv
  rw [rdAp _ _ _ _ _ (a+2) (by omega), s', Option.bind_some, Option.map_some,
      Option.some.injEq, Felt.ofNat'_add, Felt.add_assoc',
      show Felt.ofNat' 2 + Felt.ofInt (-2) = 0 by decide +kernel, Fin.add_zero] at hv
  change i = b+11 at hpc
  change x = a+5 at ha
  change y = a+2 at hf
  rw [hpc,ha,hf] at tail
  rw [rdAp _ _ _ _ _ (a+4) (by omega), ← hv] at value
  obtain ⟨r,rfl,r1⟩ := returning (pc := b+11) (loaded_cons.mp h).1 s t tail ⟨by omega, by omega⟩ out
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (show b+atPc+2 < PRIME by omega),
      Nat.mod_eq_of_lt frame] at r1
  exact ⟨value,r,rfl,r1⟩

private theorem returnSlots (h : AssertsHold m resultArgs ⟨b+633,a+s+5,f⟩)
    (frame : 5 ≤ f) (snap : m (a+s+4) = some (Felt.ofNat' (a+s)))
    (names : m (f-5) = some e) (self : m (f+2) = some (Felt.ofNat' f))
    (chosen : m (f+4) = some d) (num : m (f+5) = some (Felt.ofNat' s)) :
    m (a+s+5) = some e ∧ m (a+s+6) = some (Felt.ofNat' (f+19)) ∧
    m (a+s+7) = some (Felt.ofNat' (f+7)) ∧ m (a+s+8) = some d ∧
    m (a+s+9) = some (Felt.ofNat' a) ∧ m (a+s+10) = some (Felt.ofNat' 11) := by
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨w,d4,r4⟩,⟨v,d5,r5⟩,⟨u,d6,r6⟩,-⟩ := h
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, Nat.add_zero,
    ResOperand.eval, push, Operation.apply, DerefOrImm.eval] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4 d5 r5 d6 r6
  rw [rdAp _ _ _ _ _ (a+s+4) (by omega), snap] at d0
  cases d0
  rw [readFp (j := f+18) (by omega), readFp (j := f+5) (by omega), num] at r0
  rw [readFp (j := f-5) (by omega), names] at r1
  rw [readFp (j := f+2) (by omega), self, Option.bind_some, Option.map_some, Option.some.injEq] at r2 r3
  rw [readFp (j := f+4) (by omega), chosen] at r4
  rw [readFp (j := f+18) (by omega)] at r5
  rw [r5, Option.bind_some, Option.map_some, Option.some.injEq, Felt.ofNat'_add] at r0
  have actual := CairoPrime.add_cancel r0
  cases r1; cases r4; cases r6
  rw [rdAp _ _ _ _ _ (a+s+5) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+s+6) (by omega), ← r2, show Felt.ofInt 19 = Felt.ofNat' 19 by rfl,
    ← Felt.ofNat'_add] at d2
  rw [rdAp _ _ _ _ _ (a+s+7) (by omega), ← r3, show Felt.ofInt 7 = Felt.ofNat' 7 by rfl,
    ← Felt.ofNat'_add] at d3
  rw [rdAp _ _ _ _ _ (a+s+8) (by omega)] at d4
  rw [rdAp _ _ _ _ _ (a+s+9) (by omega), actual] at d5
  rw [rdAp _ _ _ _ _ (a+s+10) (by omega)] at d6
  exact ⟨d1,d2,d3,d4,d5,d6⟩

/-- Starting at the return PC of the direct call, recover the real return
vector via `get_ap`, then enforce the selected count at word 645. -/
theorem result (code : Loaded m (b+12) words) (helper : Loaded m (b+6) OsValidateFrame.apWords)
    (site : Loaded m (b+631) resultWords)
    (small : b+1182 < PRIME) (stack : a+s+134 < PRIME) (frame : 5 ≤ f ∧ f < PRIME)
    (names : m (f-5) = some e) (self : m (f+2) = some (Felt.ofNat' f))
    (chosen : m (f+4) = some d) (num : m (f+5) = some (Felt.ofNat' s))
    (run : RunIn m (InRange b 1182) k ⟨b+631,a+s,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    Choices m e (Felt.ofNat' (f+19)) (Felt.ofNat' (f+7)) d (Felt.ofNat' a) 11 s ∧
      ∃ l, k = 193+l ∧ RunIn m (InRange b 1182) l ⟨b+646,a+s+135,f⟩ u := by
  rw [resultBytes] at site
  obtain ⟨first,more⟩ := loaded_cons.mp site
  obtain ⟨block,more⟩ := loaded_appendCode.mp more
  obtain ⟨start,more⟩ := loaded_cons.mp more
  obtain ⟨testCode,_⟩ := loaded_cons.mp more
  obtain ⟨snap,l,rfl,tail⟩ := capture (atPc := 631) (delta := -624)
    (by decide) (by decide) (by decide) first helper small (by omega) frame.2 run out
  obtain ⟨holds,l,rfl,next⟩ := tail.asserts (code := resultArgs) (by decide) (by decide) block
    (fun j hj => by have : j < 10 := hj; exact ⟨by simp; omega, by simp; omega⟩) out
  obtain ⟨d0,d1,d2,d3,d4,d5⟩ := returnSlots (b := b) holds frame.1 snap names self chosen num
  change RunIn m (InRange b 1182) l ⟨b+643,a+s+11,f⟩ u at next
  obtain ⟨sv,r,l,rfl,enter⟩ := invoke (i := 643) (j := 12) (delta := -631)
    (by omega) (by decide) (by decide) start ⟨by omega, by omega⟩ next out
  obtain ⟨c,l,sel,value,cost,follow⟩ := inner (f := a+s+5) (e := e) (p := Felt.ofNat' (f+19))
    (prev := Felt.ofNat' (f+7)) (d := d) (q := Felt.ofNat' a) (n := 11) code
    (fun j hj => ⟨by omega, by omega⟩) (by omega) (by omega) (by decide)
    ⟨d0,d1,d2,d3,d4,d5,sv,r⟩ enter out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+643+2 < PRIME by omega),
    Nat.mod_eq_of_lt frame.2] at follow
  obtain ⟨⟨i,j,h⟩,l,rfl,⟨⟨v,dv,rv⟩,hp,ha,hf⟩,done⟩ :=
    follow.stepAt ⟨by simp; omega, by simp⟩ out (ins := checkedCount) (by decide) testCode
  rw [rdAp _ _ _ _ _ (a+s+134) (by omega), value] at dv
  cases dv
  simp only [ResOperand.eval, DerefOrImm.eval, Operation.apply] at rv
  rw [readFp (j := f+5) (by omega), num, readFp (j := f+4) (by omega), chosen,
    Option.bind_some, Option.map_some, Option.some.injEq] at rv
  have comm : d + Felt.ofNat' c = Felt.ofNat' c + d := by grind
  rw [comm] at rv
  have bound := sel.le
  have eq := congrArg Fin.val (CairoPrime.add_cancel rv)
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show s < PRIME by omega),
    Nat.mod_eq_of_lt (by omega)] at eq
  subst c
  change i = b+646 at hp
  change j = a+s+135 at ha
  change h = f at hf
  subst i j h
  have : resultArgs.length = 7 := rfl
  exact ⟨sel,l,by omega,done⟩

/-- The pointer vectors in an `execute_task` frame. -/
def vectors (f : Nat) (w : Felt) : OsTaskRange.Vectors :=
  ⟨Felt.ofNat' (f+7), Felt.ofNat' (f+19), w⟩

variable {rc w : Felt}

private theorem arguments (code : Loaded m (b+631) resultWords)
    (small : b+1182 < PRIME) (frame : 5 ≤ f)
    (start : m f = some rc) (self : m (f+2) = some (Felt.ofNat' f))
    (sizes : m (f-4) = some w)
    (run : RunIn m (InRange b 1182) k ⟨b+646,a,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    OsValidate.Frame m a rc (Felt.ofNat' (f+7)) (Felt.ofNat' (f+19)) w 11
      (Felt.ofNat' f) (Felt.ofNat' (b+656)) ∧
    ∃ l, k = l+6 ∧ RunIn m (InRange b 1182) l ⟨b+64,a+7,a+7⟩ u := by
  rw [resultBytes] at code
  have at643 := (loaded_appendCode.mp (loaded_cons.mp code).2).2
  obtain ⟨block,more⟩ := loaded_appendCode.mp (loaded_cons.mp (loaded_cons.mp at643).2).2
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := validatorArgs) (by decide) (by decide) block
    (fun j hj => by have : j < 8 := hj; exact ⟨by simp; omega, by simp; omega⟩) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,⟨t,d3,r3⟩,⟨v,d4,r4⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push, Operation.apply,
    DerefOrImm.eval] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4
  rw [readFp (j := f) (by omega), start] at r0
  rw [readFp (j := f+2) (by omega), self, Option.bind_some, Option.map_some, Option.some.injEq] at r1 r2
  rw [readFp (j := f-4) (by omega), sizes] at r3
  cases r0; cases r3; cases r4
  rw [rdAp _ _ _ _ _ a (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+1) (by omega), ← r1, show Felt.ofInt 7 = Felt.ofNat' 7 by rfl,
    ← Felt.ofNat'_add] at d1
  rw [rdAp _ _ _ _ _ (a+2) (by omega), ← r2, show Felt.ofInt 19 = Felt.ofNat' 19 by rfl,
    ← Felt.ofNat'_add] at d2
  rw [rdAp _ _ _ _ _ (a+3) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at d4
  change RunIn m (InRange b 1182) l ⟨b+654,a+5,f⟩ u at tail
  obtain ⟨sv,r,l,rfl,next⟩ := invoke (i := 654) (j := 64) (delta := -590)
    (by omega) (by decide) (by decide) (loaded_cons.mp more).1 ⟨by omega, by omega⟩ tail out
  have : validatorArgs.length = 5 := rfl
  exact ⟨⟨d0,d1,d2,d3,d4,sv,r⟩,l,by omega,next⟩

/-- The full-width return delivers every slot and supplies an actual validator
run in the form required by `OsTaskRange.Frames.check`. The bound on the local
stack, provenance of this task and loader-to-loader handoffs remain explicit. -/
theorem verified (code : Loaded m (b+12) words) (helper : Loaded m (b+6) OsValidateFrame.apWords)
    (site : Loaded m (b+631) resultWords) (validator : Loaded m (b+58) OsValidate.words)
    (small : b+1182 < PRIME) (stack : a+318 < PRIME) (frame : 5 ≤ f ∧ f+29 < PRIME)
    (names : m (f-5) = some e) (self : m (f+2) = some (Felt.ofNat' f))
    (chosen : m (f+4) = some d) (num : m (f+5) = some (Felt.ofNat' 11))
    (start : m f = some rc) (sizes : m (f-4) = some w) (tables : OsLoaderTables.Tables m e w)
    (run : RunIn m (InRange b 1182) k ⟨b+631,a+11,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    (∀ i, i < 11 → m (f+19+i) = m (a+i)) ∧
    (∀ x y, m (f+9) = some x → m (a+2) = some y →
      OsTaskRange.Check m b rc (rc + Felt.ofNat' 11) x y (vectors f w)) ∧
    m (a+318) = some (rc + Felt.ofNat' 11) ∧
    ∃ l, k = 389+l ∧ RunIn m (InRange b 1182) l ⟨b+656,a+319,f⟩ u := by
  obtain ⟨sel,l,spent,tail⟩ := result (a := a) (s := 11) code helper site small (by omega)
    ⟨frame.1,by omega⟩ names self chosen num run out
  have agree : ∀ i, i < 11 → m (f+19+i) = m (a+i) := by
    intro i hi
    obtain ⟨_,left,right⟩ := (sel.full rfl i hi).2
    rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at left right
    exact left.trans right.symm
  obtain ⟨args,l,rfl,next⟩ := arguments site small frame.1 start self sizes tail out
  obtain ⟨_,back,l,cost,rest⟩ := OsValidate.validation (b := b+58) validator
    (fun j hj => ⟨by omega,by omega⟩) (by omega) (by omega) (by decide) args next out
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (show b+656 < PRIME by omega),
    Nat.mod_eq_of_lt (show f < PRIME by omega)] at rest
  refine ⟨agree,?_,back,l,by omega,rest⟩
  intro x y before after
  obtain ⟨cut,t,_,prefixRun,_,finish⟩ := next.split (InRange (b+58) 27)
  have outside : ¬InRange (b+58) 27 t.pc := by
    rcases finish with done | ⟨rfl,_⟩
    · exact done
    · intro h
      apply out
      unfold InRange at *
      omega
  refine ⟨a+146,_,_,cut,t,by omega,args,?_,?_,OsLoaderTables.range_width tables,back,
    prefixRun.mono (fun _ h => h.1),outside⟩
  · change m (Felt.ofNat' (f+7) + Felt.ofNat' 2).val = some x
    rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact before
  · change m (Felt.ofNat' (f+19) + Felt.ofNat' 2).val = some y
    rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact (agree 2 (by decide)).trans after

/-! ## From a validated task to the following program load -/

/-- Words 656–662. Store the task's output size and return three implicit arguments. -/
def finishWords : List Int :=
  [0x402b8003801e8013, 0x400380008003801e, 0x4826800180028000, 19,
   0x48127ffe7fff8000, 0x480a80017fff8000, 0x208b7fff7fff7ffe]

/-- Words 785–807. The recursive task loop, including the empty branch. -/
def loopWords : List Int :=
  [0x20780017fff7ffd, 6, 0x480a7ff87fff8000, 0x480a7ff97fff8000, 0x480a7ffa7fff8000,
   0x208b7fff7fff7ffe, 0x40780017fff7fff, 1,
   0x480a7ff87fff8000, 0x480a7ff97fff8000, 0x480a7ffa7fff8000, 0x480a7ffb7fff8000,
   0x480a7ffc7fff8000, 0x48127ffa7fff8000, 0x1104800180018000, -212,
   0x480a7ffb7fff8000, 0x480a7ffc7fff8000, 0x482680017ffd8000, -1,
   0x1104800180018000, -20, 0x208b7fff7fff7ffe]

private def finalizeTask : List Instr := [
  ⟨.assertEq (fp 19) (.binOp .add (fp 30) (.deref (fp 3))),false⟩,
  ⟨.assertEq (fp 30) (.doubleDeref (fp 3) 0),false⟩,
  ⟨.assertEq (ap 0) (.binOp .add (fp 2) (.imm 19)),true⟩,
  ⟨.assertEq (ap 0) (.deref (ap (-2))),true⟩,push 1]

private def emptyTask : List Instr := [push (-8),push (-7),push (-6),back]
private def prepareTask : List Instr := [push (-8),push (-7),push (-6),push (-5),push (-4),
  ⟨.assertEq (ap 0) (.deref (ap (-6))),true⟩]
private def reduceCount : List Instr := [push (-5),push (-4),
  ⟨.assertEq (ap 0) (.binOp .add (fp (-3)) (.imm (-1))),true⟩]

private theorem loopBytes : loopWords = wordsOf (branch (-3) 6 :: (emptyTask ++
    (localSpace 1 :: (prepareTask ++ (call (-212) :: (reduceCount ++ [call (-20),back])))))) :=
  by decide +kernel

variable {parent : Nat} {count : Felt}

private theorem finishTask (code : Loaded m (b+656) finishWords)
    (small : b+1182 < PRIME) (frame : 2 ≤ f) (outer : parent < PRIME)
    (self : m (f+2) = some (Felt.ofNat' f)) (next : m a = some rc)
    (save : m (f-2) = some (Felt.ofNat' parent)) (resume : m (f-1) = some (Felt.ofNat' (b+801)))
    (run : RunIn m (InRange b 1182) k ⟨b+656,a+1,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+1) = some (Felt.ofNat' (f+19)) ∧ m (a+2) = some rc ∧
    ∃ l, k = l+6 ∧ RunIn m (InRange b 1182) l ⟨b+801,a+4,parent⟩ u := by
  rw [show finishWords = wordsOf (finalizeTask ++ [back]) by decide +kernel] at code
  obtain ⟨block,ret⟩ := loaded_appendCode.mp code
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := finalizeTask) (by decide) (by decide) block
    (fun i hi => by have : i < 6 := hi; exact ⟨by simp; omega, by simp; omega⟩) out
  obtain ⟨_,_,⟨x,d0,r0⟩,⟨y,d1,r1⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, Bool.false_eq_true, ↓reduceIte, ResOperand.eval,
    DerefOrImm.eval, Operation.apply] at d0 r0 d1 r1
  rw [readFp (j := f+2) (by omega), self, Option.bind_some, Option.map_some, Option.some.injEq] at r0
  rw [rdAp _ _ _ _ _ (a+1) (by omega), ← r0, show Felt.ofInt 19 = Felt.ofNat' 19 by rfl,
    ← Felt.ofNat'_add] at d0
  rw [rdAp _ _ _ _ _ a (by omega), next] at r1
  cases r1
  rw [rdAp _ _ _ _ _ (a+2) (by omega)] at d1
  change RunIn m _ l ⟨b+662,a+4,f⟩ u at tail
  obtain ⟨g,rfl⟩ : ∃ g, f = g+2 := ⟨f-2,by omega⟩
  obtain ⟨l,rfl,done⟩ := returning (pc := b+662) (f := g) (loaded_cons.mp ret).1 save resume
    tail ⟨by simp,by simp⟩ out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+801 < PRIME by omega),
    Nat.mod_eq_of_lt outer] at done
  have : finalizeTask.length = 5 := rfl
  exact ⟨d0,d1,l,by omega,done⟩

private theorem reduce (code : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (frame : 5 ≤ parent)
    (tasks : m (parent-3) = some count)
    (run : RunIn m (InRange b 1182) k ⟨b+801,a+4,parent⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+4) = m (parent-5) ∧ m (a+5) = m (parent-4) ∧ m (a+6) = some (count + Felt.ofInt (-1)) ∧
    m (a+7) = some (Felt.ofNat' parent) ∧ m (a+8) = some (Felt.ofNat' (b+807)) ∧
    ∃ l, k = l+4 ∧ RunIn m (InRange b 1182) l ⟨b+785,a+9,a+9⟩ u := by
  rw [loopBytes] at code
  have at791 := (loaded_appendCode.mp (loaded_cons.mp code).2).2
  have at799 := (loaded_appendCode.mp (loaded_cons.mp at791).2).2
  obtain ⟨block,more⟩ := loaded_appendCode.mp (loaded_cons.mp at799).2
  obtain ⟨holds,l,rfl,tail⟩ := run.asserts (code := reduceCount) (by decide) (by decide) block
    (fun i hi => by have : i < 4 := hi; exact ⟨by simp; omega,by simp; omega⟩) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,⟨z,d2,r2⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push,
    DerefOrImm.eval, Operation.apply] at d0 r0 d1 r1 d2 r2
  rw [readFp (j := parent-5) (by omega)] at r0
  rw [readFp (j := parent-4) (by omega)] at r1
  rw [readFp (j := parent-3) (by omega), tasks, Option.bind_some, Option.map_some, Option.some.injEq] at r2
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+5) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+6) (by omega), ← r2] at d2
  change RunIn m _ l ⟨b+805,a+7,parent⟩ u at tail
  obtain ⟨sv,ret,l,rfl,done⟩ := invoke (i := 805) (j := 785) (delta := -20)
    (by omega) (by decide) (by decide) (loaded_cons.mp more).1 ⟨by simp,by simp⟩ tail out
  have : reduceCount.length = 3 := rfl
  exact ⟨d0.trans r0.symm,d1.trans r1.symm,d2,sv,ret,l,by omega,done⟩

private theorem dispatch (loop : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (stack : a+10 < PRIME)
    (tasks : m (a+6) = some count) (more : count ≠ 0)
    (run : RunIn m (InRange b 1182) k ⟨b+785,a+9,a+9⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+10) = m (a+1) ∧ m (a+11) = m (a+2) ∧ m (a+13) = m (a+4) ∧ m (a+14) = m (a+5) ∧
    m (a+16) = some (Felt.ofNat' (a+9)) ∧ m (a+17) = some (Felt.ofNat' (b+801)) ∧
    ∃ l, k = 9+l ∧ RunIn m (InRange b 1182) l ⟨b+587,a+18,a+18⟩ u := by
  rw [loopBytes] at loop
  obtain ⟨jump,after⟩ := loaded_cons.mp loop
  obtain ⟨alloc,body⟩ := loaded_cons.mp (loaded_appendCode.mp after).2
  obtain ⟨block,send⟩ := loaded_appendCode.mp body
  obtain ⟨l,rfl,branchTail⟩ := branchAt (i := 785) (δ := 6) (off := -3) (by decide) jump
    ⟨by simp,by simp⟩ (by omega) ((readFp (by omega)).trans tasks) run out
  rw [ite_eq_right more] at branchTail
  obtain ⟨⟨i,j,t⟩,l,rfl,⟨v,hv,pc,ha,hf⟩,rest⟩ :=
    branchTail.stepAt ⟨by simp; omega,by simp⟩ out (ins := localSpace 1) (by decide) alloc
  change some (Felt.ofInt 1) = some v at hv
  cases hv
  change i = b+793 at pc
  change j = (a+10) % PRIME at ha
  rw [Nat.mod_eq_of_lt stack] at ha
  change t = a+9 at hf
  subst i j t
  obtain ⟨holds,l,rfl,tail⟩ := rest.asserts (code := prepareTask) (by decide) (by decide) block
    (fun i hi => by have : i < 6 := hi; exact ⟨by simp; omega,by simp; omega⟩) out
  obtain ⟨⟨x,d0,r0⟩,⟨y,d1,r1⟩,_,⟨z,d3,r3⟩,⟨v,d4,r4⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push]
    at d0 r0 d1 r1 d3 r3 d4 r4
  rw [readFp (j := a+1) (by omega)] at r0
  rw [readFp (j := a+2) (by omega)] at r1
  rw [readFp (j := a+4) (by omega)] at r3
  rw [readFp (j := a+5) (by omega)] at r4
  rw [rdAp _ _ _ _ _ (a+10) (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+11) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+13) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+14) (by omega)] at d4
  change RunIn m _ l ⟨b+799,a+16,a+9⟩ u at tail
  obtain ⟨sv,ret,l,rfl,done⟩ := invoke (i := 799) (j := 587) (delta := -212)
    (by omega) (by decide) (by decide) (loaded_cons.mp send).1 ⟨by simp,by simp⟩ tail out
  have : prepareTask.length = 6 := rfl
  exact ⟨d0.trans r0.symm,d1.trans r1.symm,d3.trans r3.symm,d4.trans r4.symm,sv,ret,l,
    by omega,done⟩

/-- The new loop frame stores both table pointers, the decremented count
and the return link. The recursive loop passes the validated return vector and its own new
range cursor to a following task. The two table arguments are copied too.
The next load starts at word 587, before its program hash is computed. -/
theorem next_frames (finish : Loaded m (b+656) finishWords) (loop : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (frame : 2 ≤ f) (outer : 5 ≤ parent ∧ parent < PRIME)
    (stack : a+10 < PRIME)
    (self : m (f+2) = some (Felt.ofNat' f)) (next : m a = some rc)
    (save : m (f-2) = some (Felt.ofNat' parent)) (resume : m (f-1) = some (Felt.ofNat' (b+801)))
    (tasks : m (parent-3) = some count) (more : count + Felt.ofInt (-1) ≠ 0)
    (run : RunIn m (InRange b 1182) k ⟨b+656,a+1,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+4) = m (parent-5) ∧ m (a+5) = m (parent-4) ∧
    m (a+6) = some (count + Felt.ofInt (-1)) ∧
    m (a+7) = some (Felt.ofNat' parent) ∧ m (a+8) = some (Felt.ofNat' (b+807)) ∧
    m (a+10) = some (Felt.ofNat' (f+19)) ∧ m (a+11) = some rc ∧
    m (a+13) = m (parent-5) ∧ m (a+14) = m (parent-4) ∧
    m (a+16) = some (Felt.ofNat' (a+9)) ∧ m (a+17) = some (Felt.ofNat' (b+801)) ∧
    ∃ l, k = 19+l ∧ RunIn m (InRange b 1182) l ⟨b+587,a+18,a+18⟩ u := by
  obtain ⟨vec,rc0,l,rfl,at801⟩ := finishTask finish small frame outer.2 self next save resume run out
  obtain ⟨names,sizes,left,prev,pc,l,rfl,at785⟩ := reduce loop small outer.1 tasks at801 out
  obtain ⟨d0,d1,d3,d4,sv,ret,l,cost,done⟩ := dispatch loop small stack left more at785 out
  exact ⟨names,sizes,left,prev,pc,d0.trans vec,d1.trans rc0,d3.trans names,d4.trans sizes,sv,ret,l,by omega,done⟩

/-- The recursive loop passes the validated return vector and its own new
range cursor to a following task. The two table arguments are copied too.
The next load starts at word 587, before its program hash is computed. -/
theorem next_task (finish : Loaded m (b+656) finishWords) (loop : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (frame : 2 ≤ f) (outer : 5 ≤ parent ∧ parent < PRIME)
    (stack : a+10 < PRIME)
    (self : m (f+2) = some (Felt.ofNat' f)) (next : m a = some rc)
    (save : m (f-2) = some (Felt.ofNat' parent)) (resume : m (f-1) = some (Felt.ofNat' (b+801)))
    (tasks : m (parent-3) = some count) (more : count + Felt.ofInt (-1) ≠ 0)
    (run : RunIn m (InRange b 1182) k ⟨b+656,a+1,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+10) = some (Felt.ofNat' (f+19)) ∧ m (a+11) = some rc ∧
    m (a+13) = m (parent-5) ∧ m (a+14) = m (parent-4) ∧
    m (a+16) = some (Felt.ofNat' (a+9)) ∧ m (a+17) = some (Felt.ofNat' (b+801)) ∧
    ∃ l, k = 19+l ∧ RunIn m (InRange b 1182) l ⟨b+587,a+18,a+18⟩ u := by
  exact (next_frames finish loop small frame outer stack self next save resume tasks more run out).2.2.2.2.2

/-- Word 612 initializes range check in a fresh task. -/
def carryWords : List Int := [0x400380027ff88009]

private abbrev carryInstruction : Instr :=
  ⟨.assertEq (fp 9) (.doubleDeref (fp (-8)) 2),false⟩

/-- Unlike the Pedersen and Poseidon rows, the task range input is copied
from the vector passed into the load without any intervening advance. -/
private theorem copy_range {previous : Nat} (code : Loaded m (b+612) carryWords)
    (frame : 8 ≤ f) (bound : previous < PRIME)
    (incoming : m (f-8) = some (Felt.ofNat' (previous)))
    (run : RunIn m (InRange b 1182) k ⟨b+612,a,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (f+9) = m (previous+2) := by
  rw [show carryWords = carryInstruction.words by decide +kernel] at code
  obtain ⟨_,_,_,⟨⟨x,d,r⟩,_⟩,_⟩ :=
    run.stepAt ⟨by simp,by simp⟩ out (ins := carryInstruction) (by decide) code
  rw [readFp (j := f+9) (by omega)] at d
  simp only [ResOperand.eval,readFp (j := f-8) (f := f) (i := -8) (by omega),incoming,
    Option.bind_some,Felt.val_ofNat',Nat.mod_eq_of_lt bound] at r
  rw [addr_eq (by omega),show (((previous : Nat) : Int) + 2).toNat = previous+2 by omega,
    Option.bind_some] at r
  exact d.trans r.symm

/-- Unlike the Pedersen and Poseidon rows, the task range input is copied
from the vector passed into the load without any intervening advance. -/
theorem carry {previous : Nat} (code : Loaded m (b+612) carryWords)
    (frame : 8 ≤ f) (bound : previous+19 < PRIME)
    (incoming : m (f-8) = some (Felt.ofNat' (previous+19)))
    (run : RunIn m (InRange b 1182) k ⟨b+612,a,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (f+9) = m (previous+21) := by
  exact copy_range code frame bound incoming run out

/-! ## First task in a simple-loader invocation -/

/-- Word 670 copies the provisional split into the initial vector. -/
def splitWords : List Int := [0x400b80007fff8003]

/-- Words 723–745. Prepare the loop arguments and call the task loop. -/
def setupWords : List Int := [
  0x1104800180018000, -717, 0x480680017fff8000, 0, 0x480680017fff8000, 0,
  0x480680017fff8000, -1, 0x1104800180018000, -724, 0x482480017fff8000, -3,
  0x482480017ff58000, 1, 0x480a7ff57fff8000, 0x48127ffd7fff8000,
  0x482480017ff28000, 12, 0x482480017ff18000, 23, 0x480280007ff38000,
  0x1104800180018000, 41]

private def dummy : List Instr := [
  ⟨.assertEq (ap 0) (.imm 0),true⟩,⟨.assertEq (ap 0) (.imm 0),true⟩,
  ⟨.assertEq (ap 0) (.imm (-1)),true⟩]

private def firstArgs : List Instr := [
  ⟨.assertEq (ap 0) (.binOp .add (ap (-1)) (.imm (-3))),true⟩,
  ⟨.assertEq (ap 0) (.binOp .add (ap (-11)) (.imm 1)),true⟩,
  push (-11),⟨.assertEq (ap 0) (.deref (ap (-3))),true⟩,
  ⟨.assertEq (ap 0) (.binOp .add (ap (-14)) (.imm 12)),true⟩,
  ⟨.assertEq (ap 0) (.binOp .add (ap (-15)) (.imm 23)),true⟩,
  ⟨.assertEq (ap 0) (.doubleDeref (fp (-13)) 0),true⟩]

private theorem setupBytes : setupWords = wordsOf (call (-717) :: (dummy ++
    (call (-724) :: (firstArgs ++ [call 41])))) := by decide +kernel

variable {g x : Nat} {output : Felt}

private theorem argumentsStart (start : m x = some (Felt.ofNat' g))
    (frame : 13 ≤ g) (ptr : m (g-13) = some output) (num : m output.val = some count)
    (holds : AssertsHold m firstArgs ⟨b+733,x+10,g⟩) :
    m (x+11) = some (Felt.ofNat' (g+1)) ∧ m (x+12) = m (g-11) ∧
    m (x+14) = some (Felt.ofNat' (g+12)) ∧ m (x+15) = some (Felt.ofNat' (g+23)) ∧
    m (x+16) = some count := by
  obtain ⟨_,⟨v,d1,r1⟩,⟨w,d2,r2⟩,_,⟨p,d4,r4⟩,⟨q,d5,r5⟩,⟨n,d6,r6⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push,
    DerefOrImm.eval, Operation.apply] at d1 r1 d2 r2 d4 r4 d5 r5 d6 r6
  rw [rdAp _ _ _ _ _ x (by omega),start,Option.bind_some,Option.map_some,Option.some.injEq] at r1 r4 r5
  rw [readFp (j := g-11) (by omega)] at r2
  rw [readFp (j := g-13) (by omega),ptr,Option.bind_some,read0,num] at r6
  cases r6
  rw [rdAp _ _ _ _ _ (x+11) (by omega), ← r1, show Felt.ofInt 1 = Felt.ofNat' 1 by rfl,
    ← Felt.ofNat'_add] at d1
  rw [rdAp _ _ _ _ _ (x+12) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (x+14) (by omega), ← r4, show Felt.ofInt 12 = Felt.ofNat' 12 by rfl,
    ← Felt.ofNat'_add] at d4
  rw [rdAp _ _ _ _ _ (x+15) (by omega), ← r5, show Felt.ofInt 23 = Felt.ofNat' 23 by rfl,
    ← Felt.ofNat'_add] at d5
  rw [rdAp _ _ _ _ _ (x+16) (by omega)] at d6
  exact ⟨d1,d2.trans r2.symm,d4,d5,d6⟩

/-- For a nonempty loop the first load receives the actual provisional
vector, the unmodified incoming range cursor and the two initializer tables.
This also identifies both table arguments in the parent loop frame. -/
theorem first_frames (code : Loaded m (b+723) setupWords)
    (helper : Loaded m (b+6) OsValidateFrame.apWords) (loop : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (frame : 13 ≤ g ∧ g < PRIME) (stack : x+20 < PRIME)
    (ptr : m (g-13) = some output) (num : m output.val = some count) (more : count ≠ 0)
    (run : RunIn m (InRange b 1182) k ⟨b+723,x,g⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (x+14) = some (Felt.ofNat' (g+12)) ∧ m (x+15) = some (Felt.ofNat' (g+23)) ∧
    m (x+16) = some count ∧ m (x+17) = some (Felt.ofNat' g) ∧ m (x+18) = some (Felt.ofNat' (b+746)) ∧
    m (x+20) = some (Felt.ofNat' (g+1)) ∧ m (x+21) = m (g-11) ∧
    m (x+23) = some (Felt.ofNat' (g+12)) ∧ m (x+24) = some (Felt.ofNat' (g+23)) ∧
    m (x+26) = some (Felt.ofNat' (x+19)) ∧ m (x+27) = some (Felt.ofNat' (b+801)) ∧
    ∃ l, k = 27+l ∧ RunIn m (InRange b 1182) l ⟨b+587,x+28,x+28⟩ u := by
  rw [setupBytes] at code
  obtain ⟨getFp,moreCode⟩ := loaded_cons.mp code
  obtain ⟨prev,at731⟩ := loaded_appendCode.mp moreCode
  obtain ⟨apCall,at733⟩ := loaded_cons.mp at731
  obtain ⟨args,send⟩ := loaded_appendCode.mp at733
  obtain ⟨sv,ret,l,rfl,body⟩ := invoke (i := 723) (j := 6) (delta := -717)
    (by omega) (by decide) (by decide) getFp ⟨by simp,by simp⟩ run out
  have h := helper
  rw [show OsValidateFrame.apWords = wordsOf [back, call (-1), get, back] by decide +kernel] at h
  obtain ⟨l,rfl,next⟩ := returning (pc := b+6) (loaded_cons.mp h).1 sv ret body ⟨by simp,by simp⟩ out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+723+2 < PRIME by omega),
    Nat.mod_eq_of_lt frame.2] at next
  change RunIn m _ l ⟨b+725,x+2,g⟩ u at next
  obtain ⟨_,l,rfl,rest⟩ := next.asserts (code := dummy) (by decide) (by decide) prev
    (fun i hi => by have : i < 6 := hi; exact ⟨by simp; omega, by simp; omega⟩) out
  change RunIn m _ l ⟨b+731,x+5,g⟩ u at rest
  obtain ⟨_,l,rfl,advance⟩ := capture (atPc := 731) (delta := -724) (by decide) (by decide)
    (by decide) apCall helper small (by omega) frame.2 rest out
  change RunIn m _ l ⟨b+733,x+10,g⟩ u at advance
  obtain ⟨holds,l,rfl,tail⟩ := advance.asserts (code := firstArgs) (by decide) (by decide) args
    (fun i hi => by have : i < 11 := hi; exact ⟨by simp; omega,by simp; omega⟩) out
  obtain ⟨vec,cur,names,sizes,tasks⟩ := argumentsStart sv frame.1 ptr num holds
  change RunIn m _ l ⟨b+744,x+17,g⟩ u at tail
  obtain ⟨⟨i,j,t⟩,l,rfl,⟨v,hv,first,pc,hp,ha,hf⟩,ready⟩ :=
    tail.stepAt ⟨by simp,by simp⟩ out (ins := call 41) (by decide) (loaded_cons.mp send).1
  change some (Felt.ofInt 41) = some v at hv
  cases hv
  change i = (b+785) % PRIME at hp
  rw [Nat.mod_eq_of_lt (by omega)] at hp
  change j = x+19 at ha
  change t = x+19 at hf
  subst i j t
  obtain ⟨d0,d1,d3,d4,old,ret2,l,cost,go⟩ :=
    dispatch (a := x+10) loop small (by omega) tasks more ready out
  have : dummy.length = 3 := rfl
  have : firstArgs.length = 7 := rfl
  exact ⟨names,sizes,tasks,first,pc,d0.trans vec,d1.trans cur,d3.trans names,d4.trans sizes,old,ret2,l,by omega,go⟩

/-- For a nonempty loop the first load receives the actual provisional
vector, the unmodified incoming range cursor and the two initializer tables.
Both saved frames are determined by the executed calls. -/
theorem first_task (code : Loaded m (b+723) setupWords)
    (helper : Loaded m (b+6) OsValidateFrame.apWords) (loop : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (frame : 13 ≤ g ∧ g < PRIME) (stack : x+20 < PRIME)
    (ptr : m (g-13) = some output) (num : m output.val = some count) (more : count ≠ 0)
    (run : RunIn m (InRange b 1182) k ⟨b+723,x,g⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (x+16) = some count ∧ m (x+17) = some (Felt.ofNat' g) ∧ m (x+18) = some (Felt.ofNat' (b+746)) ∧
    m (x+20) = some (Felt.ofNat' (g+1)) ∧ m (x+21) = m (g-11) ∧
    m (x+23) = some (Felt.ofNat' (g+12)) ∧ m (x+24) = some (Felt.ofNat' (g+23)) ∧
    m (x+26) = some (Felt.ofNat' (x+19)) ∧ m (x+27) = some (Felt.ofNat' (b+801)) ∧
    ∃ l, k = 27+l ∧ RunIn m (InRange b 1182) l ⟨b+587,x+28,x+28⟩ u := by
  exact (first_frames code helper loop small frame stack ptr num more run out).2.2

/-- The first task's range argument is the provisional split copied into the
initial vector by word 670 and then read at word 612. -/
theorem first_input (split : Loaded m (b+670) splitWords)
    (carryCode : Loaded m (b+612) carryWords) (bound : g+1 < PRIME)
    (vec : m (x+20) = some (Felt.ofNat' (g+1)))
    (init : RunIn m (InRange b 1182) k ⟨b+670,a,g⟩ u) (out : ¬InRange b 1182 u.pc)
    {l ap : Nat} {t : Registers}
    (load : RunIn m (InRange b 1182) l ⟨b+612,ap,x+28⟩ t) (away : ¬InRange b 1182 t.pc) :
    m (x+37) = m g := by
  let ins : Instr := ⟨.assertEq (fp 3) (.deref (fp 0)),false⟩
  rw [show splitWords = ins.words by decide +kernel] at split
  obtain ⟨_,_,_,⟨⟨y,d,r⟩,_⟩,_⟩ := init.stepAt ⟨by simp,by simp⟩ out (ins := ins) (by decide) split
  rw [readFp (j := g+3) (by omega)] at d
  change CellRef.read m ⟨b+670,a,g⟩ (fp 0) = some y at r
  rw [readFp (j := g) (by omega)] at r
  have eq := copy_range (f := x+28) (previous := g+1) carryCode (by omega) bound vec load away
  exact eq.trans (d.trans r.symm)

/-! ## Last task in a simple-loader invocation -/

/-- Words 663–664 perform the relocation equality check. -/
def relocateWords : List Int := [0x400b7ffd7fff7ffc, 0x208b7fff7fff7ffe]

/-- Words 746–751 set up the call and read the final range pointer. -/
def closingWords : List Int :=
  [0x480a80007fff8000, 0x48127ffd7fff8000, 0x1104800180018000, -85,
   0x40137ff97fff8022, 0x4802800280228000]

private def copyDone : List Instr := [push (-8),push (-7),push (-6)]
private def beforeMove : List Instr := [push 0,⟨.assertEq (ap 0) (.deref (ap (-3))),true⟩]
private def move : Instr := ⟨.assertEq (fp (-4)) (.deref (fp (-3))),false⟩
private def afterMove : List Instr := [
  ⟨.assertEq (fp 34) (.deref (ap (-7))),false⟩,
  ⟨.assertEq (ap 0) (.doubleDeref (fp 34) 2),true⟩]

variable {vec final : Felt}

private theorem empty (loop : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (bound : x+19 < PRIME)
    (ptr : m (a+1) = some vec) (cur : m (a+2) = some rc)
    (zero : m (a+6) = some 0) (old : m (a+7) = some (Felt.ofNat' (x+19)))
    (pc : m (a+8) = some (Felt.ofNat' (b+807)))
    (run : RunIn m (InRange b 1182) k ⟨b+785,a+9,a+9⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+9) = some vec ∧ m (a+10) = some rc ∧
    ∃ l, RunIn m (InRange b 1182) l ⟨b+807,a+12,x+19⟩ u := by
  rw [loopBytes] at loop
  obtain ⟨jump,after⟩ := loaded_cons.mp loop
  obtain ⟨last,_⟩ := loaded_appendCode.mp after
  rw [show emptyTask = copyDone ++ [back] by rfl] at last
  obtain ⟨block,ret790⟩ := loaded_appendCode.mp last
  obtain ⟨l,rfl,first⟩ := branchAt (i := 785) (δ := 6) (off := -3) (by decide) jump
    ⟨by simp,by simp⟩ (by omega) ((readFp (by omega)).trans zero) run out
  rw [ite_eq_left rfl] at first
  change RunIn m _ l ⟨b+787,a+9,a+9⟩ u at first
  obtain ⟨holds,l,rfl,tail⟩ := first.asserts (code := copyDone) (by decide) (by decide) block
    (fun i hi => by have : i < 3 := hi; exact ⟨by simp; omega, by simp; omega⟩) out
  obtain ⟨⟨v,d0,r0⟩,⟨y,d1,r1⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push] at d0 r0 d1 r1
  rw [readFp (j := a+1) (by omega),ptr] at r0
  rw [readFp (j := a+2) (by omega),cur] at r1
  cases r0; cases r1
  rw [rdAp _ _ _ _ _ (a+9) (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+10) (by omega)] at d1
  change RunIn m _ l ⟨b+790,a+12,a+9⟩ u at tail
  obtain ⟨l,rfl,rest⟩ := returning (pc := b+790) (f := a+7) (loaded_cons.mp ret790).1 old pc
    tail ⟨by simp,by simp⟩ out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+807 < PRIME by omega),
    Nat.mod_eq_of_lt bound] at rest
  exact ⟨d0,d1,l,rest⟩

/-- One return through word 807 pops a saved loop frame. The allocation
pointer and all three return values remain in place during unwinding. -/
theorem loop_return {pc : Nat} (loop : Loaded m (b+785) loopWords)
    (frame : g < PRIME) (bound : pc < PRIME)
    (save : m (x+17) = some (Felt.ofNat' g)) (ret : m (x+18) = some (Felt.ofNat' pc))
    (run : RunIn m (InRange b 1182) k ⟨b+807,a,x+19⟩ u) (out : ¬InRange b 1182 u.pc) :
    ∃ l, k = l+1 ∧ RunIn m (InRange b 1182) l ⟨pc,a,g⟩ u := by
  rw [loopBytes] at loop
  have at791 := (loaded_appendCode.mp (loaded_cons.mp loop).2).2
  have at799 := (loaded_appendCode.mp (loaded_cons.mp at791).2).2
  have at805 := (loaded_appendCode.mp (loaded_cons.mp at799).2).2
  have ret807 := (loaded_cons.mp (loaded_cons.mp at805).2).1
  obtain ⟨l,rfl,done⟩ := returning (pc := b+807) (f := x+17) ret807 save ret run ⟨by simp,by simp⟩ out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt frame] at done
  exact ⟨l,rfl,done⟩

/-- The simple loader checks that the provisional split is the returned
cursor, then reads the range endpoint of the returned vector. -/
theorem relocation (code : Loaded m (b+746) closingWords)
    (relocate : Loaded m (b+663) relocateWords)
    (small : b+1182 < PRIME) (frame : g < PRIME) (bound : f+19 < PRIME)
    (ptr : m (a+9) = some (Felt.ofNat' (f+19))) (cur : m (a+10) = some rc)
    (stop : m (f+21) = some final)
    (run : RunIn m (InRange b 1182) k ⟨b+746,a+12,g⟩ u) (out : ¬InRange b 1182 u.pc) :
    m g = some rc ∧ m (a+16) = some final ∧
    ∃ l, RunIn m (InRange b 1182) l ⟨b+752,a+17,g⟩ u := by
  rw [show closingWords = wordsOf (beforeMove ++ (call (-85) :: afterMove)) by decide +kernel] at code
  rw [show relocateWords = wordsOf [move,back] by decide +kernel] at relocate
  obtain ⟨block,at748⟩ := loaded_appendCode.mp code
  obtain ⟨send,last⟩ := loaded_cons.mp at748
  obtain ⟨holds,l,rfl,next⟩ := run.asserts (code := beforeMove) (by decide) (by decide) block
    (fun i hi => by have : i < 2 := hi; exact ⟨by simp; omega,by simp; omega⟩) out
  obtain ⟨⟨v,d0,r0⟩,⟨y,d1,r1⟩,-⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, push] at d0 r0 d1 r1
  rw [readFp (j := g) (by omega)] at r0
  rw [rdAp _ _ _ _ _ (a+10) (by omega),cur] at r1
  cases r1
  rw [rdAp _ _ _ _ _ (a+12) (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+13) (by omega)] at d1
  change RunIn m _ l ⟨b+748,a+14,g⟩ u at next
  obtain ⟨sv,ret,l,rfl,body⟩ := invoke (i := 748) (j := 663) (delta := -85)
    (by omega) (by decide) (by decide) send ⟨by simp,by simp⟩ next out
  obtain ⟨⟨i,j,t⟩,l,rfl,⟨⟨p,d,r⟩,hp,ha,hf⟩,rest⟩ :=
    body.stepAt ⟨by simp,by simp⟩ out (ins := move) (by decide) (loaded_cons.mp relocate).1
  change CellRef.read m ⟨b+663,a+16,a+16⟩ (fp (-3)) = some p at r
  rw [readFp (j := a+13) (by omega), d1] at r
  cases r
  rw [readFp (j := a+12) (by omega), d0] at d
  cases d
  change i = b+664 at hp
  change j = a+16 at ha
  change t = a+16 at hf
  subst i j t
  obtain ⟨l,rfl,tail⟩ := returning (pc := b+664) (f := a+14)
    (loaded_cons.mp (loaded_cons.mp relocate).2).1 sv ret rest ⟨by simp,by simp⟩ out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+748+2 < PRIME by omega),
    Nat.mod_eq_of_lt frame] at tail
  change RunIn m _ l ⟨b+750,a+16,g⟩ u at tail
  obtain ⟨finish,l,rfl,done⟩ := tail.asserts (code := afterMove) (by decide) (by decide) last
    (fun i hi => by have : i < 2 := hi; exact ⟨by simp; omega,by simp; omega⟩) out
  obtain ⟨⟨p,d2,r2⟩,⟨q,d3,r3⟩,-⟩ := finish
  simp only [Registers.afterAssert, incApBy, Bool.false_eq_true, ↓reduceIte, ResOperand.eval]
    at d2 r2 d3 r3
  rw [rdAp _ _ _ _ _ (a+9) (by omega),ptr] at r2
  cases r2
  rw [readFp (j := g+34) (by omega)] at d2
  rw [readFp (j := g+34) (by omega),d2,Option.bind_some,Felt.val_ofNat',Nat.mod_eq_of_lt bound,
    addr_eq (by omega),show (((f+19 : Nat) : Int)+2).toNat = f+21 by omega,Option.bind_some,stop] at r3
  cases r3
  rw [rdAp _ _ _ _ _ (a+16) (by omega)] at d3
  exact ⟨r0,d3,l,done⟩

/-- A remaining count of one reaches the empty branch. The returned vector
and cursor are determined before the first return through word 807. -/
theorem last_frame (finish : Loaded m (b+656) finishWords) (loop : Loaded m (b+785) loopWords)
    (small : b+1182 < PRIME) (bound : x+47 < PRIME)
    (one : m (x+16) = some 1)
    (old : m (x+26) = some (Felt.ofNat' (x+19))) (pc : m (x+27) = some (Felt.ofNat' (b+801)))
    (self : m (x+30) = some (Felt.ofNat' (x+28))) (next : m a = some rc)
    (run : RunIn m (InRange b 1182) k ⟨b+656,a+1,x+28⟩ u) (out : ¬InRange b 1182 u.pc) :
    m (a+9) = some (Felt.ofNat' (x+47)) ∧ m (a+10) = some rc ∧
    ∃ l, RunIn m (InRange b 1182) l ⟨b+807,a+12,x+19⟩ u := by
  obtain ⟨vec,cur,l,rfl,at801⟩ :=
    finishTask (parent := x+19) finish small (by omega) (by omega) self next old pc run out
  obtain ⟨_,_,left,old2,pc2,l,rfl,at785⟩ := reduce (parent := x+19) loop small (by omega) one at801 out
  rw [show (1 : Felt) + Felt.ofInt (-1) = 0 by decide +kernel] at left
  exact empty (x := x) loop small (by omega) vec cur left old2 pc2 at785 out

/-- A single task leaves the loop with no further tasks. Two returns and
the relocation instructions equate its original split to the validation
cursor and supply both inputs of the bit check at word 752. -/
theorem single_end (finish : Loaded m (b+656) finishWords) (loop : Loaded m (b+785) loopWords)
    (code : Loaded m (b+746) closingWords) (relocate : Loaded m (b+663) relocateWords)
    (small : b+1182 < PRIME) (frame : g < PRIME) (bound : x+47 < PRIME)
    (one : m (x+16) = some 1)
    (save : m (x+17) = some (Felt.ofNat' g)) (ret : m (x+18) = some (Felt.ofNat' (b+746)))
    (old : m (x+26) = some (Felt.ofNat' (x+19))) (pc : m (x+27) = some (Felt.ofNat' (b+801)))
    (self : m (x+30) = some (Felt.ofNat' (x+28))) (next : m a = some rc)
    (stop : m (x+49) = some final)
    (run : RunIn m (InRange b 1182) k ⟨b+656,a+1,x+28⟩ u) (out : ¬InRange b 1182 u.pc) :
    m g = some rc ∧ m (a+10) = some rc ∧ m (a+16) = some final ∧
    ∃ l, RunIn m (InRange b 1182) l ⟨b+752,a+17,g⟩ u := by
  obtain ⟨ptr,rc2,l,back⟩ := last_frame finish loop small bound one old pc self next run out
  obtain ⟨l,_,result⟩ := loop_return (x := x) loop frame (by omega) save ret back out
  obtain ⟨split,ended,rest⟩ := relocation (f := x+28) code relocate small frame (by omega)
    ptr rc2 stop result out
  exact ⟨split,rc2,ended,rest⟩

end HairyCairoSpec.Trust.OsLoaderSelect
