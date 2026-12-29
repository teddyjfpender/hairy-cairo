import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Trust.OsChain

/-! # The compiled builtin validator of the Starknet OS

Words 1382 through 1408 of the OS at sequencer commit `1e9fb7a3`.
`tools/check_os_snapshot.py` checks the word sequence against a fresh build.
`validation` reasons over the bit-level machine through `RunIn.asserts` and
`RunIn.stepAt`. It requires the words in memory, the input frame, address
bounds, a run and a final state outside the region. The pointer differences,
count locations, recursive calls and returned check pointer are conclusions.

This proves the validator's local part of O3 and O5. Binding the call sites to
the right vectors and widths, showing that *every* executed call passes here,
and placing the validator's reservation inside the OS prefix remain separate.
A count times a width is an equality in the field. It does not by itself
give a small count, a nondecreasing pointer, or the semantics of a builtin.
-/

namespace HairyCairoSpec.Trust.OsValidate

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- Signed presentation of the pinned 27 words. `Loaded` uses `Felt.ofInt`. -/
def words : List Int :=
  [0x48297ffb80007ffc, 0x48487ffd80007fff, 0x400280007ffa7fff, 0x482680017ffa8000, 1,
   0x208b7fff7fff7ffe, 0x20780017fff7ffd, 4, 0x480a7ff97fff8000, 0x208b7fff7fff7ffe,
   0x480a7ff97fff8000, 0x480280007ffa8000, 0x480280007ffb8000, 0x480280007ffc8000,
   0x1104800180018000, -14, 0x482680017ffa8000, 1, 0x482680017ffb8000, 1,
   0x482680017ffc8000, 1, 0x482680017ffd8000, -1, 0x1104800180018000, -18,
   0x208b7fff7fff7ffe]

private abbrev ap (i : Int) : CellRef := ⟨.ap, i⟩
private abbrev fp (i : Int) : CellRef := ⟨.fp, i⟩
private def back : Instr := ⟨.ret, false⟩
private def leaf : List Instr :=
  [⟨.assertEq (fp (-4)) (.binOp .add (ap 0) (.deref (fp (-5)))), true⟩,
   ⟨.assertEq (ap (-1)) (.binOp .mul (ap 0) (.deref (fp (-3)))), true⟩,
   ⟨.assertEq (ap (-1)) (.doubleDeref (fp (-6)) 0), false⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-6)) (.imm 1)), true⟩]

private def branch : Instr := ⟨.jnz (.imm 4) (fp (-3)), false⟩
private def copy : Instr := ⟨.assertEq (ap 0) (.deref (fp (-7))), true⟩
private def prepare : List Instr :=
  [copy, ⟨.assertEq (ap 0) (.doubleDeref (fp (-6)) 0), true⟩,
   ⟨.assertEq (ap 0) (.doubleDeref (fp (-5)) 0), true⟩,
   ⟨.assertEq (ap 0) (.doubleDeref (fp (-4)) 0), true⟩]
private def invoke (k : Int) : Instr := ⟨.call (.imm k) true, false⟩
private def advance : List Instr :=
  [⟨.assertEq (ap 0) (.binOp .add (fp (-6)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-5)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-4)) (.imm 1)), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp (-3)) (.imm (-1))), true⟩]

private theorem bytes :
    words = wordsOf (leaf ++ ([back, branch, copy, back] ++
      (prepare ++ (invoke (-14) :: (advance ++ [invoke (-18), back]))))) := by decide +kernel

variable {m : Memory} {b f k : Nat} {u : Registers} {inside : Nat → Prop}
variable {rc p q w old ret : Felt}

/-- The validator region is included in the run. The run can continue after returning. -/
def Region (inside : Nat → Prop) (b : Nat) : Prop := ∀ j, j < 27 → inside (b + j)

private theorem rdFp (pc a f : Nat) (o : Int) (n : Nat) (h : (f : Int) + o = n) :
    CellRef.read m ⟨pc, a, f⟩ ⟨.fp, o⟩ = m n := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]; congr 1; simp only [Option.bind_some]; congr 1; omega

private theorem read0 (x : Felt) : (addr x.val 0).bind m = m x.val := by
  rw [addr_eq (by omega)]; simp

private theorem returning {pc a : Nat} (loaded : Loaded m pc back.words)
    (save : m f = some old) (resume : m (f + 1) = some ret)
    (run : RunIn m inside k ⟨pc, a, f + 2⟩ u) (here : inside pc) (out : ¬inside u.pc) :
    ∃ l, k = l + 1 ∧ RunIn m inside l ⟨ret.val, a, old.val⟩ u := by
  obtain ⟨⟨x,y,z⟩, l, rfl, ⟨r, s, hr, hs, hpc, hap, hfp⟩, tail⟩ := run.stepAt here out (by decide) loaded
  rw [rdFp _ _ _ _ (f + 1) (by omega), resume] at hr
  rw [rdFp _ _ _ _ f (by omega), save] at hs
  cases hr; cases hs
  simp only at hpc hap hfp
  subst hpc hap hfp
  exact ⟨l, rfl, tail⟩

/-- `validate_builtin` (words 1382–1387) checks one quotient and returns
`rc + 1`. Neither division nor the quotient witness is assumed correct. -/
theorem validate_builtin (code : Loaded m b words) (region : Region inside b)
    (start : m f = some rc) (before : m (f + 1) = some p)
    (after : m (f + 2) = some q) (width : m (f + 3) = some w)
    (save : m (f + 4) = some old) (resume : m (f + 5) = some ret)
    (run : RunIn m inside k ⟨b, f + 6, f + 6⟩ u) (out : ¬inside u.pc) :
    (∃ c, m rc.val = some c ∧ q - p = c * w) ∧ m (f + 8) = some (rc + 1) ∧
      ∃ l, k = l + 5 ∧ RunIn m inside l ⟨ret.val, f + 9, old.val⟩ u := by
  rw [bytes, loaded_appendCode] at code
  obtain ⟨block, rest⟩ := code
  have done := (loaded_cons.mp (loaded_appendCode.mp rest).1).1
  obtain ⟨holds, l, rfl, tail⟩ := run.asserts (code := leaf) (by decide) (by decide) block
    (fun j hj => region j (by have : j < 5 := hj; omega)) out
  obtain ⟨⟨x, d1, r1⟩, ⟨y, d2, r2⟩, ⟨z, d3, r3⟩, ⟨v, d4, r4⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, ap, fp,
    ResOperand.eval, DerefOrImm.eval, Operation.apply, read0] at d1 r1 d2 r2 d3 r3 d4 r4
  rw [rdFp _ _ _ _ (f + 2) (by omega), after] at d1
  rw [rdFp _ _ _ _ (f + 1) (by omega), before, rdAp _ _ _ _ _ (f + 6) (by omega)] at r1
  rw [rdAp _ _ _ _ _ (f + 6) (by omega)] at d2
  rw [rdFp _ _ _ _ (f + 3) (by omega), width, rdAp _ _ _ _ _ (f + 7) (by omega)] at r2
  rw [rdAp _ _ _ _ _ (f + 7) (by omega)] at d3
  rw [rdFp _ _ _ _ f (by omega), start] at r3
  rw [rdAp _ _ _ _ _ (f + 8) (by omega)] at d4
  rw [rdFp _ _ _ _ f (by omega), start] at r4
  simp only [d2, d3, Option.bind_some, Option.some.injEq, Option.map_some] at r1 r2 r3 r4
  obtain ⟨j, hj, r⟩ := returning done save resume tail (region 5 (by decide)) out
  cases d1
  refine ⟨⟨z, r3, ?_⟩, ?_, j, ?_, r⟩
  · rw [← r1, ← r2]; grind
  · rw [← r4] at d4; exact d4
  · have : leaf.length = 4 := rfl
    omega

/-- The actual input frame, from `fp-7` through `fp-1`. The four addresses
are the count pointer and pointers to the old, new and width vectors. -/
structure Frame (m : Memory) (f : Nat) (rc p q w : Felt) (n : Nat) (old ret : Felt) : Prop where
  /-- The start of the count cells. -/
  start : m f = some rc
  /-- Start of the previous pointers. -/
  before : m (f + 1) = some p
  /-- Start of the new pointers. -/
  after : m (f + 2) = some q
  /-- Start of the instance sizes. -/
  widths : m (f + 3) = some w
  /-- Vector length. -/
  size : m (f + 4) = some (Felt.ofNat' n)
  /-- Saved frame pointer. -/
  save : m (f + 5) = some old
  /-- Return address. -/
  resume : m (f + 6) = some ret

/-- The equation for one row, using the supplied width, whichever it is. -/
def Row (m : Memory) (rc p q w : Felt) : Prop :=
  ∃ x y z c, m p.val = some x ∧ m q.val = some y ∧ m w.val = some z ∧
    m rc.val = some c ∧ y - x = c * z

variable {n : Nat}

/-- Accessing the paired vectors by an index in the field makes the absence
of a no-wrap assumption on these addresses explicit. -/
def Rows (m : Memory) (rc p q w : Felt) (n : Nat) : Prop :=
  ∀ i, i < n → Row m (rc + Felt.ofNat' i) (p + Felt.ofNat' i) (q + Felt.ofNat' i) (w + Felt.ofNat' i)

private theorem shifted (x : Felt) (i : Nat) : x + Felt.ofNat' (i+1) = x + 1 + Felt.ofNat' i := by
  rw [Nat.add_comm, Felt.ofNat'_add, ← Felt.add_assoc']; rfl

private theorem rows_cons (one : Row m rc p q w)
    (many : Rows m (rc+1) (p+1) (q+1) (w+1) n) : Rows m rc p q w (n+1) := by
  intro i hi
  cases i with
  | zero => simpa only [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero] using one
  | succ i =>
    simp only [shifted]
    exact many i (Nat.lt_of_succ_lt_succ hi)

private theorem test (code : Loaded m b words) (region : Region inside b)
    (small : b + 27 < PRIME) (size : m (f+4) = some (Felt.ofNat' n)) (count : n < PRIME)
    (run : RunIn m inside k ⟨b+6, f+7, f+7⟩ u) (out : ¬inside u.pc) :
    ∃ l, k = l + 1 ∧ RunIn m inside l ⟨if n = 0 then b+8 else b+10, f+7, f+7⟩ u := by
  rw [bytes, loaded_appendCode] at code
  have start := (loaded_cons.mp (loaded_appendCode.mp code.2).1).2
  have loaded := (loaded_cons.mp start).1
  obtain ⟨⟨x,y,z⟩, l, rfl, ⟨v, hv, zero, nonzero, hap, hfp⟩, tail⟩ :=
    run.stepAt (region 6 (by decide)) out (by decide) loaded
  simp only [fp] at hv
  rw [rdFp _ _ _ _ (f+4) (by omega), size, Option.some.injEq] at hv
  subst hv
  change y = f+7 at hap
  change z = f+7 at hfp
  subst hap hfp
  refine ⟨l, rfl, ?_⟩
  split
  · rename_i h
    subst n
    rw [show x = b+8 from zero rfl] at tail
    exact tail
  · rename_i h
    have ne : Felt.ofNat' n ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt count] at this
      exact h this
    obtain ⟨v, hv, pc⟩ := nonzero ne
    simp only [DerefOrImm.eval, Option.some.injEq] at hv
    subst hv
    have eq : x = b+10 := by
      change x = (b+6 + 4) % PRIME at pc
      rw [pc, Nat.mod_eq_of_lt (by omega)]
    rw [eq] at tail
    exact tail

private theorem empty (code : Loaded m b words) (region : Region inside b)
    (frame : Frame m f rc p q w 0 old ret)
    (run : RunIn m inside k ⟨b+8, f+7, f+7⟩ u) (out : ¬inside u.pc) :
    m (f+7) = some rc ∧ ∃ l, k = l + 2 ∧ RunIn m inside l ⟨ret.val, f+8, old.val⟩ u := by
  rw [bytes, loaded_appendCode] at code
  have start := (loaded_cons.mp (loaded_appendCode.mp code.2).1).2
  obtain ⟨lc, rest⟩ := loaded_cons.mp (loaded_cons.mp start).2
  obtain ⟨⟨x,y,z⟩, l, rfl, ⟨⟨v, hv, hr⟩, hpc, hap, hfp⟩, tail⟩ :=
    run.stepAt (region 8 (by decide)) out (by decide) lc
  change x = b+9 at hpc
  change y = f+8 at hap
  change z = f+7 at hfp
  subst hpc hap hfp
  change CellRef.read m _ ⟨.ap, 0⟩ = some v at hv
  change CellRef.read m _ ⟨.fp, -7⟩ = some v at hr
  rw [rdFp _ _ _ _ f (by omega), frame.start] at hr
  cases hr
  rw [rdAp _ _ _ _ _ (f+7) (by omega)] at hv
  obtain ⟨j, rfl, more⟩ := returning (loaded_cons.mp rest).1 frame.save frame.resume tail (region 9 (by decide)) out
  exact ⟨hv, j, rfl, more⟩

private theorem arguments (code : Loaded m b words) (region : Region inside b)
    (frame : Frame m f rc p q w n old ret)
    (run : RunIn m inside k ⟨b+10, f+7, f+7⟩ u) (out : ¬inside u.pc) :
    ∃ x y z l, m p.val = some x ∧ m q.val = some y ∧ m w.val = some z ∧
      m (f+7) = some rc ∧ m (f+8) = some x ∧ m (f+9) = some y ∧ m (f+10) = some z ∧
      k = l + 4 ∧ RunIn m inside l ⟨b+14, f+11, f+7⟩ u := by
  rw [bytes, loaded_appendCode] at code
  have loaded := (loaded_appendCode.mp (loaded_appendCode.mp code.2).2).1
  obtain ⟨holds, l, rfl, tail⟩ := run.asserts (code := prepare) (by decide) (by decide) loaded
    (fun j hj => by have : j < 4 := hj; exact Nat.add_assoc b 10 j ▸ region (10+j) (by omega)) out
  obtain ⟨⟨v, d1, r1⟩, ⟨x, d2, r2⟩, ⟨y, d3, r3⟩, ⟨z, d4, r4⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, copy, ap, fp, ResOperand.eval, read0] at d1 r1 d2 r2 d3 r3 d4 r4
  rw [rdFp _ _ _ _ f (by omega), frame.start] at r1
  cases r1
  rw [rdFp _ _ _ _ (f+1) (by omega), frame.before, Option.bind_some] at r2
  rw [rdFp _ _ _ _ (f+2) (by omega), frame.after, Option.bind_some] at r3
  rw [rdFp _ _ _ _ (f+3) (by omega), frame.widths, Option.bind_some] at r4
  rw [rdAp _ _ _ _ _ (f+7) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (f+8) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (f+9) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (f+10) (by omega)] at d4
  exact ⟨x, y, z, l, r2, r3, r4, d1, d2, d3, d4, Nat.add_comm _ _, tail⟩

private theorem leafCall (code : Loaded m b words) (region : Region inside b)
    (small : b + 27 < PRIME) (stack : f+7 < PRIME)
    (frame : Frame m f rc p q w n old ret)
    (run : RunIn m inside k ⟨b+10, f+7, f+7⟩ u) (out : ¬inside u.pc) :
    Row m rc p q w ∧ m (f+15) = some (rc+1) ∧
      ∃ l, k = l + 10 ∧ RunIn m inside l ⟨b+16, f+16, f+7⟩ u := by
  obtain ⟨x,y,z,l,xm,ym,zm,r1,r2,r3,r4,rfl,rest⟩ := arguments code region frame run out
  have loaded := code
  rw [bytes, loaded_appendCode] at loaded
  have call := (loaded_cons.mp (loaded_appendCode.mp (loaded_appendCode.mp loaded.2).2).2).1
  obtain ⟨⟨i,j,h⟩, m', rfl, ⟨v, hv, save, resume, pc, a, g⟩, tail⟩ :=
    rest.stepAt (region 14 (by decide)) out (by decide) call
  simp only [DerefOrImm.eval, Option.some.injEq] at hv
  subst hv
  simp only [jumpTarget, ↓reduceIte] at pc
  change i = (b + 14 + (Felt.ofInt (-14)).val) % PRIME at pc
  rw [show (Felt.ofInt (-14)).val = PRIME - 14 by decide +kernel] at pc
  have pos : i = b := by
    rw [pc, show b+14+(PRIME-14) = b+PRIME by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  change j = f+13 at a
  change h = f+13 at g
  change m (f+11) = some (Felt.ofNat' (f+7)) at save
  change m (f+12) = some (Felt.ofNat' (b+16)) at resume
  rw [pos,a,g] at tail
  obtain ⟨⟨c, mc, eq⟩, next, t, rfl, follow⟩ := validate_builtin code region r1 r2 r3 r4 save resume tail out
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt stack, Nat.mod_eq_of_lt (show b+16 < PRIME by omega)] at follow
  exact ⟨⟨x,y,z,c,xm,ym,zm,mc,eq⟩, next, t, by omega, follow⟩

private theorem progress (code : Loaded m b words) (region : Region inside b)
    (small : b + 27 < PRIME) (frame : Frame m f rc p q w (n+1) old ret)
    (next : m (f+15) = some (rc+1))
    (run : RunIn m inside k ⟨b+16, f+16, f+7⟩ u) (out : ¬inside u.pc) :
    Frame m (f+15) (rc+1) (p+1) (q+1) (w+1) n (Felt.ofNat' (f+7)) (Felt.ofNat' (b+26)) ∧
      ∃ l, k = l + 5 ∧ RunIn m inside l ⟨b+6, f+22, f+22⟩ u := by
  rw [bytes, loaded_appendCode] at code
  have start := (loaded_cons.mp (loaded_appendCode.mp (loaded_appendCode.mp code.2).2).2).2
  obtain ⟨loaded, rest⟩ := loaded_appendCode.mp start
  obtain ⟨holds, l, rfl, tail⟩ := run.asserts (code := advance) (by decide) (by decide) loaded
    (fun j hj => by have : j < 8 := hj; exact Nat.add_assoc b 16 j ▸ region (16+j) (by omega)) out
  obtain ⟨⟨v, d1, r1⟩, ⟨x, d2, r2⟩, ⟨y, d3, r3⟩, ⟨z, d4, r4⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ap, fp, ResOperand.eval,
    DerefOrImm.eval, Operation.apply] at d1 r1 d2 r2 d3 r3 d4 r4
  rw [rdFp _ _ _ _ (f+1) (by omega), frame.before] at r1
  rw [rdFp _ _ _ _ (f+2) (by omega), frame.after] at r2
  rw [rdFp _ _ _ _ (f+3) (by omega), frame.widths] at r3
  rw [rdFp _ _ _ _ (f+4) (by omega), frame.size] at r4
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at r1 r2 r3 r4
  rw [rdAp _ _ _ _ _ (f+16) (by omega), ← r1] at d1
  rw [rdAp _ _ _ _ _ (f+17) (by omega), ← r2] at d2
  rw [rdAp _ _ _ _ _ (f+18) (by omega), ← r3] at d3
  rw [rdAp _ _ _ _ _ (f+19) (by omega), ← r4, Felt.ofNat'_add, Felt.add_assoc',
    show Felt.ofNat' 1 + Felt.ofInt (-1) = 0 by decide +kernel, Fin.add_zero] at d4
  change RunIn m inside l ⟨b+24, f+20, f+7⟩ u at tail
  obtain ⟨⟨i,j,h⟩, m', rfl, ⟨t, ht, save, resume, pc, a, g⟩, follow⟩ :=
    tail.stepAt (region 24 (by decide)) out (by decide) (loaded_cons.mp rest).1
  simp only [DerefOrImm.eval, Option.some.injEq] at ht
  subst ht
  simp only [jumpTarget, ↓reduceIte] at pc
  change i = (b + 24 + (Felt.ofInt (-18)).val) % PRIME at pc
  rw [show (Felt.ofInt (-18)).val = PRIME - 18 by decide +kernel] at pc
  have pos : i = b+6 := by
    rw [pc, show b+24+(PRIME-18) = b+6+PRIME by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  change j = f+22 at a
  change h = f+22 at g
  subst pos a g
  refine ⟨⟨next,d1,d2,d3,d4,save,resume⟩, m', ?_, follow⟩
  have : advance.length = 4 := rfl
  omega

/-- **All entries of the compiled loop.** For any length represented by
the ABI, every run that reaches an outside PC from the validator yields
one count per row, with no omissions. It advances the check pointer by
`n`, restores the caller's frame and consumes exactly `17*n+3` steps
before returning. A suffix of the original run can follow that return.
The bounds here keep code and saved frame addresses representable. -/
theorem validation (code : Loaded m b words) (region : Region inside b)
    (small : b + 27 < PRIME) (stack : f+7+15*n < PRIME) (count : n < PRIME)
    (frame : Frame m f rc p q w n old ret)
    (run : RunIn m inside k ⟨b+6, f+7, f+7⟩ u) (out : ¬inside u.pc) :
    Rows m rc p q w n ∧ m (f+7+15*n) = some (rc + Felt.ofNat' n) ∧
      ∃ l, k = 17*n+3+l ∧ RunIn m inside l ⟨ret.val, f+7+15*n+1, old.val⟩ u := by
  induction n generalizing f rc p q w old ret k with
  | zero =>
    obtain ⟨l, rfl, tail⟩ := test code region small frame.size count run out
    obtain ⟨result, j, rfl, rest⟩ := empty code region frame tail out
    refine ⟨fun i hi => False.elim (Nat.not_lt_zero i hi), ?_, j, by omega, rest⟩
    rw [show Felt.ofNat' 0 = 0 by rfl, Fin.add_zero]
    exact result
  | succ n ih =>
    obtain ⟨l, rfl, tail⟩ := test code region small frame.size count run out
    obtain ⟨row, next, l, rfl, rest⟩ := leafCall code region small (by omega) frame tail out
    obtain ⟨recur, l, rfl, more⟩ := progress code region small frame next rest out
    obtain ⟨rows, value, j, rfl, last⟩ := ih (f := f+15) (by omega) (by omega) recur more
    rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (show f+7 < PRIME by omega),
      Nat.mod_eq_of_lt (show b+26 < PRIME by omega)] at last
    have endCode := code
    rw [bytes, loaded_appendCode] at endCode
    have at16 := (loaded_cons.mp (loaded_appendCode.mp (loaded_appendCode.mp endCode.2).2).2).2
    have retCode := (loaded_cons.mp (loaded_cons.mp (loaded_appendCode.mp at16).2).2).1
    obtain ⟨h, rfl, follow⟩ :=
      returning retCode frame.save frame.resume last (region 26 (by decide)) out
    rw [show f+7+15*(n+1) = f+15+7+15*n by omega, shifted]
    exact ⟨rows_cons row rows, value, h, by omega, follow⟩

/-! ## `update_builtin_ptrs`, from the return of `select_builtins` -/

/-- The update suffix, words 1512–1528. -/
def updateWords : List Int :=
  [0x480a7ff87fff8000, 0x480a7ffa7fff8000, 0x480a80007fff8000, 0x480280017ff98000,
   0x480680017fff8000, 10, 0x1104800180018000, -130, 0x4802800a7ffa8000,
   0x4002800a80007fff, 0x4802800b7ffa8000, 0x4002800b80007fff, 0x4802800c7ffa8000,
   0x4002800c80007fff, 0x48127ffc7fff8000, 0x480a80007fff8000, 0x208b7fff7fff7ffe]

private def setup : List Instr :=
  [⟨.assertEq (ap 0) (.deref (fp (-8))), true⟩,
   ⟨.assertEq (ap 0) (.deref (fp (-6))), true⟩,
   ⟨.assertEq (ap 0) (.deref (fp 0)), true⟩,
   ⟨.assertEq (ap 0) (.doubleDeref (fp (-7)) 1), true⟩,
   ⟨.assertEq (ap 0) (.imm 10), true⟩]

private def finish : List Instr :=
  [⟨.assertEq (ap 0) (.doubleDeref (fp (-6)) 10), true⟩,
   ⟨.assertEq (ap (-1)) (.doubleDeref (fp 0) 10), false⟩,
   ⟨.assertEq (ap 0) (.doubleDeref (fp (-6)) 11), true⟩,
   ⟨.assertEq (ap (-1)) (.doubleDeref (fp 0) 11), false⟩,
   ⟨.assertEq (ap 0) (.doubleDeref (fp (-6)) 12), true⟩,
   ⟨.assertEq (ap (-1)) (.doubleDeref (fp 0) 12), false⟩,
   ⟨.assertEq (ap 0) (.deref (ap (-4))), true⟩,
   ⟨.assertEq (ap 0) (.deref (fp 0)), true⟩]

private theorem updateBytes :
    updateWords = wordsOf (setup ++ (invoke (-130) :: (finish ++ [back]))) := by decide +kernel

variable {a : Nat} {params : Felt}

private theorem enter (code : Loaded m (b+130) updateWords)
    (here : ∀ j, 130 ≤ j → j < 147 → inside (b+j)) (small : b+147 < PRIME)
    (start : m f = some rc) (table : m (f+1) = some params)
    (before : m (f+2) = some p) (candidate : m (f+8) = some q)
    (sizes : m (params.val+1) = some w)
    (run : RunIn m inside k ⟨b+130, a, f+8⟩ u) (out : ¬inside u.pc) :
    Frame m a rc p q w 10 (Felt.ofNat' (f+8)) (Felt.ofNat' (b+138)) ∧
      ∃ l, k = l+6 ∧ RunIn m inside l ⟨b+6, a+7, a+7⟩ u := by
  rw [updateBytes, loaded_appendCode] at code
  obtain ⟨holds, l, rfl, tail⟩ := run.asserts (code := setup) (by decide) (by decide) code.1
    (fun j hj => by have : j < 6 := hj; exact Nat.add_assoc b 130 j ▸ here (130+j) (by omega) (by omega)) out
  obtain ⟨⟨v,d0,r0⟩, ⟨x,d1,r1⟩, ⟨y,d2,r2⟩, ⟨z,d3,r3⟩, ⟨c,d4,r4⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ap, fp, ResOperand.eval,
    Option.some.injEq] at d0 r0 d1 r1 d2 r2 d3 r3 d4 r4
  rw [rdFp _ _ _ _ f (by omega), start] at r0
  rw [rdFp _ _ _ _ (f+2) (by omega), before] at r1
  rw [rdFp _ _ _ _ (f+8) (by omega), candidate] at r2
  rw [rdFp _ _ _ _ (f+1) (by omega), table, Option.bind_some, addr_pc_one, Option.bind_some, sizes] at r3
  cases r0; cases r1; cases r2; cases r3; subst r4
  rw [rdAp _ _ _ _ _ a (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+1) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+2) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (a+3) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at d4
  change RunIn m inside l ⟨b+136, a+5, f+8⟩ u at tail
  obtain ⟨⟨i,j,h⟩, l, rfl, ⟨t, ht, save, resume, pc, ha, hf⟩, follow⟩ :=
    tail.stepAt (here 136 (by decide) (by decide)) out (by decide) (loaded_cons.mp code.2).1
  simp only [DerefOrImm.eval, Option.some.injEq] at ht
  subst ht
  simp only [jumpTarget, ↓reduceIte] at pc
  change i = (b + 136 + (Felt.ofInt (-130)).val) % PRIME at pc
  rw [show (Felt.ofInt (-130)).val = PRIME - 130 by decide +kernel] at pc
  have pos : i = b+6 := by
    rw [pc, show b+136+(PRIME-130) = b+6+PRIME by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  change j = a+7 at ha
  change h = a+7 at hf
  rw [pos,ha,hf] at follow
  refine ⟨⟨d0,d1,d2,d3,d4,save,resume⟩, l, ?_, follow⟩
  have : setup.length = 5 := rfl
  omega

/-- The compiled suffix after the subset-selection helper always validates
all ten rows, even when no builtin was selected. Its two returned cells are
the check pointer advanced by ten and the validated vector. -/
theorem update (validator : Loaded m b words) (code : Loaded m (b+130) updateWords)
    (region : Region inside b) (here : ∀ j, 130 ≤ j → j < 147 → inside (b+j))
    (small : b+147 < PRIME) (stack : a+157 < PRIME) (fpBound : f+8 < PRIME)
    (start : m f = some rc) (table : m (f+1) = some params)
    (before : m (f+2) = some p) (candidate : m (f+8) = some q)
    (sizes : m (params.val+1) = some w)
    (save : m (f+6) = some old) (resume : m (f+7) = some ret)
    (run : RunIn m inside k ⟨b+130, a, f+8⟩ u) (out : ¬inside u.pc) :
    Rows m rc p q w 10 ∧ m (a+161) = some (rc + 10) ∧ m (a+162) = some q ∧
      ∃ l, k = l+188 ∧ RunIn m inside l ⟨ret.val, a+163, old.val⟩ u := by
  obtain ⟨frame, l, rfl, tail⟩ := enter code here small start table before candidate sizes run out
  obtain ⟨rows, value, l, rfl, rest⟩ :=
    validation validator region (by omega) stack (by decide) frame tail out
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt fpBound,
    Nat.mod_eq_of_lt (show b+138 < PRIME by omega)] at rest
  rw [updateBytes, loaded_appendCode] at code
  obtain ⟨block, retBlock⟩ := loaded_appendCode.mp (loaded_cons.mp code.2).2
  change RunIn m inside l ⟨b+138, a+158, f+8⟩ u at rest
  obtain ⟨holds, l, rfl, returnRun⟩ := rest.asserts (code := finish) (by decide) (by decide) block
    (fun j hj => by have : j < 8 := hj; exact Nat.add_assoc b 138 j ▸ here (138+j) (by omega) (by omega)) out
  obtain ⟨-, -, -, -, -, -, ⟨x,d1,r1⟩, ⟨y,d2,r2⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, ap, fp, ResOperand.eval] at d1 d2 r1 r2
  rw [rdAp _ _ _ _ _ (a+157) (by omega), show m (a+157) = some (rc + 10) from value] at r1
  rw [rdFp _ _ _ _ (f+8) (by omega), candidate] at r2
  cases r1; cases r2
  rw [rdAp _ _ _ _ _ (a+161) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+162) (by omega)] at d2
  obtain ⟨j, rfl, more⟩ := returning (loaded_cons.mp retBlock).1 save resume returnRun
    (here 146 (by decide) (by decide)) out
  refine ⟨rows, d1, d2, j, ?_, more⟩
  have : finish.length = 8 := rfl
  omega


/-! ## Binding the widths to the initializer and the counts to the OS prefix -/

/-- Ten immediate assertions from `get_builtin_params`, words 1474–1493. -/
def widthWords : List Int :=
  [0x400780017fff800b, 3,
   0x400780017fff800c, 1,
   0x400780017fff800d, 2,
   0x400780017fff800e, 5,
   0x400780017fff800f, 7,
   0x400780017fff8010, 6,
   0x400780017fff8011, 3,
   0x400780017fff8012, 1,
   0x400780017fff8013, 7,
   0x400780017fff8014, 7]

private def initializer : List Instr :=
  [⟨.assertEq (fp 11) (.imm 3), false⟩,
   ⟨.assertEq (fp 12) (.imm 1), false⟩,
   ⟨.assertEq (fp 13) (.imm 2), false⟩,
   ⟨.assertEq (fp 14) (.imm 5), false⟩,
   ⟨.assertEq (fp 15) (.imm 7), false⟩,
   ⟨.assertEq (fp 16) (.imm 6), false⟩,
   ⟨.assertEq (fp 17) (.imm 3), false⟩,
   ⟨.assertEq (fp 18) (.imm 1), false⟩,
   ⟨.assertEq (fp 19) (.imm 7), false⟩,
   ⟨.assertEq (fp 20) (.imm 7), false⟩]

/-- Instance sizes, in the order of `SelectableBuiltins`. -/
def widthAt (i : Nat) : Nat := [3,1,2,5,7,6,3,1,7,7].getD i 0

/-- The width vector consumed by `update`. -/
def Widths (m : Memory) (w : Felt) : Prop :=
  ∀ i, i < 10 → m (w + Felt.ofNat' i).val = some (Felt.ofNat' (widthAt i))

/-- The constants in the compiled initializer suffice for the widths.
The caller still has to pass the pointer to this table to `update`. -/
theorem width_table (code : Loaded m b widthWords) (room : f + 20 < PRIME)
    (here : ∀ j, j < 20 → inside (b+j))
    (run : RunIn m inside k ⟨b,a,f⟩ u) (out : ¬inside u.pc) :
    Widths m (Felt.ofNat' (f+11)) := by
  rw [show widthWords = wordsOf initializer by decide +kernel] at code
  obtain ⟨holds, -⟩ := run.asserts (code := initializer) (by decide) (by decide) code (fun j hj => here j hj) out
  obtain ⟨⟨x0,d0,r0⟩, ⟨x1,d1,r1⟩, ⟨x2,d2,r2⟩, ⟨x3,d3,r3⟩, ⟨x4,d4,r4⟩, ⟨x5,d5,r5⟩, ⟨x6,d6,r6⟩, ⟨x7,d7,r7⟩, ⟨x8,d8,r8⟩, ⟨x9,d9,r9⟩, -⟩ := holds
  intro i hi
  rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change some (Felt.ofInt 3) = some x0 at r0
    cases r0
    rw [rdFp _ _ _ _ (f+11) (by omega)] at d0
    exact d0
  · change some (Felt.ofInt 1) = some x1 at r1
    cases r1
    rw [rdFp _ _ _ _ (f+12) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d1
    exact d1
  · change some (Felt.ofInt 2) = some x2 at r2
    cases r2
    rw [rdFp _ _ _ _ (f+13) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d2
    exact d2
  · change some (Felt.ofInt 5) = some x3 at r3
    cases r3
    rw [rdFp _ _ _ _ (f+14) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d3
    exact d3
  · change some (Felt.ofInt 7) = some x4 at r4
    cases r4
    rw [rdFp _ _ _ _ (f+15) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d4
    exact d4
  · change some (Felt.ofInt 6) = some x5 at r5
    cases r5
    rw [rdFp _ _ _ _ (f+16) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d5
    exact d5
  · change some (Felt.ofInt 3) = some x6 at r6
    cases r6
    rw [rdFp _ _ _ _ (f+17) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d6
    exact d6
  · change some (Felt.ofInt 1) = some x7 at r7
    cases r7
    rw [rdFp _ _ _ _ (f+18) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d7
    exact d7
  · change some (Felt.ofInt 7) = some x8 at r8
    cases r8
    rw [rdFp _ _ _ _ (f+19) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d8
    exact d8
  · change some (Felt.ofInt 7) = some x9 at r9
    cases r9
    rw [rdFp _ _ _ _ (f+20) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d9
    exact d9

/-- Indices into the validator arrays. The seven-cell modular headers have
slots here. This does not supply their `BatchContract`. -/
def index : Kind → Nat
  | .pedersen => 0
  | .bitwise => 3
  | .ecOp => 4
  | .poseidon => 5
  | .rc96 => 7
  | .addMod => 8
  | .mulMod => 9

/-- The whole ten-cell reservation fits in the OS prefix. This asks for
its endpoints only, and no facts about values in the reservation. -/
def Reserved (r : OsRange) (rc : Felt) : Prop :=
  r.received.val ≤ rc.val ∧ rc.val + 10 ≤ r.split.val

variable {r : OsRange} {x y : Felt}

private theorem counted {i : Nat} (slot : i < 10) (rows : Rows m rc p q w 10)
    (sizes : Widths m w) (reservation : Reserved r rc)
    (before : m (p + Felt.ofNat' i).val = some x)
    (after : m (q + Felt.ofNat' i).val = some y) :
    (∃ c, m (rc.val+i) = some c ∧ y - x = c * Felt.ofNat' (widthAt i)) ∧
    r.received.val ≤ rc.val+i ∧ rc.val+i < r.split.val := by
  obtain ⟨a,b,z,c,ha,hb,hz,hc,eq⟩ := rows i slot
  obtain ⟨lo,hi⟩ := reservation
  have := r.split.isLt
  rw [before] at ha
  rw [after] at hb
  rw [sizes i slot] at hz
  cases ha; cases hb; cases hz
  rw [Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (show i < PRIME by omega),
    Nat.mod_eq_of_lt (by omega)] at hc
  exact ⟨⟨c,hc,eq⟩,by omega,by omega⟩

/-- O3 and the count location of O5 for the range-check row, including
when the contract has no corresponding slot of its own. -/
theorem range_at (rows : Rows m rc p q w 10) (sizes : Widths m w) (reservation : Reserved r rc)
    (before : m (p+1).val = some x) (after : m (q+1).val = some y) :
    m (rc.val+1) = some (y - x) ∧ r.received.val ≤ rc.val+1 ∧ rc.val+1 < r.split.val := by
  obtain ⟨⟨c,hc,eq⟩,inPrefix⟩ := counted (i := 1) (by decide) rows sizes reservation before after
  rw [show Felt.ofNat' (widthAt 1) = 1 by decide, Fin.mul_one] at eq
  exact ⟨by rw [eq]; exact hc, inPrefix⟩

/-- O3 and the count location of O5 for any other tracked header. A modular
pointer difference still says nothing about the rows of a batch. -/
theorem other_at (K : Kind) (rows : Rows m rc p q w 10) (sizes : Widths m w)
    (reservation : Reserved r rc)
    (before : m (p + Felt.ofNat' (index K)).val = some x)
    (after : m (q + Felt.ofNat' (index K)).val = some y) :
    (∃ c, m (rc.val + index K) = some c ∧ y - x = c * Felt.ofNat' K.width) ∧
    r.received.val ≤ rc.val + index K ∧ rc.val + index K < r.split.val := by
  have hw : widthAt (index K) = K.width := by cases K <;> decide
  rw [← hw]
  exact counted (by cases K <;> decide) rows sizes reservation before after

end HairyCairoSpec.Trust.OsValidate
