import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Opt.Embed

/-! # Cairo 1 and Cairo 0 call frames and returned subsets in the compiled OS

`entry` starts after input selection. `returned` starts when the contract
has returned to the expected OS frame. These are separate runs. No
premise about the failure flag or honesty of the AP hint is needed.
`legacy_entry` and `legacy_returned` separate the Cairo 0 convention.
The binding of the entry to the class and the selection of the ordered
subset on both sides are separate obligations. -/

namespace HairyCairoSpec.Trust.OsValidateFrame

open HairyCairoSpec.Casm HairyCairoSpec.Refine

private abbrev fp (i : Int) : CellRef := ⟨.fp,i⟩
private abbrev ap (i : Int) : CellRef := ⟨.ap,i⟩
private abbrev push (i : Int) : Instr := ⟨.assertEq (ap 0) (.deref (fp i)), true⟩
private abbrev call (d : Int) : Instr := ⟨.call (.imm d) true, false⟩
private abbrev back : Instr := ⟨.ret, false⟩
private def args : List Instr :=
  [⟨.assertEq (ap 0) (.binOp .add (fp (-10)) (.imm (-10000))), true⟩, push 6, push 12, push 13]
private def absolute : Instr := ⟨.call (.deref (fp 4)) false, false⟩
private def outputs : List Instr :=
  [⟨.assertEq (fp 16) (.binOp .add (ap (-1)) (.imm (-5))), false⟩,
   ⟨.assertEq (fp 16) (.binOp .add (fp 17) (.deref (fp 14))), false⟩,
   ⟨.assertEq (fp 18) (.deref (fp 16)), false⟩,
   ⟨.assertEq (fp 19) (.doubleDeref (fp 18) 2), false⟩,
   ⟨.assertEq (ap 0) (.binOp .add (fp 8) (.imm 2)), true⟩,
   push 10, push 9, push 14, push 15, push 17]
private def get : Instr := ⟨.assertEq (ap 0) (.binOp .add (ap (-2)) (.imm (-2))), true⟩

/-- Words 6913–6934, from argument setup through the call to update. -/
def frameWords : List Int :=
  [0x482680017ff68000, -10000, 0x480a80067fff8000, 0x480a800c7fff8000, 0x480a800d7fff8000,
   0x1088800480018000, 0x1104800180018000, -6918, 0x402580017fff8010, -5,
   0x402b800e80118010, 0x400b80107fff8012, 0x4003800280128013, 0x4826800180088000, 2,
   0x480a800a7fff8000, 0x480a80097fff8000, 0x480a800e7fff8000, 0x480a800f7fff8000,
   0x480a80117fff8000, 0x1104800180018000, -5432]

/-- Words 0–5, the return helper and `get_ap`. -/
def apWords : List Int :=
  [0x208b7fff7fff7ffe, 0x1104800180018000, -1, 0x482480017ffe8000, -2, 0x208b7fff7fff7ffe]

private theorem bytes : frameWords =
    wordsOf (args ++ (absolute :: call (-6918) :: (outputs ++ [call (-5432)]))) ∧
    apWords = wordsOf [back, call (-1), get, back] := by decide +kernel

variable {m : Memory} {n b f a k : Nat} {u : Registers} {inside : Nat → Prop}

/-- The run may continue beyond the compiled fragment. -/
def Region (inside : Nat → Prop) (b : Nat) : Prop :=
  ∀ j, (j < 6 ∨ 6913 ≤ j ∧ j < 9000) → inside (b+j)

private theorem readFp {pc a f k : Nat} {i : Int} (h : (f : Int) + i = k) :
    CellRef.read m ⟨pc,a,f⟩ (fp i) = m k := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]; congr 1; simp only [Option.bind_some]; congr 1; omega

private theorem invoke {i j : Nat} {d : Int}
    (small : b + 9000 < PRIME) (dest : (i : Int) + d = j) (neg : -9000 < d ∧ d < 0)
    (target : j < 9000) (loaded : Loaded m (b+i) (call d).words) (site : inside (b+i))
    (run : RunIn m inside k ⟨b+i,a,f⟩ u) (out : ¬inside u.pc) :
    m a = some (Felt.ofNat' f) ∧ m (a+1) = some (Felt.ofNat' (b+i+2)) ∧
    ∃ l, k = l+1 ∧ RunIn m inside l ⟨b+j,a+2,a+2⟩ u := by
  obtain ⟨⟨p,x,y⟩, l, rfl, ⟨v,hv,s,t,pc,ha,hf⟩, rest⟩ :=
    run.stepAt site out (ins := call d) rfl loaded
  change some (Felt.ofInt d) = some v at hv
  cases hv
  simp only [jumpTarget, ↓reduceIte] at pc
  change p = (b+i+(Felt.ofInt d).val) % PRIME at pc
  rw [Felt.val_ofInt_of_neg neg.2 (by omega), show b+i+((PRIME : Int)+d).toNat = b+j+PRIME by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at pc
  change x = a+2 at ha
  change y = a+2 at hf
  rw [pc,ha,hf] at rest
  exact ⟨s,t,l,rfl,rest⟩

private theorem resume {pc sp ret : Nat}
    (code : Loaded m pc back.words) (site : inside pc)
    (frame : m sp = some (Felt.ofNat' f)) (addr : m (sp + 1) = some (Felt.ofNat' ret))
    (pr : ret < PRIME) (pf : f < PRIME)
    (run : RunIn m inside k ⟨pc,a,sp+2⟩ u) (out : ¬inside u.pc) :
    ∃ l, k = l+1 ∧ RunIn m inside l ⟨ret,a,f⟩ u := by
  obtain ⟨⟨p,x,y⟩, l, rfl, ⟨v,w,hv,hw,hp,hx,hy⟩, rest⟩ :=
    run.stepAt site out (ins := back) (by decide) code
  rw [readFp (k := sp+1) (by omega), addr] at hv
  rw [readFp (k := sp) (by omega), frame] at hw
  cases hv; cases hw
  simp only [Felt.val_ofNat', Nat.mod_eq_of_lt pr, Nat.mod_eq_of_lt pf] at hp hy
  change x = a at hx
  subst p x y
  exact ⟨l,rfl,rest⟩

private theorem getAp {pc : Nat} {d : Int} (code : Loaded m (b+pc) (call d).words)
    (helper : Loaded m b apWords) (region : ∀ j, j < 6 → inside (b+j))
    (site : inside (b+pc)) (dest : (pc : Int) + d = 1) (neg : -9000 < d ∧ d < 0)
    (pcBound : pc + 2 < 9000) (small : b+9000 < PRIME) (stack : a+2 < PRIME) (frame : f < PRIME)
    (run : RunIn m inside k ⟨b+pc,a,f⟩ u) (out : ¬inside u.pc) :
    m (a+4) = some (Felt.ofNat' a) ∧ ∃ l, k = l+5 ∧ RunIn m inside l ⟨b+pc+2,a+5,f⟩ u := by
  rw [bytes.2] at helper
  obtain ⟨r0,h⟩ := loaded_cons.mp helper
  obtain ⟨c1,h⟩ := loaded_cons.mp h
  obtain ⟨get3,h⟩ := loaded_cons.mp h
  obtain ⟨s,t,l,rfl,rest⟩ := invoke (j := 1) small dest neg (by decide) code site run out
  obtain ⟨s',t',l,rfl,more⟩ := invoke (i := 1) (j := 0) (d := -1) small (by decide) (by decide)
    (by decide) c1 (region 1 (by decide)) rest out
  obtain ⟨l,rfl,next⟩ := resume r0 (region 0 (by decide)) s' t' (by omega) stack more out
  change RunIn m inside l ⟨b+3,a+4,a+2⟩ u at next
  obtain ⟨⟨i,x,y⟩, l, rfl, ⟨⟨v,value,hv⟩,hpc,ha,hf⟩, tail⟩ :=
    next.stepAt (region 3 (by decide)) out (ins := get) (by decide) get3
  simp only [ResOperand.eval, DerefOrImm.eval, Operation.apply, ap] at hv
  rw [rdAp _ _ _ _ _ (a+2) (by omega), s', Option.bind_some, Option.map_some,
      Option.some.injEq, Felt.ofNat'_add, Felt.add_assoc',
      show Felt.ofNat' 2 + Felt.ofInt (-2) = 0 by decide +kernel, Fin.add_zero] at hv
  change i = b+5 at hpc
  change x = a+5 at ha
  change y = a+2 at hf
  rw [hpc,ha,hf] at tail
  rw [rdAp _ _ _ _ _ (a+4) (by omega), ← hv] at value
  obtain ⟨r,rfl,r1⟩ := resume (loaded_cons.mp h).1 (region 5 (by decide)) s t (by omega) frame tail out
  exact ⟨value,r,rfl,r1⟩

/-- The opening sequence sets up four argument cells and calls the actual
target in the OS frame. Thus the selected pointers ending at the initial
AP can be read using the contract's FP-relative offsets. -/
theorem entry {target : Felt} (code : Loaded m (b+6913) frameWords)
    (region : Region inside b) (address : m (f+4) = some target)
    (run : RunIn m inside k ⟨b+6913,a+n,f⟩ u) (out : ¬inside u.pc) :
    let s : Registers := ⟨target.val, a+n+6, a+n+6⟩
    m (a+n+4) = some (Felt.ofNat' f) ∧ m (a+n+5) = some (Felt.ofNat' (b+6919)) ∧
    (∀ j : Nat, j < n → CellRef.read m s ⟨.fp, (j : Int) - n - 6⟩ = m (a+j)) ∧
    ∃ l, k = l+5 ∧ RunIn m inside l s u := by
  rw [bytes.1, loaded_appendCode] at code
  obtain ⟨-, l, rfl, tail⟩ := run.asserts (code := args) (by decide) (by decide) code.1
    (fun j hj => by have : j < 5 := hj; exact Nat.add_assoc b 6913 j ▸ region (6913+j) (by omega)) out
  change RunIn m inside l ⟨b+6918,a+n+4,f⟩ u at tail
  obtain ⟨⟨p,x,y⟩, r, rfl, ⟨v,hv,save,ret,hp,hx,hy⟩, rest⟩ :=
    tail.stepAt (region 6918 (by decide)) out (ins := absolute) (by decide) (loaded_cons.mp code.2).1
  change CellRef.read m ⟨b+6918,a+n+4,f⟩ (fp 4) = some v at hv
  rw [readFp (k := f+4) (by omega), address] at hv
  cases hv
  change p = target.val at hp
  change x = a+n+6 at hx
  change y = a+n+6 at hy
  rw [hp,hx,hy] at rest
  refine ⟨save,ret,?_,r,?_,rest⟩
  · exact fun j _ => readFp (by omega)
  · have : args.length = 4 := rfl
    omega

/-- The six arguments passed to `update_builtin_ptrs`, in the exact stack
order expected by the validator. `rc` is the OS pointer at the time
of the update. The returned slots begin at `a`. -/
structure Subset (m : Memory) (sp : Nat) (rc params old : Felt) (n : Nat)
    (encodings : Felt) (a : Nat) : Prop where
  /-- Count pointer. -/
  start : m sp = some rc
  /-- Parameters including the instance widths. -/
  table : m (sp+1) = some params
  /-- Previous complete vector of pointers. -/
  previous : m (sp+2) = some old
  /-- Number of selected builtins. -/
  count : m (sp+3) = some (Felt.ofNat' n)
  /-- Selected names in order. -/
  names : m (sp+4) = some encodings
  /-- Base of the returned subset, before the five return cells. -/
  returned : m (sp+5) = some (Felt.ofNat' a)

variable {rc params old encodings : Felt}

private theorem subset (code : Loaded m (b+6921) (wordsOf outputs))
    (region : Region inside b)
    (start : m (f+8) = some rc) (before : m (f+9) = some old) (table : m (f+10) = some params)
    (count : m (f+14) = some (Felt.ofNat' n)) (names : m (f+15) = some encodings)
    (snapshot : m (a+n+9) = some (Felt.ofNat' (a+n+5)))
    (run : RunIn m inside k ⟨b+6921,a+n+10,f⟩ u) (out : ¬inside u.pc) :
    Subset m (a+n+10) (rc+2) params old n encodings a ∧
    ∃ l, k = l+10 ∧ RunIn m inside l ⟨b+6933,a+n+16,f⟩ u := by
  obtain ⟨holds, l, rfl, tail⟩ := run.asserts (code := outputs) (by decide) (by decide) code
    (fun j hj => by have : j < 12 := hj; exact Nat.add_assoc b 6921 j ▸ region (6921+j) (by omega)) out
  obtain ⟨⟨x,dx,hx⟩, ⟨y,dy,hy⟩, -, -, ⟨v0,d0,t0⟩, ⟨v1,d1,t1⟩, ⟨v2,d2,t2⟩, ⟨v3,d3,t3⟩,
    ⟨v4,d4,t4⟩, ⟨v5,d5,t5⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, ap, fp, ResOperand.eval,
    push, DerefOrImm.eval, Operation.apply] at dx hx dy hy d0 t0 d1 t1 d2 t2 d3 t3 d4 t4 d5 t5
  rw [readFp (k := f+16) (by omega)] at dx
  rw [readFp (k := f+16) (by omega), dx, Option.some.injEq] at dy
  subst dy
  rw [rdAp _ _ _ _ _ (a+n+9) (by omega), snapshot, Option.bind_some, Option.map_some,
    Option.some.injEq, Felt.ofNat'_add (a+n) 5, Felt.add_assoc',
    show Felt.ofNat' 5 + Felt.ofInt (-5) = 0 by decide +kernel, Fin.add_zero, Felt.ofNat'_add] at hx
  rw [readFp (k := f+17) (by omega)] at t5
  rw [readFp (k := f+17) (by omega), t5, readFp (k := f+14) (by omega), count,
    Option.bind_some, Option.map_some, Option.some.injEq, ← hx] at hy
  have base : v5 = Felt.ofNat' a := by
    have := congrArg (fun z => z - Felt.ofNat' n) hy
    simpa only [Felt.add_sub_right] using this
  rw [readFp (k := f+8) (by omega), start, Option.bind_some, Option.map_some, Option.some.injEq] at t0
  rw [readFp (k := f+10) (by omega), table] at t1
  rw [readFp (k := f+9) (by omega), before] at t2
  rw [readFp (k := f+14) (by omega), count] at t3
  rw [readFp (k := f+15) (by omega), names] at t4
  cases t1; cases t2; cases t3; cases t4
  rw [rdAp _ _ _ _ _ (a+n+10) (by omega), ← t0] at d0
  rw [rdAp _ _ _ _ _ (a+n+11) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+n+12) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (a+n+13) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+n+14) (by omega)] at d4
  rw [rdAp _ _ _ _ _ (a+n+15) (by omega), base] at d5
  exact ⟨⟨d0,d1,d2,d3,d4,d5⟩,l,Nat.add_comm _ _,tail⟩

/-- The return path recovers AP from the compiled `get_ap` itself and
calls `update_builtin_ptrs` with the subset at `ap - n - 5`, independently
of the failure flag. Each AP-relative result slot agrees with its indexed
location in the subset. No claim here that every call returns to this PC. -/
theorem returned (code : Loaded m (b+6913) frameWords) (helper : Loaded m b apWords)
    (region : Region inside b) (small : b+9000 < PRIME) (stack : a+n+7 < PRIME) (frame : f < PRIME)
    (start : m (f+8) = some rc) (before : m (f+9) = some old) (table : m (f+10) = some params)
    (count : m (f+14) = some (Felt.ofNat' n)) (names : m (f+15) = some encodings)
    (run : RunIn m inside k ⟨b+6919,a+n+5,f⟩ u) (out : ¬inside u.pc) :
    Subset m (a+n+10) (rc+2) params old n encodings a ∧
    (∀ j : Nat, j < n → CellRef.read m ⟨b+6919,a+n+5,f⟩ ⟨.ap, (j : Int) - n - 5⟩ = m (a+j)) ∧
    m (a+n+16) = some (Felt.ofNat' f) ∧ m (a+n+17) = some (Felt.ofNat' (b+6935)) ∧
    ∃ l, k = l+16 ∧ RunIn m inside l ⟨b+1501,a+n+18,a+n+18⟩ u := by
  rw [bytes.1, loaded_appendCode] at code
  obtain ⟨callAp,rest⟩ := loaded_cons.mp (loaded_cons.mp code.2).2
  obtain ⟨getOutputs,rest⟩ := loaded_appendCode.mp rest
  obtain ⟨snapshot,l,rfl,tail⟩ := getAp (pc := 6919) callAp helper
    (fun j hj => region j (.inl hj)) (region 6919 (by decide)) (by decide) (by decide) (by decide) small stack frame run out
  obtain ⟨slots,l,rfl,next⟩ := subset getOutputs region start before table count names snapshot tail out
  obtain ⟨save,resume_,l,rfl,follow⟩ :=
    invoke (i := 6933) (j := 1501) (d := -5432) small (by decide) (by decide) (by decide)
      (loaded_cons.mp rest).1 (region 6933 (by decide)) next out
  exact ⟨slots, fun j _ => rdAp _ _ _ _ _ _ (by omega), save, resume_, l, rfl, follow⟩

/-! ## Cairo 0 uses a context argument and only two trailing result cells -/

/-- Words 8906–8922, including the legacy call and update. -/
def legacyWords : List Int :=
  [0x1088800280018000, 0x1104800180018000, -8906, 0x4802800780008000, 0x482480017fff8000, 2,
   0x40327fff80067ffd, 0x40017ffe7ffd8007, 0x40017fff7ffd8008, 0x480a80017fff8000,
   0x480a80057fff8000, 0x480a7ff77fff8000, 0x4802800780008000, 0x4802800880008000,
   0x480a80067fff8000, 0x1104800180018000, -7420]

private def legacy : List Instr :=
  [⟨.assertEq (ap 0) (.doubleDeref (fp 0) 7), true⟩,
   ⟨.assertEq (ap 0) (.binOp .add (ap (-1)) (.imm 2)), true⟩,
   ⟨.assertEq (ap (-3)) (.binOp .add (fp 6) (.deref (ap (-1)))), false⟩,
   ⟨.assertEq (fp 7) (.doubleDeref (ap (-3)) (-2)), false⟩,
   ⟨.assertEq (fp 8) (.doubleDeref (ap (-3)) (-1)), false⟩,
   push 1, push 5, push (-9),
   ⟨.assertEq (ap 0) (.doubleDeref (fp 0) 7), true⟩,
   ⟨.assertEq (ap 0) (.doubleDeref (fp 0) 8), true⟩, push 6]

private def legacyCall : Instr := ⟨.call (.deref (fp 2)) false, false⟩
private theorem legacyBytes : legacyWords = wordsOf
    (legacyCall :: call (-8906) :: (legacy ++ [call (-7420)])) := by decide +kernel

/-- The legacy path and the helper are included in the allowed region. -/
def LegacyRegion (inside : Nat → Prop) (b : Nat) : Prop :=
  ∀ j, (j < 6 ∨ 8906 ≤ j ∧ j < 8923) → inside (b+j)

/-- In the legacy case the OS passes a context pointer in the second
argument slot. The inputs are not a flat list at FP-relative offsets. -/
theorem legacy_entry {target ctx : Felt} (code : Loaded m (b+8906) legacyWords)
    (region : LegacyRegion inside b) (address : m (f+2) = some target)
    (context : m (a+1) = some ctx)
    (run : RunIn m inside k ⟨b+8906,a+4,f⟩ u) (out : ¬inside u.pc) :
    let s : Registers := ⟨target.val,a+6,a+6⟩
    m (a+4) = some (Felt.ofNat' f) ∧ m (a+5) = some (Felt.ofNat' (b+8907)) ∧
    CellRef.read m s ⟨.fp,-5⟩ = some ctx ∧
    ∃ l, k = l+1 ∧ RunIn m inside l s u := by
  rw [legacyBytes] at code
  obtain ⟨⟨p,x,y⟩, r, rfl, ⟨v,hv,save,ret,hp,hx,hy⟩, rest⟩ :=
    run.stepAt (region 8906 (by decide)) out (ins := legacyCall) (by decide) (loaded_cons.mp code).1
  change CellRef.read m ⟨b+8906,a+4,f⟩ (fp 2) = some v at hv
  rw [readFp (k := f+2) (by omega), address] at hv
  cases hv
  change p = target.val at hp
  change x = a+6 at hx
  change y = a+6 at hy
  rw [hp,hx,hy] at rest
  exact ⟨save,ret,(readFp (k := a+1) (by omega)).trans context,r,rfl,rest⟩

variable {cls : Felt}

private theorem legacySubset (code : Loaded m (b+8909) (wordsOf legacy))
    (region : LegacyRegion inside b)
    (before : m f = some old) (classPtr : m (f+9) = some cls)
    (start : m (f+10) = some rc) (table : m (f+14) = some params)
    (count : m (cls.val+7) = some (Felt.ofNat' n)) (names : m (cls.val+8) = some encodings)
    (snapshot : m (a+n+6) = some (Felt.ofNat' (a+n+2)))
    (run : RunIn m inside k ⟨b+8909,a+n+7,f+9⟩ u) (out : ¬inside u.pc) :
    Subset m (a+n+9) rc params old n encodings a ∧
    ∃ l, k = l+11 ∧ RunIn m inside l ⟨b+8921,a+n+15,f+9⟩ u := by
  obtain ⟨holds, l, rfl, tail⟩ := run.asserts (code := legacy) (by decide) (by decide) code
    (fun j hj => by have : j < 12 := hj; exact Nat.add_assoc b 8909 j ▸ region (8909+j) (by omega)) out
  obtain ⟨⟨x,dx,hx⟩, ⟨y,dy,hy⟩, ⟨z,dz,hz⟩, -, -, ⟨v0,d0,t0⟩, ⟨v1,d1,t1⟩, ⟨v2,d2,t2⟩,
    ⟨v3,d3,t3⟩, ⟨v4,d4,t4⟩, ⟨v5,d5,t5⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, ap, fp, ResOperand.eval,
    push, DerefOrImm.eval, Operation.apply] at dx hx dy hy dz hz d0 t0 d1 t1 d2 t2 d3 t3 d4 t4 d5 t5
  have addr7 : addr cls.val 7 = some (cls.val+7) := by rw [addr_eq (by omega)]; congr 1
  have addr8 : addr cls.val 8 = some (cls.val+8) := by rw [addr_eq (by omega)]; congr 1
  rw [readFp (k := f+9) (by omega), classPtr, Option.bind_some, addr7, Option.bind_some, count] at hx t3
  rw [readFp (k := f+9) (by omega), classPtr, Option.bind_some, addr8, Option.bind_some, names] at t4
  cases hx; cases t3; cases t4
  rw [rdAp _ _ _ _ _ (a+n+7) (by omega)] at dx
  rw [rdAp _ _ _ _ _ (a+n+7) (by omega), dx, Option.bind_some, Option.map_some, Option.some.injEq] at hy
  rw [rdAp _ _ _ _ _ (a+n+8) (by omega), ← hy] at dy
  rw [rdAp _ _ _ _ _ (a+n+6) (by omega), snapshot, Option.some.injEq] at dz
  rw [readFp (k := f+15) (by omega)] at t5
  rw [readFp (k := f+15) (by omega), t5, rdAp _ _ _ _ _ (a+n+8) (by omega), dy, Option.bind_some,
    Option.map_some, Option.some.injEq, ← dz, Felt.ofNat'_add (a+n) 2, Felt.ofNat'_add a n,
    Felt.add_assoc'] at hz
  have base : v5 = Felt.ofNat' a := by
    change v5 + (Felt.ofNat' n + Felt.ofNat' 2) = Felt.ofNat' a + (Felt.ofNat' n + Felt.ofNat' 2) at hz
    exact (Felt.add_sub_right v5 _).symm.trans ((congrArg (fun z => z - (Felt.ofNat' n + Felt.ofNat' 2)) hz).trans
      (Felt.add_sub_right _ _))
  rw [readFp (k := f+10) (by omega), start] at t0
  rw [readFp (k := f+14) (by omega), table] at t1
  rw [readFp (k := f) (by omega), before] at t2
  cases t0; cases t1; cases t2
  rw [rdAp _ _ _ _ _ (a+n+9) (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+n+10) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+n+11) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (a+n+12) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+n+13) (by omega)] at d4
  rw [rdAp _ _ _ _ _ (a+n+14) (by omega), base] at d5
  exact ⟨⟨d0,d1,d2,d3,d4,d5⟩,l,Nat.add_comm _ _,tail⟩

/-- The Cairo 0 return path uses two trailing cells and reads the count
and ordered names from the compiled class. The count pointer is passed
unchanged to update, unlike the two extra checks on the Cairo 1 path. -/
theorem legacy_returned (code : Loaded m (b+8906) legacyWords) (helper : Loaded m b apWords)
    (region : LegacyRegion inside b) (small : b+9000 < PRIME) (stack : a+n+4 < PRIME) (frame : f+9 < PRIME)
    (before : m f = some old) (classPtr : m (f+9) = some cls)
    (start : m (f+10) = some rc) (table : m (f+14) = some params)
    (count : m (cls.val+7) = some (Felt.ofNat' n)) (names : m (cls.val+8) = some encodings)
    (run : RunIn m inside k ⟨b+8907,a+n+2,f+9⟩ u) (out : ¬inside u.pc) :
    Subset m (a+n+9) rc params old n encodings a ∧
    (∀ j : Nat, j < n → CellRef.read m ⟨b+8907,a+n+2,f+9⟩ ⟨.ap, (j : Int) - n - 2⟩ = m (a+j)) ∧
    m (a+n+15) = some (Felt.ofNat' (f+9)) ∧ m (a+n+16) = some (Felt.ofNat' (b+8923)) ∧
    ∃ l, k = l+17 ∧ RunIn m inside l ⟨b+1501,a+n+17,a+n+17⟩ u := by
  rw [legacyBytes] at code
  obtain ⟨callAp,rest⟩ := loaded_cons.mp (loaded_cons.mp code).2
  obtain ⟨getOutputs,rest⟩ := loaded_appendCode.mp rest
  obtain ⟨snapshot,l,rfl,tail⟩ := getAp (pc := 8907) callAp helper
    (fun j hj => region j (.inl hj)) (region 8907 (by decide)) (by decide) (by decide) (by decide) small stack frame run out
  obtain ⟨slots,l,rfl,next⟩ := legacySubset getOutputs region before classPtr start table count names snapshot tail out
  obtain ⟨save,resume_,l,rfl,follow⟩ :=
    invoke (i := 8921) (j := 1501) (d := -7420) small (by decide) (by decide) (by decide)
      (loaded_cons.mp rest).1 (region 8921 (by decide)) next out
  exact ⟨slots, fun j _ => rdAp _ _ _ _ _ _ (by omega), save, resume_, l, rfl, follow⟩

end HairyCairoSpec.Trust.OsValidateFrame
