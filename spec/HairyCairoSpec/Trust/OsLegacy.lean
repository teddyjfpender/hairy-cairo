import HairyCairoSpec.Trust.OsInvocation

/-! # Cairo 0 context and builtin selection

At offset 8889 execution checks the syscall pointer in the first context
cell. The selector fills the following cells. The stack arguments use that
very context. Use the pins from the December image and the bit-level
semantics of a run from this point to the next external instruction.
-/

namespace HairyCairoSpec.Trust.OsLegacy

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- Context check, selector call and stack arguments, words 8889–8905. -/
def contextWords : List Int :=
  [0x4003800080038004, 0x4003800a7ffc8005, 0x480680017fff8000, 10, 0x4802800080058000,
   0x480a7ff77fff8000, 0x4802800780008000, 0x4802800880008000, 0x4826800180038000, 1,
   0x1104800180018000, -7526, 0x480280047ffd8000, 0x480080047fff8000, 0x480a80037fff8000,
   0x480280027ffd8000, 0x480280037ffd8000]

private abbrev fp (i : Int) : CellRef := ⟨.fp,i⟩
private abbrev ap (i : Int) : CellRef := ⟨.ap,i⟩
private abbrev push (r : ResOperand) : Instr := ⟨.assertEq (ap 0) r,true⟩
private def prepare : List Instr :=
  [⟨.assertEq (fp 4) (.doubleDeref (fp 3) 0),false⟩,
   ⟨.assertEq (fp 5) (.doubleDeref (fp (-4)) 10),false⟩,
   push (.imm 10),push (.doubleDeref (fp 5) 0),push (.deref (fp (-9))),
   push (.doubleDeref (fp 0) 7),push (.doubleDeref (fp 0) 8),
   push (.binOp .add (fp 3) (.imm 1))]
private abbrev call (d : Int) : Instr := ⟨.call (.imm d) true,false⟩
private def arguments : List Instr :=
  [push (.doubleDeref (fp (-3)) 4),push (.doubleDeref (ap (-1)) 4),
   push (.deref (fp 3)),push (.doubleDeref (fp (-3)) 2),push (.doubleDeref (fp (-3)) 3)]

private theorem bytes : contextWords = wordsOf (prepare ++ call (-7526) :: arguments) := by decide +kernel

variable {m : Memory} {a b f s k : Nat} {u : Registers} {cls ctx params p d target e : Felt}

private theorem base {pc a j : Nat} {i : Int} (h : (f : Int)+i = j) :
    CellRef.read m ⟨pc,a,f⟩ (fp i) = m j := by
  simp only [CellRef.read,CellRef.addr,Registers.base]
  rw [addr_eq (by omega)]
  congr 1
  simp only [Option.bind_some]
  congr 1
  omega

private theorem shift {x : Felt} {i : Int} {j : Nat} (h : (x.val : Int)+i = j) :
    (addr x.val i).bind m = m j := by
  rw [addr_eq (by omega),h,Int.toNat_natCast,Option.bind_some]

private theorem prepared (code : Loaded m (b+8889) (wordsOf prepare)) (lo : 9 ≤ f)
    (classPtr : m f = some cls) (context : m (f+3) = some ctx)
    (table : m (f+5) = some params) (names : m params.val = some e)
    (old : m (f-9) = some p) (count : m (cls.val+7) = some (Felt.ofNat' s))
    (chosen : m (cls.val+8) = some d)
    (run : RunIn m (InRange b 16376) k ⟨b+8889,a,f⟩ u) (out : ¬InRange b 16376 u.pc) :
    m ctx.val = m (f+4) ∧ m a = some (Felt.ofNat' 10) ∧ m (a+1) = some e ∧
      m (a+2) = some p ∧ m (a+3) = some (Felt.ofNat' s) ∧ m (a+4) = some d ∧
      m (a+5) = some (ctx+1) ∧
      ∃ l, k = 8+l ∧ RunIn m (InRange b 16376) l ⟨b+8899,a+6,f⟩ u := by
  obtain ⟨holds,l,cost,tail⟩ := run.asserts (code := prepare) (by decide) (by decide) code
    (fun j hj => by have : j < 10 := hj; exact ⟨by simp; omega,by simp; omega⟩) out
  obtain ⟨⟨v,x,y⟩,_,⟨v0,d0,t0⟩,⟨v1,d1,t1⟩,⟨v2,d2,t2⟩,⟨v3,d3,t3⟩,
    ⟨v4,d4,t4⟩,⟨v5,d5,t5⟩,_⟩ := holds
  simp only [Registers.afterAssert,incApBy,↓reduceIte,Bool.false_eq_true,Nat.add_zero,
    ResOperand.eval,DerefOrImm.eval,Operation.apply] at x y d0 t0 d1 t1 d2 t2 d3 t3 d4 t4 d5 t5
  rw [base (j := f+4) (by omega)] at x
  rw [base (j := f+3) (by omega), context, Option.bind_some,shift (j := ctx.val) (by omega)] at y
  rw [base (j := f+5) (by omega),table,Option.bind_some,shift (j := params.val) (by omega),names] at t1
  rw [base (j := f-9) (by omega),old] at t2
  rw [base (j := f) (by omega),classPtr,Option.bind_some,shift (j := cls.val+7) (by omega),count] at t3
  rw [base (j := f) (by omega),classPtr,Option.bind_some,shift (j := cls.val+8) (by omega),chosen] at t4
  rw [base (j := f+3) (by omega),context,Option.bind_some,Option.map_some] at t5
  cases t0; cases t1; cases t2; cases t3; cases t4; cases t5
  rw [rdAp _ _ _ _ _ a (by omega)] at d0
  rw [rdAp _ _ _ _ _ (a+1) (by omega)] at d1
  rw [rdAp _ _ _ _ _ (a+2) (by omega)] at d2
  rw [rdAp _ _ _ _ _ (a+3) (by omega)] at d3
  rw [rdAp _ _ _ _ _ (a+4) (by omega)] at d4
  rw [rdAp _ _ _ _ _ (a+5) (by omega)] at d5
  exact ⟨y.trans x.symm,d0,d1,d2,d3,d4,d5,l,cost,tail⟩

private theorem invoke {i j : Nat} {d : Int}
    (small : b+16376 < PRIME) (dest : (i : Int)+d = j) (neg : -9000 < d ∧ d < 0)
    (target : j < 9000) (code : Loaded m (b+i) (call d).words) (here : InRange b 16376 (b+i))
    (run : RunIn m (InRange b 16376) k ⟨b+i,a+6,f⟩ u) (out : ¬InRange b 16376 u.pc) :
    m (a+6) = some (Felt.ofNat' f) ∧ m (a+7) = some (Felt.ofNat' (b+i+2)) ∧
    ∃ l, k = l+1 ∧ RunIn m (InRange b 16376) l ⟨b+j,a+8,a+8⟩ u := by
  obtain ⟨⟨p,x,y⟩,l,rfl,⟨v,hv,save,back,hp,hx,hy⟩,tail⟩ :=
    run.stepAt here out (ins := call d) rfl code
  change some (Felt.ofInt d) = some v at hv
  cases hv
  change p = (b+i+(Felt.ofInt d).val) % PRIME at hp
  rw [Felt.val_ofInt_of_neg neg.2 (by omega), show b+i+((PRIME : Int)+d).toNat = b+j+PRIME by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at hp
  change x = a+8 at hx
  change y = a+8 at hy
  rw [hp,hx,hy] at tail
  exact ⟨save,back,l,rfl,tail⟩

/-- Selection populates exactly the interval used for the context argument.
The contract entry and the accumulated step count are conclusions. -/
theorem entry (code : Loaded m (b+8889) contextWords)
    (selector : Loaded m (b+1347) OsSelect.words)
    (site : Loaded m (b+8906) OsValidateFrame.legacyWords)
    (small : b+16376 < PRIME) (lo : 9 ≤ f) (stack : a+115 < PRIME)
    (frame : f < PRIME) (size : s < PRIME)
    (classPtr : m f = some cls) (context : m (f+3) = some ctx)
    (table : m (f+5) = some params) (names : m params.val = some e)
    (old : m (f-9) = some p) (count : m (cls.val+7) = some (Felt.ofNat' s))
    (chosen : m (cls.val+8) = some d)
    (dest : m (f+2) = some target) (external : ¬InRange b 16376 target.val)
    (run : RunIn m (InRange b 16376) k ⟨b+8889,a,f⟩ u) (out : ¬InRange b 16376 u.pc) :
    m ctx.val = m (f+4) ∧ OsSelect.Selection m e p d (ctx+1) 10 s ∧
    CellRef.read m u ⟨.fp,-5⟩ = some ctx ∧ u = ⟨target.val,a+123,a+123⟩ ∧ k = 166+s := by
  rw [bytes,loaded_appendCode] at code
  obtain ⟨call,rest⟩ := loaded_cons.mp code.2
  obtain ⟨syscall,n,labels,ptrs,num,encodings,subset,l,h1,tail⟩ :=
    prepared code.1 lo classPtr context table names old count chosen run out
  obtain ⟨save,back,l,h2,tail⟩ := invoke (i := 8899) (j := 1373) (d := -7526)
    small (by decide) (by decide) (by decide) call ⟨by omega,by omega⟩ tail out
  obtain ⟨selected,l,h3,tail⟩ := OsSelect.select selector (fun j hj => ⟨by omega,by omega⟩)
    (by omega) stack (by decide) size n labels ptrs num encodings subset save back tail out
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show b+8901 < PRIME by omega),
    Nat.mod_eq_of_lt frame] at tail
  change RunIn m (InRange b 16376) l ⟨b+8901,a+116,f⟩ u at tail
  obtain ⟨holds,l,h4,tail⟩ := tail.asserts (code := arguments) (by decide) (by decide) rest
    (fun j hj => by have : j < 5 := hj; exact ⟨by simp; omega,by simp; omega⟩) out
  obtain ⟨_,_,⟨x,hx,value⟩,_⟩ := holds
  simp only [Registers.afterAssert,incApBy,↓reduceIte,ResOperand.eval] at hx value
  rw [base (j := f+3) (by omega),context] at value
  cases value
  rw [rdAp _ _ _ _ _ (a+118) (by omega)] at hx
  change RunIn m (InRange b 16376) l ⟨b+8906,a+117+4,f⟩ u at tail
  obtain ⟨_,_,given,l,h5,final⟩ := OsValidateFrame.legacy_entry (a := a+117) site
    (fun j hj => ⟨by omega,by omega⟩) dest hx tail out
  obtain ⟨zero,start⟩ := final.stop external
  have len : arguments.length = 5 := rfl
  exact ⟨syscall,selected,start.symm ▸ given,start,by omega⟩

end HairyCairoSpec.Trust.OsLegacy
