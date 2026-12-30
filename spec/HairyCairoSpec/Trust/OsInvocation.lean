import HairyCairoSpec.Trust.OsNames

/-! # One Cairo 1 dispatch and return

Connect both halves of a call using the same frame, selected encoding list,
initial pointer vector, names and widths. The contract execution between
them, the class binding and the scheduling of all such pairs are separate
obligations. The failure flag is not a premise.
-/

namespace HairyCairoSpec.Trust.OsInvocation

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsComposition

/-- The code for a Cairo 1 call, relative to the OS program base. -/
structure Image (m : Memory) (b : Nat) : Prop where
  /-- Frame pointer helper. -/
  helper : Loaded m b OsValidateFrame.apWords
  /-- Selection helper and wrapper. -/
  select : Loaded m (b+1347) OsSelect.words
  /-- Validator. -/
  validate : Loaded m (b+1382) OsValidate.words
  /-- Update before validating the returned vector. -/
  prefixCode : Loaded m (b+1501) OsSelect.prefixWords
  /-- Update after selecting the returned slots. -/
  suffix : Loaded m (b+1512) OsValidate.updateWords
  /-- Stack allocation for the input pointers. -/
  input : Loaded m (b+2404) OsSelect.inputWords
  /-- Selection call at the entry site. -/
  site : Loaded m (b+6905) OsSelect.siteWords
  /-- Contract call, return and invocation of the update routine. -/
  frame : Loaded m (b+6913) OsValidateFrame.frameWords

/-- The class metadata and the Lean ABI identify the same name and slot.
This is a statement about offsets. It contains no pointer equality. -/
def Slots (m : Memory) (d : Felt) (s : Nat) (ports : Option Ports) (i : Nat) : Prop :=
  ∀ t, ports = some t → ∃ j, j < s ∧ m (d + Felt.ofNat' j).val = some (OsNames.nameAt i) ∧
    t.given = ⟨.fp, (j : Int) - s - 6⟩ ∧ t.back = ⟨.ap, (j : Int) - s - 5⟩

variable {m : Memory} {b a z f s k l : Nat} {u : Registers} {c : OsCall}
  {target rc p params d e w : Felt}

/-- Derive O2 and an executed O3 witness usable by both chain constructors.
The two runs stop respectively at the contract and outside the OS after
the update. The exit can be the next contract. The return is bound to the
same OS frame. The returned vector and its new cursor are read from the
actual update outputs. -/
theorem dispatch (im : Image m b) (code : b+16376 < 2^64)
    (stack : a+129 < PRIME) (room : z+s+298 < PRIME) (frame : f < PRIME)
    (dest : m (f+4) = some target) (external : ¬InRange b 16376 target.val)
    (cursorSlot : m (f+8) = some rc) (previous : m (f+9) = some p)
    (table : m (f+10) = some params) (num : m (f+14) = some (Felt.ofNat' s))
    (chosen : m (f+15) = some d) (labels : m params.val = some e)
    (widths : m (params.val+1) = some w) (names : OsNames.Names m e)
    (enter : RunIn m (InRange b 16376) k ⟨b+6905,a,f⟩ c.start)
    (outside : ¬InRange b 16376 c.start.pc)
    (resume : c.stop = ⟨b+6919,z+s+5,f⟩)
    (run : RunIn m (InRange b 16376) l c.stop u) (out : ¬InRange b 16376 u.pc) :
    c.start = ⟨target.val,a+119+s+6,a+119+s+6⟩ ∧ k = 167+s ∧
    ∃ q, Checked m b (rc+2) p q w ∧ m (z+s+296) = some (rc+2+10) ∧
      m (z+s+297) = some q ∧
      ∀ ports i, i < 10 → Slots m d s ports i →
        PortsAgree m c ports (p + Felt.ofNat' i) (q + Felt.ofNat' i) := by
  have big := two_pow_251_lt_PRIME
  have reg : OsValidateFrame.Region (InRange b 16376) b :=
    fun j hj => ⟨by omega,by omega⟩
  obtain ⟨ins,j,cost,tail⟩ := OsSelect.input_site im.select im.input im.helper im.site
    (fun i hi => ⟨by omega,by omega⟩) (by omega) stack frame (by omega)
    previous table labels num chosen enter outside
  obtain ⟨_,_,args,r,cost',last⟩ :=
    OsValidateFrame.entry im.frame reg dest tail outside
  obtain ⟨zero,start⟩ := last.stop external
  rw [resume] at run
  obtain ⟨sub,returns,save,back,v,_,update⟩ := OsValidateFrame.returned im.frame im.helper reg
    (by omega) (by omega) frame cursorSlot previous table num chosen run out
  obtain ⟨q,t,candidate,sel,_,rest⟩ := OsSelect.update_prefix im.select im.prefixCode
    (fun i lo hi => ⟨by omega,by omega⟩) (by omega) (by omega) (by omega) sub labels update out
  have witness : Checked m b (rc+2) p q w :=
    ⟨z+s+135,z+s+10,t,u,params,Felt.ofNat' f,Felt.ofNat' (b+6935),by omega,by omega,
      sub.start,sub.table,sub.previous,candidate,widths,save,back,rest,out⟩
  obtain ⟨_,next,result,_⟩ := OsValidate.update im.validate im.suffix
    (fun i hi => ⟨by omega,by omega⟩) (fun i lo hi => ⟨by omega,by omega⟩)
    (by omega) (by omega) (by omega) sub.start sub.table sub.previous candidate widths save back rest out
  refine ⟨start,by omega,q,witness,next,result,?_⟩
  intro ports i row slots
  apply OsNames.ports_agree names ins sel row
  intro port present
  obtain ⟨j,lt,label,given,returned⟩ := slots port present
  have len := ins.1
  refine ⟨j,lt,label,?_,?_⟩
  · rw [start,given,← Felt.ofNat'_add,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
    exact args j lt
  · rw [resume,returned,← Felt.ofNat'_add,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
    exact returns j lt

end HairyCairoSpec.Trust.OsInvocation
