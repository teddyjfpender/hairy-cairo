import HairyCairoSpec.Trust.OsLegacy

/-! # Legacy context, validation and port binding

The frame pointer is nine cells past the old builtin vector slot. The label
and count are read from the same class before and after the Cairo 0 call.
The two runs bound the intervening contract execution, which is a separate
obligation. Both reside in the same memory as the checked update.
-/

namespace HairyCairoSpec.Trust.OsLegacy

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsComposition

variable {m : Memory} {b a f s k : Nat} {u : Registers} {cls ctx params p d target e : Felt}

private theorem given {j : Nat} {pc : Nat} (space : ctx.val+1+s < PRIME) (lt : j < s) :
    CellRef.read m ⟨pc,a,a⟩ ⟨.fp,(ctx.val : Int)+1+j-a⟩ = m (ctx+1+Felt.ofNat' j).val := by
  rw [Felt.val_add,Felt.val_add,show (1 : Felt).val = 1 from rfl,
    Felt.val_ofNat',Nat.mod_eq_of_lt (show ctx.val + 1 < PRIME by omega),
    Nat.mod_eq_of_lt (show j < PRIME by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [CellRef.read,CellRef.addr,Registers.base]
  rw [addr_eq (by omega), Option.bind_some]
  congr 1
  omega

/-- A named legacy port lives in the context on entry and before the
two data cells on return. No pointer equality is part of this test. -/
def Slots (m : Memory) (d : Felt) (s start : Nat) (ctx : Felt)
    (ports : Option Ports) (i : Nat) : Prop :=
  ∀ t, ports = some t → ∃ j, j < s ∧ m (d + Felt.ofNat' j).val = some (OsNames.nameAt i) ∧
    t.given = ⟨.fp, (ctx.val : Int)+1+j-start⟩ ∧ t.back = ⟨.ap, (j : Int)-s-2⟩

variable {z l : Nat} {c : OsCall} {rc w : Felt}

/-- The Cairo 0 dispatch selects the inputs in the supplied context. After
the return, the update selects the outputs from the same class and validates
the entire vector. There is no extra range check between the cursor in this
frame and the start of the ten rows. -/
theorem dispatch (im : OsInvocation.Image m b) (contextCode : Loaded m (b+8889) contextWords)
    (site : Loaded m (b+8906) OsValidateFrame.legacyWords) (code : b+16376 < 2^64)
    (stack : a+115 < PRIME) (room : z+s+297 < PRIME) (frame : f+9 < PRIME)
    (space : ctx.val+1+s < PRIME)
    (dest : m (f+11) = some target) (external : ¬InRange b 16376 target.val)
    (cursorSlot : m (f+10) = some rc) (previous : m f = some p)
    (classPtr : m (f+9) = some cls) (context : m (f+12) = some ctx)
    (table : m (f+14) = some params) (num : m (cls.val+7) = some (Felt.ofNat' s))
    (chosen : m (cls.val+8) = some d) (labels : m params.val = some e)
    (widths : m (params.val+1) = some w) (names : OsNames.Names m e)
    (enter : RunIn m (InRange b 16376) k ⟨b+8889,a,f+9⟩ c.start)
    (outside : ¬InRange b 16376 c.start.pc)
    (resume : c.stop = ⟨b+8907,z+s+2,f+9⟩)
    (run : RunIn m (InRange b 16376) l c.stop u) (out : ¬InRange b 16376 u.pc) :
    c.start = ⟨target.val,a+123,a+123⟩ ∧ k = 166+s ∧
    ∃ q, Checked m b rc p q w ∧ m (z+s+295) = some (rc+10) ∧ m (z+s+296) = some q ∧
      ∀ ports i, i < 10 → Slots m d s c.start.fp ctx ports i →
        PortsAgree m c ports (p + Felt.ofNat' i) (q + Felt.ofNat' i) := by
  have big := two_pow_251_lt_PRIME
  obtain ⟨_,ins,_,start,cost⟩ := entry contextCode im.select site (by omega) (by omega) stack
    frame (by omega) classPtr context table labels (by rw [Nat.add_sub_cancel]; exact previous)
    num chosen dest external enter outside
  rw [resume] at run
  obtain ⟨sub,returns,save,back,_,_,update⟩ := OsValidateFrame.legacy_returned site im.helper
    (fun j hj => ⟨by omega,by omega⟩) (by omega) (by omega) frame previous classPtr cursorSlot
    table num chosen run out
  obtain ⟨q,t,candidate,sel,_,rest⟩ := OsSelect.update_prefix im.select im.prefixCode
    (fun i lo hi => ⟨by omega,by omega⟩) (by omega) (by omega) (by omega) sub labels update out
  have witness : Checked m b rc p q w :=
    ⟨z+s+134,z+s+9,t,u,params,Felt.ofNat' (f+9),Felt.ofNat' (b+8923),by omega,by omega,
      sub.start,sub.table,sub.previous,candidate,widths,save,back,rest,out⟩
  obtain ⟨_,next,result,_⟩ := OsValidate.update im.validate im.suffix
    (fun i hi => ⟨by omega,by omega⟩) (fun i lo hi => ⟨by omega,by omega⟩)
    (by omega) (by omega) (by omega) sub.start sub.table sub.previous candidate widths save back rest out
  refine ⟨start,cost,q,witness,next,result,?_⟩
  intro ports i row slots
  apply OsNames.ports_agree names ins sel row
  intro port present
  obtain ⟨j,lt,label,given,returned⟩ := slots port present
  refine ⟨j,lt,label,?_,?_⟩
  · rw [given,start]
    exact OsLegacy.given space lt
  · rw [resume,returned,← Felt.ofNat'_add,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
    exact returns j lt

end HairyCairoSpec.Trust.OsLegacy
