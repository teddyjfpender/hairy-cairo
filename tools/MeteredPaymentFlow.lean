import MeteredPaymentEquation

/-! Check all branches, calls and returns before considering a witness. Each
continuation is justified by the original image, the saved return cells and
the branch equations so far. Running out of fuel rejects the certificate. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit

namespace MeteredPayment.Flow

abbrev Frames := List (Nat × Nat)

/-- Inner calls return to their saved PC and frame pointer. The outer call
must leave the class, with the fixed public sentinel in segment five. -/
def Returns (m : Store) (f : Nat) : Frames → Prop
  | [] => Read m (f-2) (ptr 1 0) ∧ Read m (f-2+1) (ptr 5 0)
  | (addr,caller) :: tail =>
    Read m (f-2) (ptr 1 caller) ∧ Read m (f-2+1) (ptr 0 addr) ∧ Returns m caller tail

/-- All successful paths have the same final AP and common facts. The two
remaining alternatives allow a subsequent arithmetic impossibility proof. -/
structure Goal where
  top : Nat
  common : List Fact
  left : List Fact
  right : List Fact

def Goal.Valid (t : Goal) (m : Store) (last : Nat) :=
  last = t.top ∧ All m t.common ∧ (All m t.left ∨ All m t.right)

def Bound (q : Class) (t : Goal) (pc ap f : Nat) (ks : Frames) (fs : List Fact) :=
  ∀ {m last}, Program m (code q) → slot m (last-3) = word 0 →
    Returns m f ks → All m fs → At m last pc ap f → t.Valid m last

abbrev Reader (q : Class) (t : Goal) :=
  (pc ap f : Nat) → (ks : Frames) → (fs : List Fact) → Test (Bound q t pc ap f ks fs)

def covers (fs row : List Fact) := row.all fun e => decide (e ∈ fs)

private theorem extract {m : Store} {fs row : List Fact}
    (total : All m fs) (ok : covers fs row = true) : All m row := by
  intro e he
  exact total e (of_decide_eq_true (List.all_eq_true.mp ok e he))

private def discharge (t : Goal) (ap : Nat) (fs : List Fact) :
    Test (∀ {m}, slot m (ap-3) = word 0 → All m fs → t.Valid m ap) := do
  if bad : Fact.lit (ap-3) 1 ∈ fs then
    return ⟨fun zero seen => False.elim (incompatible seen bad zero)⟩
  let ⟨same⟩ ← ensure (ap = t.top)
  let ⟨both⟩ ← ensure (covers fs t.common = true)
  if yes : covers fs t.left = true then
    return ⟨fun _ seen => ⟨same,extract seen both,.inl (extract seen yes)⟩⟩
  let ⟨alt⟩ ← ensure (covers fs t.right = true)
  return ⟨fun _ seen => ⟨same,extract seen both,.inr (extract seen alt)⟩⟩

variable {q : Class} {t : Goal}

private def unwind (next : Reader q t) : Reader q t := fun pc ap f ks fs => do
  let ⟨ret⟩ ← back q pc ap f (f-2)
  match ks with
  | [] =>
    let ⟨close⟩ ← discharge t ap fs
    return ⟨by
      intro m last prog zero saved seen here
      obtain ⟨frame,addr⟩ := saved
      obtain ⟨_,done⟩ := ret prog here frame addr
      have eq := (finishWalk done).1
      subst last
      exact close zero seen⟩
  | (target,caller) :: tail =>
    let ⟨more⟩ ← next target ap caller tail fs
    return ⟨by
      intro m last prog zero saved seen here
      obtain ⟨frame,addr,outer⟩ := saved
      exact more prog zero outer seen (ret prog here frame addr)⟩

private def enter (next : Reader q t) : Reader q t := fun pc ap f ks fs => do
  -- The shared panic payload allocator is reached by negative displacements.
  -- Use the actual VM field offset for both backward and forward calls.
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f ap (ap+1)
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell ⟨0,pc+1⟩))
  let v := nextWord q pc
  let ⟨value⟩ ← imm q (pc+1) v
  let ⟨how⟩ ← ensure (Uses i .op1 .call .apPlus2 .add2 .jumpRel)
  let ⟨size⟩ ← ensure (i.size = 2)
  let target := (Fin.ofNat feltModulus pc + Felt.ofNat v).val
  let ⟨more⟩ ← next target (ap+2) (ap+2) ((pc+2,f)::ks) fs
  return ⟨by
    rintro m last prog zero saved seen ⟨_,run⟩
    obtain ⟨_,left,right,_,_,⟨p,b,z⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,_⟩ :=
      takeStep prog run ap (ap+1) win
    have rightEq : right = word v := fixed (reads src atRight ry) (value prog)
    subst right
    dsimp only [i] at how size
    simp only [Uses,Prod.mk.injEq] at how
    obtain ⟨result,op,fpu,apu,pcu⟩ := how
    simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
    obtain ⟨addr,advance,rfl,rfl⟩ := ha
    obtain ⟨u,eq,off⟩ := hpc
    have same : Felt.ofNat v = u := Value.felt.inj (Option.some.inj (hr.symm.trans eq))
    subst u
    have hp : p = ⟨0,target⟩ := off.2.2.symm
    have ra : addr = ⟨0,pc+2⟩ := by rw [← size]; exact advance.2.2.symm
    rw [hp,hb.1,hf.1] at tail
    rw [ra] at rl
    exact more prog zero ⟨rd,rl,saved⟩ seen ⟨k,tail⟩⟩

private def eqStep (next : Reader q t) : Reader q t := fun pc ap f ks fs => do
  let i := opcode (code q) pc
  let inc := i.apUpdate == .add1
  let ⟨move⟩ ← assertion q pc ap f i.size inc
  let pc' := pc+i.size
  let ap' := ap+inc.toNat
  if i.res == .mul then
    let ⟨more⟩ ← next pc' ap' f ks fs
    return ⟨fun prog zero saved seen here => more prog zero saved seen (move prog here)⟩
  let row ← asserted q pc ap f
  if dead : row.fact = .plus (f-1) (f-1) 1 then
    return ⟨by
      intro m last prog _ _ _ here
      have h := row.forced prog here
      rw [dead] at h
      exact False.elim (noSuccessor (v := slot m (f-1)) h)⟩
  let ⟨more⟩ ← next pc' ap' f ks (row.fact :: fs)
  return ⟨fun prog zero saved seen here =>
    more prog zero saved (cons seen (row.forced prog here)) (move prog here)⟩

private def branch (next : Reader q t) : Reader q t := fun pc ap f ks fs => do
  let i := opcode (code q) pc
  let inc := i.apUpdate == .add1
  let regs := reg pc ap f
  let d := ((registerAddress regs i.dstRegister).offset + i.off0).toNat
  let x := ((registerAddress regs i.op0Register).offset + i.off1).toNat
  let ⟨win⟩ ← window (code q) pc ap f d x
  let ⟨src⟩ ← ensure (source regs i = some (.cell ⟨0,pc+1⟩))
  let v := nextWord q pc
  let ⟨value⟩ ← imm q (pc+1) v
  let ⟨how⟩ ← ensure (Uses i .unconstrained .nop .regular
    (if inc then .add1 else .regular) .jnz)
  let ⟨size⟩ ← ensure (i.size = 2)
  let ⟨delta⟩ ← ensure ((Fin.ofNat feltModulus pc + Felt.ofNat v).val = pc + v)
  let ⟨taken⟩ ← next (pc+v) (ap+inc.toNat) f ks fs
  let ⟨fall⟩ ← (if bad : Fact.lit d 1 ∈ fs then
    some (⟨by
      intro m last _ _ _ seen _
      exact False.elim (incompatible (fun a ha => seen a (List.mem_cons_of_mem _ ha))
        bad (seen _ List.mem_cons_self))⟩ :
      PLift (Bound q t (pc+2) (ap+inc.toNat) f ks (.lit d 0 :: fs)))
    else next (pc+2) (ap+inc.toNat) f ks (.lit d 0 :: fs))
  return ⟨by
    rintro m last prog zero saved seen ⟨_,walk⟩
    obtain ⟨dst,k,rd,tail,_⟩ := jumpIf prog walk d x v inc win src (value prog) how size delta
    split at tail
    · rename_i h
      exact fall prog zero saved (cons seen ((slot_eq rd).trans h)) ⟨k,tail⟩
    · exact taken prog zero saved seen ⟨k,tail⟩⟩

private def inspect (next : Reader q t) : Reader q t := fun pc ap f ks fs => do
  let i := opcode (code q) pc
  match i.opcode with
  | .call => enter next pc ap f ks fs
  | .ret => unwind next pc ap f ks fs
  | .assertEq => eqStep next pc ap f ks fs
  | .nop =>
    match i.pcUpdate with
    | .jnz => branch next pc ap f ks fs
    | .jumpRel =>
      let ⟨move⟩ ← jump q pc ap f
      let ⟨more⟩ ← next (pc+nextWord q pc) ap f ks fs
      return ⟨fun prog zero saved seen here => more prog zero saved seen (move prog here)⟩
    | .regular =>
      let ⟨move⟩ ← space q pc ap f (nextWord q pc)
      let ⟨more⟩ ← next (pc+2) (ap+nextWord q pc) f ks fs
      return ⟨fun prog zero saved seen here => more prog zero saved seen (move prog here)⟩
    | _ => none

def prove (q : Class) (t : Goal) : Nat → Reader q t
  | 0 => fun _ _ _ _ _ => none
  | n+1 => inspect (prove q t n)

def check (q : Class) (t : Goal) := (prove q t 256 0 7 7 [] []).isSome

theorem checked (ok : check q t) : Bound q t 0 7 7 [] [] := by
  unfold check at ok
  exact ((prove q t 256 0 7 7 [] []).get ok).down

end MeteredPayment.Flow
