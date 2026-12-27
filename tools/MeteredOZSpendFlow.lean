import MeteredPaymentTranscript

/-! Prove equations over every successful path of an original ERC20 entry.
The four public fields of each cut include the entire saved return chain.
A cut reuses the suffix proof, without selecting a particular trace or
forgetting which calls the VM has to return from. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit MeteredPayment
open MeteredPayment.Flow (Frames Returns)

namespace MeteredOZ.Spend

/-- A conjunction of observations or a disjunction of compiler routes. -/
inductive Need where
  | equations (xs : List Fact)
  | nonzero (i : Nat)
  | both (a b : Need)
  | either (a b : Need)

infixr:35 " ⋏ₛ " => Need.both
infixr:33 " ⋎ₛ " => Need.either

def Need.Holds (m : Store) : Need → Prop
  | .equations xs => All m xs
  | .nonzero i => slot m i ≠ word 0
  | .both a b => a.Holds m ∧ b.Holds m
  | .either a b => a.Holds m ∨ b.Holds m

def Need.found (fs : List Fact) (ns : List Nat) : Need → Bool
  | .equations xs => xs.all (fun f => decide (f ∈ fs))
  | .nonzero i => decide (i ∈ ns)
  | .both a b => a.found fs ns && b.found fs ns
  | .either a b => a.found fs ns || b.found fs ns

def Nonzero (m : Store) (ns : List Nat) := ∀ i ∈ ns, slot m i ≠ word 0

theorem Need.sound {m fs ns} (n : Need) (h : n.found fs ns) (known : All m fs)
    (nz : Nonzero m ns) : n.Holds m := by
  induction n with
  | equations xs => exact fun f hf => known f (of_decide_eq_true (List.all_eq_true.mp h f hf))
  | nonzero i => exact nz i (of_decide_eq_true h)
  | both _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ih a,jh b⟩
  | either _ _ ih jh => exact (Bool.or_eq_true_iff.mp h).imp ih jh

structure Point where
  pc : Nat
  ap : Nat
  fp : Nat
  stack : Frames
  deriving DecidableEq

def Point.Live (v : Point) (m : Store) (last : Nat) :=
  Returns m v.fp v.stack ∧ At m last v.pc v.ap v.fp

inductive Stop where
  | next (v : Point)
  | exit (top : Nat)
  deriving DecidableEq

def Stop.Holds (m : Store) (last : Nat) : Stop → Prop
  | .next v => v.Live m last
  | .exit top => last = top

namespace Scan

variable {cls : Class} {stop : Stop} {need : Need}

def Leads (cls : Class) (stop : Stop) (need : Need) (v : Point) (fs : List Fact)
    (ns : List Nat) :=
  ∀ {m last}, Program m (code cls) → slot m (last-3) = word 0 →
    All m fs → Nonzero m ns → v.Live m last → stop.Holds m last ∧ need.Holds m

abbrev Step (cls : Class) (stop : Stop) (need : Need) :=
  (v : Point) → (fs : List Fact) → (ns : List Nat) → Test (Leads cls stop need v fs ns)

private def unwind (more : Step cls stop need) : Step cls stop need := fun v fs ns => do
  let ⟨ret⟩ ← back cls v.pc v.ap v.fp (v.fp-2)
  match stack : v.stack with
  | (pc,fp) :: rest =>
    let ⟨tail⟩ ← more ⟨pc,v.ap,fp,rest⟩ fs ns
    return ⟨by
      rintro m last prog tag rows nz ⟨save,here⟩
      rw [stack] at save
      obtain ⟨old,addr,others⟩ := save
      exact tail prog tag rows nz ⟨others,ret prog here old addr⟩⟩
  | [] =>
    let ⟨finish⟩ ← (if bad : Fact.lit (v.ap-3) 1 ∈ fs then
      some (⟨fun _ rows _ tag => False.elim (incompatible rows bad tag)⟩ :
        PLift (∀ m, All m fs → Nonzero m ns → slot m (v.ap-3) = word 0 →
          stop.Holds m v.ap ∧ need.Holds m))
      else do
        let ⟨same⟩ ← ensure (stop = .exit v.ap)
        let ⟨seen⟩ ← ensure (need.found fs ns = true)
        return ⟨by
          intro m rows nz _
          exact ⟨same.symm ▸ (show Stop.Holds m v.ap (.exit v.ap) from rfl),
            need.sound seen rows nz⟩⟩)
    return ⟨by
      rintro m last prog tag rows nz ⟨save,here⟩
      rw [stack] at save
      obtain ⟨old,addr⟩ := save
      obtain ⟨_,done⟩ := ret prog here old addr
      have h := (finishWalk done).1
      subst last
      exact finish m rows nz tag⟩

/-- CALL rel supports negative displacements to the shared panic allocator. -/
private def enter (more : Step cls stop need) : Step cls stop need := fun v fs ns => do
  let ⟨pc,ap,f,stack⟩ := v
  let i := opcode (code cls) pc
  let ⟨win⟩ ← window (code cls) pc ap f ap (ap+1)
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell ⟨0,pc+1⟩))
  let k := nextWord cls pc
  let ⟨value⟩ ← imm cls (pc+1) k
  let ⟨how⟩ ← ensure (Uses i .op1 .call .apPlus2 .add2 .jumpRel)
  let ⟨size⟩ ← ensure (i.size = 2)
  let target := (Fin.ofNat feltModulus pc + Felt.ofNat k).val
  let ⟨tail⟩ ← more ⟨target,ap+2,ap+2,(pc+2,f)::stack⟩ fs ns
  return ⟨by
    rintro m last prog tag rows nz ⟨saved,_,run⟩
    obtain ⟨_,_,right,_,_,⟨p,b,z⟩,j,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,left,_⟩ :=
      takeStep prog run ap (ap+1) win
    have rightEq : right = word k := fixed (reads src atRight ry) (value prog)
    subst right
    dsimp only [i] at how size
    simp only [Uses,Prod.mk.injEq] at how
    obtain ⟨result,op,fpu,apu,pcu⟩ := how
    simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
    obtain ⟨addr,advance,rfl,rfl⟩ := ha
    obtain ⟨u,eq,off⟩ := hpc
    have same : Felt.ofNat k = u := Value.felt.inj (Option.some.inj (hr.symm.trans eq))
    subst u
    have hp : p = ⟨0,target⟩ := off.2.2.symm
    have ra : addr = ⟨0,pc+2⟩ := by rw [← size]; exact advance.2.2.symm
    rw [hp,hb.1,hf.1] at left
    rw [ra] at rl
    exact tail prog tag rows nz ⟨⟨rd,rl,saved⟩,j,left⟩⟩

/-- A new literal on a cell with a known different one is impossible.
This discharges the other event tags in the generic event emitter. -/
private def unseen (fs : List Fact) (d k : Nat) : Test (∀ m, All m fs → slot m d ≠ word k) := do
  let some (.lit _ v) := fs.find? (fun f => match f with
    | .lit i v => i == d && v != k
    | _ => false) | none
  let ⟨known⟩ ← ensure (Fact.lit d v ∈ fs)
  let ⟨ne⟩ ← ensure (word v ≠ word k)
  return ⟨fun _ seen exactK => ne ((Eq.symm (seen _ known)).trans exactK)⟩

private def insert (more : Step cls stop need) : Step cls stop need := fun v fs ns => do
  let i := opcode (code cls) v.pc
  let inc := i.apUpdate == .add1
  let ⟨advance⟩ ← assertion cls v.pc v.ap v.fp i.size inc
  let row ← if i.res == .mul then scaled cls v.pc v.ap v.fp else asserted cls v.pc v.ap v.fp
  if dead : row.fact = .plus (v.fp-1) (v.fp-1) 1 then
    return ⟨by
      rintro m last prog _ _ _ ⟨_,here⟩
      have h := row.forced prog here
      rw [dead] at h
      exact False.elim (noSuccessor (v := slot m (v.fp-1)) h)⟩
  if let .lit d k := row.fact then
    if let some ⟨bad⟩ := unseen fs d k then
      let ⟨eq⟩ ← ensure (row.fact = .lit d k)
      return ⟨by
        rintro m last prog _ rows _ ⟨_,here⟩
        have h := row.forced prog here
        rw [eq] at h
        exact False.elim (bad _ rows h)⟩
  let ⟨tail⟩ ← more {v with pc := v.pc+i.size, ap := v.ap+inc.toNat} (row.fact::fs) ns
  return ⟨fun prog tag rows nz h =>
    tail prog tag (cons rows (row.forced prog h.2)) nz ⟨h.1,advance prog h.2⟩⟩

private def positive (fs : List Fact) (ns : List Nat) (d : Nat) :
    Test (∀ m, All m fs → Nonzero m ns → slot m d ≠ word 0) := do
  if h : d ∈ ns then return ⟨fun _ _ nz => nz _ h⟩
  if let some ⟨bad⟩ := unseen fs d 0 then return ⟨fun m rows _ => bad m rows⟩
  -- The transfer body tests a copy displaced by zero. Its original
  -- nonzero condition has already been checked at the public wrapper.
  let some a := ns.find? fun i => decide (Fact.plus i d 0 ∈ fs) | none
  let ⟨known⟩ ← ensure (a ∈ ns ∧ Fact.plus a d 0 ∈ fs)
  return ⟨by
    intro m rows nz atZero
    have h : ValueSum (slot m d) (word 0) (slot m a) := rows _ known.2
    rw [atZero] at h
    exact nz _ known.1 (appendWord (by decide) h)⟩

private def branch (more : Step cls stop need) : Step cls stop need := fun v fs ns => do
  let i := opcode (code cls) v.pc
  let inc := i.apUpdate == .add1
  let regs := reg v.pc v.ap v.fp
  let d := ((registerAddress regs i.dstRegister).offset + i.off0).toNat
  let x := ((registerAddress regs i.op0Register).offset + i.off1).toNat
  let ⟨win⟩ ← window (code cls) v.pc v.ap v.fp d x
  let ⟨src⟩ ← ensure (source regs i = some (.cell ⟨0,v.pc+1⟩))
  let k := nextWord cls v.pc
  let ⟨value⟩ ← imm cls (v.pc+1) k
  let ⟨how⟩ ← ensure (Uses i .unconstrained .nop .regular
    (if inc then .add1 else .regular) .jnz)
  let ⟨size⟩ ← ensure (i.size = 2)
  let ⟨delta⟩ ← ensure ((Fin.ofNat feltModulus v.pc + Felt.ofNat k).val = v.pc+k)
  let dest := {v with pc := v.pc+k, ap := v.ap+inc.toNat}
  let skip := {v with pc := v.pc+2, ap := v.ap+inc.toNat}
  let ⟨taken⟩ ← (if zero : Fact.lit d 0 ∈ fs then
    some (⟨fun _ _ rows nz _ => False.elim (nz d List.mem_cons_self (rows _ zero))⟩ :
      PLift (Leads cls stop need dest fs (d::ns))) else more dest fs (d::ns))
  let ⟨fall⟩ ← (if let some ⟨nz⟩ := positive fs ns d then
    some (⟨fun _ _ rows known _ => False.elim (nz _
      (fun f mem => rows f (List.mem_cons_of_mem _ mem)) known (rows _ List.mem_cons_self))⟩ :
      PLift (Leads cls stop need skip (.lit d 0::fs) ns)) else more skip (.lit d 0::fs) ns)
  return ⟨by
    rintro m last prog tag rows nz ⟨saved,_,walk⟩
    obtain ⟨dst,n,rd,tail,_⟩ := jumpIf prog walk d x k inc win src (value prog) how size delta
    split at tail
    · rename_i h
      exact fall prog tag (cons rows ((slot_eq rd).trans h)) nz ⟨saved,n,tail⟩
    · rename_i h
      refine taken prog tag rows ?_ ⟨saved,n,tail⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | old
      · exact fun bad => h ((slot_eq rd).symm.trans bad)
      · exact nz j old⟩

private def visit (more : Step cls stop need) : Step cls stop need := fun v fs ns => do
  if reached : stop = .next v then
    let ⟨found⟩ ← ensure (need.found fs ns = true)
    return ⟨by
      intro m last _ _ rows nz live
      rw [reached]
      exact ⟨live,need.sound found rows nz⟩⟩
  let i := opcode (code cls) v.pc
  match i.opcode with
  | .call => enter more v fs ns
  | .ret => unwind more v fs ns
  | .assertEq => insert more v fs ns
  | .nop =>
    match i.pcUpdate with
    | .jnz => branch more v fs ns
    | .jumpRel =>
      let ⟨go⟩ ← jump cls v.pc v.ap v.fp
      let ⟨tail⟩ ← more {v with pc := v.pc+nextWord cls v.pc} fs ns
      return ⟨fun prog tag rows nz h => tail prog tag rows nz ⟨h.1,go prog h.2⟩⟩
    | .regular =>
      let ⟨go⟩ ← space cls v.pc v.ap v.fp (nextWord cls v.pc)
      let ⟨tail⟩ ← more {v with pc := v.pc+2, ap := v.ap+nextWord cls v.pc} fs ns
      return ⟨fun prog tag rows nz h => tail prog tag rows nz ⟨h.1,go prog h.2⟩⟩
    | _ => none

def scan (cls : Class) (stop : Stop) (need : Need) : Nat → Step cls stop need
  | 0 => fun _ _ _ => none
  | n+1 => visit (scan cls stop need n)

end Scan

/-- A static class test. Fuel limits the reader only. Accepted executions
have no extra step bound from this test. -/
def covers (cls : Class) (start : Point) (ns : List Nat) (stop : Stop) (need : Need) :=
  (Scan.scan cls stop need 384 start [] ns).isSome

theorem covers_sound {cls start ns stop need m last}
    (ok : covers cls start ns stop need = true) (prog : Program m (code cls))
    (tag : slot m (last-3) = word 0) (nz : Nonzero m ns) (live : start.Live m last) :
    stop.Holds m last ∧ need.Holds m :=
  ((Scan.scan cls stop need 384 start [] ns).get ok).down prog tag (by simp [All]) nz live

#print axioms covers_sound
end MeteredOZ.Spend
