import HairyCairoChecker.SierraCasm.AutomaticRun

/-!
# What a run says about an arbitrary memory

`expand` turns "the machine halts in this state" into a formula about the cells, with a proof in both directions.
Only the code words are fixed; every other cell is unknown. It follows a bounded number of steps and splits the
formula at a conditional jump. Where it cannot go on, the statement about the run stays in the formula.
-/

namespace HairyCairoChecker.Source.Invert

open HairyCairoSpec HairyCairoSpec.Casm

/-- An arbitrary total witness. -/
abbrev Cells := Nat → Felt
/-- Total memory in the partial CPU model. -/
def mem (m : Cells) : Memory := fun i => some (m i)

private theorem rule (m : Cells) {s t : Registers} {w : Felt} {i : Instruction}
    {d a b : Nat} (fetch : m s.pc = w) (dec : decode w.val = some i)
    (base : i.opcodeExtension = .stone)
    (dst : addr (s.base i.dstRegister) i.off0.val = some d)
    (op0 : addr (s.base i.op0Register) i.off1.val = some a)
    (op1 : op1Address i s (m a) = some b) :
    let o : Operands := ⟨m d,m a,m b,computeRes i.res (m a) (m b)⟩
    Step (mem m) s t ↔ opcodeHolds i s o ∧ nextPc i s o = some t.pc ∧
      nextAp i s o = some t.ap ∧ nextFp i s o = t.fp := by
  constructor
  · intro step
    cases step with
    | @mk _ _ o _ _ _ get decode' _ dst' op0' hd ha op1' hb res ok pc ap fp =>
      simp only [mem,fetch,Option.some.injEq] at get
      subst_vars
      rw [dec] at decode'
      cases decode'
      rw [dst] at dst'; cases dst'
      rw [op0] at op0'; cases op0'
      cases o
      simp only [mem,Option.some.injEq] at hd ha
      subst_vars
      rw [op1] at op1'; cases op1'
      simp only [mem,Option.some.injEq] at hb
      subst_vars
      simp only [vmRes,base] at res
      subst_vars
      exact ⟨ok,pc,ap,fp⟩
  · rintro ⟨ok,pc,ap,fp⟩
    exact .mk (o := ⟨m d,m a,m b,computeRes i.res (m a) (m b)⟩) (congrArg some fetch) dec (by simp [extensionHolds,base]) dst op0 rfl rfl op1
      rfl (by simp [vmRes,base]) ok pc ap fp

private theorem zeroAddr (n : Nat) : addr n 0 = some n := by simp [addr]

/-- Run up to the first execution of the caller's sentinel. -/
def Halt (m : Nat → Felt) (s t : Registers) : Prop :=
  ∃ n, RunIn (mem m) (fun pc => pc ≠ 0) n s t ∧ t.pc = 0

theorem haltZero (m : Cells) (s t : Registers) (z : s.pc = 0) :
    Halt m s t ↔ t = s := by
  constructor
  · rintro ⟨n,path,_⟩
    exact (path.stop fun h => h z).2
  · rintro rfl
    exact ⟨0, .done _, z⟩

private theorem follow {m : Cells} {s : Registers} {cond : Prop}
    {pc ap fp : Nat} (live : s.pc ≠ 0)
    (effect : ∀ u, Step (mem m) s u ↔ cond ∧ some pc = some u.pc ∧ some ap = some u.ap ∧ fp = u.fp)
    (t : Registers) : Halt m s t ↔ cond ∧ Halt m ⟨pc,ap,fp⟩ t := by
  constructor
  · rintro ⟨n,path,z⟩
    cases path with
    | done => exact (live z).elim
    | @step n _ u _ _ h tail =>
      obtain ⟨ok,hp,ha,hf⟩ := (effect u).mp h
      have eq : u = ⟨pc,ap,fp⟩ := by
        cases u; simp_all
      exact ⟨ok,n,eq ▸ tail,z⟩
  · rintro ⟨ok,n,tail,z⟩
    exact ⟨n+1,.step live ((effect _).mpr ⟨ok,rfl,rfl,rfl⟩) tail,z⟩

/-- Only code words used during inversion need to be fixed. -/
def Matches (m : Cells) (xs : List (Nat × Nat)) :=
  ∀ q ∈ xs, m q.1 = Felt.ofNat' q.2

private def lookup {m : Cells} {xs : List (Nat × Nat)} (h : Matches m xs)
    (a : Nat) : Option {w : Felt // m a = w} := do
  let some ⟨(b,w),mem⟩ := xs.attach.find? (·.val.1 == a) | none
  if eq : b = a then return ⟨Felt.ofNat' w,eq ▸ h (b,w) mem⟩
  else none

private def operand (m : Cells) (i : Instruction) (s : Registers) (a : Nat) :
    Option {b : Nat // op1Address i s (m a) = some b} :=
  if h : i.op1Addr = .op0 ∧ i.off2.val = 0 then
    some ⟨(m a).val, by simpa [op1Address,op1AddressOf,h.1,h.2] using zeroAddr (m a).val⟩
  else (op1Address i s (m a)).attach

private def obligation (i : Instruction) (s : Registers) (o : Operands) :
    {P : Prop // opcodeHolds i s o ↔ P} :=
  if op : i.opcode = .assertEq then
    match r : o.res with
    | some v => ⟨v = o.dst,by simp [opcodeHolds,op,r]⟩
    | none => ⟨False,by simp [opcodeHolds,op,r]⟩
  else ⟨opcodeHolds i s o,Iff.rfl⟩

/-- A formula and its bidirectional proof. -/
abbrev ResultAt (m : Cells) (s t : Registers) := {P : Prop // Halt m s t ↔ P}

-- Split the *formula* on a JNZ. The registers in each continuation are
-- concrete even while the condition remains a free witness.
private def target (m : Cells) (t : Registers) (i : Instruction) (s : Registers)
    (o : Operands) (ap fp : Nat) (k : (u : Registers) → ResultAt m u t) :
    Option {z : Nat × Prop // nextPc i s o = some z.1 ∧
      (Halt m ⟨z.1,ap,fp⟩ t ↔ z.2)} := do
  if hz : i.pcUpdate = .jnz then
    let a := s.pc+i.size
    let b := (s.pc+o.op1.val)%PRIME
    let l := k ⟨a,ap,fp⟩
    let r := k ⟨b,ap,fp⟩
    return ⟨(if o.dst = 0 then a else b, if o.dst = 0 then l.val else r.val),by
      exact ⟨by simp [nextPc,hz,a,b], by
        change Halt m ⟨if o.dst = 0 then a else b,ap,fp⟩ t ↔ if o.dst = 0 then l.val else r.val
        split
        · exact l.property
        · exact r.property⟩⟩
  let ⟨pc,eq⟩ ← (nextPc i s o).attach
  if i.opcode = .ret then
    return ⟨(pc,Halt m ⟨pc,ap,fp⟩ t),eq,Iff.rfl⟩
  let r := k ⟨pc,ap,fp⟩
  return ⟨(pc,r.val),eq,r.property⟩

private def decodeOne {m : Cells} {xs : List (Nat × Nat)} (h : Matches m xs)
    (s t : Registers) (k : (u : Registers) → ResultAt m u t) :
    Option (ResultAt m s t) := do
  if live : s.pc ≠ 0 then
    let ⟨w,fetch⟩ ← lookup h s.pc
    let ⟨i,dec⟩ ← (decode w.val).attach
    if base : i.opcodeExtension = .stone then
      let ⟨d,hd⟩ ← (addr (s.base i.dstRegister) i.off0.val).attach
      let ⟨a,ha⟩ ← (addr (s.base i.op0Register) i.off1.val).attach
      let ⟨b,hb⟩ ← operand m i s a
      let ⟨v,hv⟩ ← if i.op1Addr == .imm then lookup h b else some (⟨m b,rfl⟩ : {x // m b = x})
      let o : Operands := ⟨m d,m a,v,computeRes i.res (m a) v⟩
      let ⟨ap,hap⟩ ← (nextAp i s o).attach
      let fp := nextFp i s o
      let ⟨(pc,after),hp,rest⟩ ← target m t i s o ap fp k
      let ⟨cond,holds⟩ := obligation i s o
      have step : Halt m s t ↔ cond ∧ after := by
        dsimp only at rest hp
        rw [← rest]
        apply follow live
        intro u
        have run := rule m (s := s) (t := u) fetch dec base hd ha hb
        simp only [hv] at run
        change Step _ _ _ ↔ opcodeHolds i s o ∧ nextPc i s o = _ ∧ nextAp i s o = _ ∧ fp = _ at run
        rw [holds,hp,hap] at run
        exact run
      if skip : i.opcode = .nop ∨ i.opcode = .ret then
        have ok : cond := holds.mp (by rcases skip with a|a <;> simp [opcodeHolds,a])
        return ⟨after, step.trans (and_iff_right ok)⟩
      return ⟨cond ∧ after,step⟩
    else none
  else none

/-- Bounded symbolic inversion. A missing word, unsupported instruction or
exhausted budget leaves the original execution predicate as an obligation. -/
def expand {m : Cells} {xs : List (Nat × Nat)} (h : Matches m xs) (t : Registers) :
    Nat → (s : Registers) → ResultAt m s t
  | 0, s => ⟨Halt m s t,Iff.rfl⟩
  | n+1, s => (decodeOne h s t (expand h t n)).getD ⟨Halt m s t,Iff.rfl⟩

end HairyCairoChecker.Source.Invert
