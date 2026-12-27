import MeteredOZWideStep

/-! Assess the proposed transfer trajectory with the affine symbolic
checker across each branch. The constant multiplication fallback
uses the same decoded VM instruction and concrete operands. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress (base)
open private liftResult from MeteredPaymentCPU

namespace MeteredOZ.Wide.Plan

private def loadCell (t : Tape) (a : Address) :
    Option {v // ∀ (x : Data) (m : Store), m.read = Wide.read t x →
      readCell m a = .ok (Cell.eval x v)} :=
  match h : t a with
  | some v => some ⟨v,by
    intro x m same
    simp [readCell,same,Wide.read,h]⟩
  | none => none

private def representative : Cell → Value
  | .fixed v => v
  | .sym _ => word 0

private theorem indirect (r : Registers) (i : DecodedInstruction) (a : Address)
    (v : Cell) (x : Data) :
    op1Address r i a (some (v.eval x)) = op1Address r i a (some (representative v)) := by
  cases v with
  | fixed _ => rfl
  | sym _ => cases e : i.op1Addr <;> simp [op1Address,e,Cell.eval,representative,word]

private theorem checked {c : Statement} {t : Tape} {m : Store} {x : Data}
    {r next : Registers} {d a b : Cell} {v : Felt} {i : DecodedInstruction}
    {ad ax ay : Address} (same : m.read = Wide.read t x)
    (wordAt : t r.pc = some (.fixed (.felt v)))
    (decode : decodeInstruction v.val = .ok i) (valid : RegistersValid r)
    (inside : c.Covers r i) (stone : i.opcodeExtension = .stone)
    (hd : dstAddress r i = .ok ad) (ha : op0Address r i = .ok ax)
    (hb : op1Address r i ax (some (representative a)) = .ok ay)
    (rd : readCell m ad = .ok (d.eval x)) (ra : readCell m ax = .ok (a.eval x))
    (rb : readCell m ay = .ok (b.eval x)) (doneStep : finish r i (triple x d a b) = .ok next) :
    edge c m r next := by
  have pc : readCell m r.pc = .ok (.felt v) := by
    simp [readCell,same,Wide.read,wordAt,Cell.eval]
  have first : fetch m r = .ok i := by
    simp [fetch,pc,bind,Except.bind,decode,Except.mapError]
  have rest : readOperands m r i = .ok (triple x d a b) := by
    simp [readOperands,hd,ha,rd,ra,indirect,hb,rb,triple,bind,Except.bind,pure,Except.pure]
  unfold edge
  rw [if_pos valid,first]
  simp only [decide_eq_true inside,decide_eq_true stone,rest]
  change (finish r i (triple x d a b)).toOption == some next
  rw [doneStep]
  simp [Except.toOption]

def edgeCheck (u : Branch) (t : Tape) (size : Nat) (r next : Registers) :
    Test (∀ (x : Data), Fits u x → ∀ (c : Statement) (m : Store),
      c.programBase = ⟨0,0⟩ → c.program.size = size → m.read = Wide.read t x → edge c m r next) := do
  let some (.fixed (.felt v)) ← pure (t r.pc) | none
  let ⟨h⟩ ← ensure (t r.pc = some (.fixed (.felt v)))
  let ⟨i,decode⟩ ← liftResult (decodeInstruction v.val)
  let ⟨stone⟩ ← ensure (i.opcodeExtension = .stone)
  let ⟨valid⟩ ← ensure (RegistersValid r)
  let ⟨inside⟩ ← ensure (r.pc.segment = 0 ∧ r.pc.offset + i.size ≤ size)
  let ⟨ad,hd⟩ ← liftResult (dstAddress r i)
  let ⟨ax,ha⟩ ← liftResult (op0Address r i)
  let ⟨d,rd⟩ ← loadCell t ad
  let ⟨a,ra⟩ ← loadCell t ax
  let ⟨ay,hb⟩ ← liftResult (op1Address r i ax (some (representative a)))
  let ⟨b,rb⟩ ← loadCell t ay
  let ⟨yes⟩ ← advance u r i d a b next
  return ⟨by
    intro x fit c m origin len same
    have covers : c.Covers r i := by simpa [Statement.Covers,origin,len] using inside
    exact checked (x := x) (d := d) (a := a) (b := b)
      same h decode valid covers stone hd ha hb
      (rd x m same) (ra x m same) (rb x m same) (yes x fit)⟩

def Runs (u : Branch) (t : Tape) (size : Nat) (last r : Registers) (rows : List Registers) :=
  ∀ (x : Data), Fits u x → ∀ (c : Statement) (m : Store),
    c.programBase = ⟨0,0⟩ → c.program.size = size → m.read = Wide.read t x → c.final = last →
    checkSteps c m r rows

private def validateRows (u : Branch) (t : Tape) (size : Nat) (last : Registers) :
    (r : Registers) → (rows : List Registers) → Test (Runs u t size last r rows)
  | r, [] => do
    let ⟨ok⟩ ← ensure (r = last)
    return ⟨by
      intro _ _ c _ _ _ _ fin
      simp [checkSteps,ok,fin]⟩
  | r, n :: tail => do
    let ⟨first⟩ ← edgeCheck u t size r n
    let ⟨rest⟩ ← validateRows u t size last n tail
    return ⟨by
      intro x ok c m origin len same fin
      exact Bool.and_eq_true_iff.mpr
        ⟨first x ok c m origin len same,rest x ok c m origin len same fin⟩⟩

/-- Random access to the original image without constructing a new
array of every instruction for each operand. The two appended cells
are part of the testing profile and checked in the same memory. -/
def cached (p : Plan) (cls : Class) : Tape := fun loc =>
  if loc.segment = 0 then
    if loc.offset = cls.code.size+1 then some (addr 6 0)
    else if loc.offset = cls.code.size then some (.fixed (.felt (Felt.ofNat 0x208b7fff7fff7ffe)))
    else cls.code[loc.offset]?.map (fun v => .fixed (.felt v))
  else p.tape cls loc

theorem cached_eq (p : Plan) (cls : Class) : p.cached cls = p.tape cls := by
  funext ⟨s,i⟩
  by_cases h : s = 0
  · subst s
    simp [cached,tape,base,segment,image,Array.getElem?_push]
  · simp [cached,h]

def cpu (p : Plan) (cls : Class) :=
  (validateRows p.b (p.cached cls) (image cls).size (exitReg p.top) (initial p.b.entry) p.rows).isSome

theorem cpu_sound {p : Plan} {cls : Class} (ok : p.cpu cls) :
    Runs p.b (p.tape cls) (image cls).size (exitReg p.top) (initial p.b.entry) p.rows := by
  rw [← cached_eq]
  exact ((validateRows p.b (p.cached cls) (image cls).size (exitReg p.top)
    (initial p.b.entry) p.rows).get ok).down

#print axioms cached_eq
#print axioms cpu_sound
end MeteredOZ.Wide.Plan
