import MeteredPaymentStep

/-! The constructive CPU certificate. There is no compiler-specific instruction
decoder. Resolve each operand with the VM functions, then prove the entire
trace over inputs and any concrete instantiation of the symbolic memory. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


abbrev Tape := Address → Option Cell

def read (t : Tape) (x : Data) : MemoryView := fun a => (t a).map (Cell.eval x)

private def liftResult {α ε : Type} (e : Except ε α) : Option {v // e = .ok v} :=
  match e with
  | .ok v => some ⟨v,rfl⟩
  | .error _ => none

private def loadCell (t : Tape) (a : Address) :
    Option {v // ∀ (x : Data) (m : Store), m.read = read t x →
      readCell m a = .ok (Cell.eval x v)} :=
  match h : t a with
  | some v => some ⟨v,by
    intro x m same
    simp [readCell,same,read,h]⟩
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
    {ad ax ay : Address} (same : m.read = read t x)
    (wordAt : t r.pc = some (.fixed (.felt v)))
    (decode : decodeInstruction v.val = .ok i) (valid : RegistersValid r)
    (inside : c.Covers r i) (stone : i.opcodeExtension = .stone)
    (hd : dstAddress r i = .ok ad) (ha : op0Address r i = .ok ax)
    (hb : op1Address r i ax (some (representative a)) = .ok ay)
    (rd : readCell m ad = .ok (d.eval x)) (ra : readCell m ax = .ok (a.eval x))
    (rb : readCell m ay = .ok (b.eval x)) (doneStep : finish r i (triple x d a b) = .ok next) :
    edge c m r next := by
  have pc : readCell m r.pc = .ok (.felt v) := by
    simp [readCell,same,read,wordAt,Cell.eval]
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

def step (p : Path) (t : Tape) (size : Nat) (r next : Registers) :
    Test (∀ (x : Data), Ready p x → ∀ (c : Statement) (m : Store),
      c.programBase = ⟨0,0⟩ → c.program.size = size → m.read = read t x → edge c m r next) := do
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
  let ⟨ok⟩ ← finishStep p r i d a b next
  return ⟨by
    intro x fits c m base len same
    have covers : c.Covers r i := by simpa [Statement.Covers,base,len] using inside
    exact checked (x := x) same h decode valid covers stone hd ha hb
      (rd x m same) (ra x m same) (rb x m same) (ok x fits)⟩

def Chain (p : Path) (t : Tape) (size : Nat) (last r : Registers) (rows : List Registers) :=
  ∀ (x : Data), Ready p x → ∀ (c : Statement) (m : Store),
    c.programBase = ⟨0,0⟩ → c.program.size = size → m.read = read t x → c.final = last →
    checkSteps c m r rows

def validate (p : Path) (t : Tape) (size : Nat) (last : Registers) :
    (r : Registers) → (rows : List Registers) → Test (Chain p t size last r rows)
  | r, [] => do
    let ⟨ok⟩ ← ensure (r = last)
    return ⟨by
      intro _ _ c _ _ _ _ fin
      simp [checkSteps,ok,fin]⟩
  | r, n :: tail => do
    let ⟨first⟩ ← step p t size r n
    let ⟨rest⟩ ← validate p t size last n tail
    return ⟨by
      intro x fits c m base len same fin
      exact Bool.and_eq_true_iff.mpr
        ⟨first x fits c m base len same,rest x fits c m base len same fin⟩⟩

theorem sound {p : Path} {t : Tape} {size : Nat} {last r : Registers}
    {rows : List Registers} (ok : (validate p t size last r rows).isSome) :
    Chain p t size last r rows := ((validate p t size last r rows).get ok).down

#print axioms checked
#print axioms sound
end MeteredPayment.Progress
