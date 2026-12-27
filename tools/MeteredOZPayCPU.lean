import MeteredOZPayStep

/-! Assess the proposed transfer trajectory using the payment symbolic
checker across each branch. The constant multiplication fallback
uses the same decoded VM instruction and concrete operands. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredPayment.Progress
open MeteredOZ.Spend
open private checked loadCell liftResult representative from MeteredPaymentCPU

namespace MeteredOZ.Pay.Plan

def edgeCheck (u : Branch) (t : Tape) (size : Nat) (r next : Registers) :
    Test (∀ (x : Data), Fits u x → ∀ (c : Statement) (m : Store),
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
  let ⟨yes⟩ ← advance u r i d a b next
  return ⟨by
    intro x fit c m origin len same
    have covers : c.Covers r i := by simpa [Statement.Covers,origin,len] using inside
    exact checked (x := x) (d := d) (a := a) (b := b)
      same h decode valid covers stone hd ha hb
      (rd x m same) (ra x m same) (rb x m same) (yes x fit)⟩

def Runs (u : Branch) (t : Tape) (size : Nat) (last r : Registers) (rows : List Registers) :=
  ∀ (x : Data), Fits u x → ∀ (c : Statement) (m : Store),
    c.programBase = ⟨0,0⟩ → c.program.size = size → m.read = read t x → c.final = last →
    checkSteps c m r rows

private def validateRows (u : Branch) (t : Tape) (size : Nat) (last : Registers) :
    (r : Registers) → (rows : List Registers) → Test (Runs u t size last r rows)
  | r, [] => do
    let ⟨ok⟩ ← validate u.path t size last r []
    return ⟨fun x h => ok x h.ready⟩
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
  (validateRows p.b (p.cached cls) (image cls).size (exitReg p.top) (initial p.b.route.entry) p.rows).isSome

theorem cpu_sound {p : Plan} {cls : Class} (ok : p.cpu cls) :
    Runs p.b (p.tape cls) (image cls).size (exitReg p.top) (initial p.b.route.entry) p.rows := by
  rw [← cached_eq]
  exact ((validateRows p.b (p.cached cls) (image cls).size (exitReg p.top)
    (initial p.b.route.entry) p.rows).get ok).down

#print axioms cached_eq
#print axioms cpu_sound
end MeteredOZ.Pay.Plan
