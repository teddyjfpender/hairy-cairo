import MeteredOZRotationTape

/-! The public replacement is fixed at specialization time. Its high limb
is therefore multiplied as an ordinary constant at PC 256. All other rows
use the existing symbolic CPU validator unchanged. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredPayment.Progress
open private checked loadCell representative liftResult from MeteredPaymentCPU

namespace MeteredOZ.Rotation
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Check a single concrete operand triple against the VM's real finish
function. No field arithmetic is supplied by the trajectory. -/
private def constantStep (p : Path) (t : Tape) (size : Nat) (r next : Registers) :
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
  let ⟨.fixed d,rd⟩ ← loadCell t ad | none
  let ⟨.fixed a,ra⟩ ← loadCell t ax | none
  let ⟨ay,hb⟩ ← liftResult (op1Address r i ax (some a))
  let ⟨.fixed b,rb⟩ ← loadCell t ay | none
  let ⟨yes⟩ ← ensure ((finish r i ⟨d,a,b⟩).toOption = some next)
  return ⟨by
    intro x _ c m origin len same
    have covers : c.Covers r i := by simpa [Statement.Covers,origin,len] using inside
    exact checked (x := x) (d := .fixed d) (a := .fixed a) (b := .fixed b)
      same h decode valid covers stone hd ha hb
      (rd x m same) (ra x m same) (rb x m same) (fromOption yes)⟩

private def validateRows (p : Path) (t : Tape) (size : Nat) (last : Registers) :
    (r : Registers) → (rows : List Registers) → Test (Chain p t size last r rows)
  | r, [] => validate p t size last r []
  | r, n :: tail => do
    let ⟨first⟩ ← if r.pc.offset = 256 then constantStep p t size r n else step p t size r n
    let ⟨rest⟩ ← validateRows p t size last n tail
    return ⟨by
      intro x ok c m origin len same fin
      exact Bool.and_eq_true_iff.mpr
        ⟨first x ok c m origin len same,rest x ok c m origin len same fin⟩⟩

def Track.cpu (p : Track) (cls : Class) :=
  (validateRows p.law (p.tape cls) (image cls).size (exitReg p.height) (initial entry) p.rows).isSome

theorem Track.cpu_sound {p : Track} {cls : Class} (ok : p.cpu cls) :
    Chain p.law (p.tape cls) (image cls).size (exitReg p.height) (initial entry) p.rows :=
  ((validateRows p.law (p.tape cls) (image cls).size (exitReg p.height)
    (initial entry) p.rows).get ok).down

#print axioms Track.cpu_sound
end MeteredOZ.Rotation
