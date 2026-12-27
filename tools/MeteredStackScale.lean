import MeteredPaymentFlow

/-! Recover a field multiplication from a direct stack operand and a literal
proved on the current path. The other factor may come from any accepted
witness. No integer bound or uniqueness of a quotient follows from this rule. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Execution.Base
open MeteredTrace MeteredPrice MeteredExit

namespace MeteredPayment

/-- The destination and variable source are decoded from the instruction.
The scale fact holds for every execution satisfying the incoming path facts. -/
structure StackScale (q : Class) (pc ap fp k : Nat) (fs : List Fact) where
  dst : Nat
  operand : Nat
  forced : ∀ {m last}, Program m (code q) → All m fs → At m last pc ap fp →
    (Fact.scale dst operand k).Holds m

/-- Check a stack multiplication by the requested coefficient. Both inputs
must be actual stack reads. If both are known to equal the coefficient,
use the left input as the literal. Immediate factors still use `scaled`. -/
def stackScaled (q : Class) (pc ap fp k : Nat) (fs : List Fact) :
    Option (StackScale q pc ap fp k fs) := do
  let i := opcode (code q) pc
  let regs := reg pc ap fp
  let d := ((registerAddress regs i.dstRegister).offset + i.off0).toNat
  let x := ((registerAddress regs i.op0Register).offset + i.off1).toNat
  let base := if i.op1Addr == .ap then ap else fp
  let y := (Int.ofNat base + i.off2).toNat
  let ⟨win⟩ ← window (code q) pc ap fp d x
  let ⟨op⟩ ← ensure (i.opcode = .assertEq ∧ i.res = .mul)
  let ⟨src⟩ ← ensure (source regs i = some (.cell ⟨1,y⟩))
  let left := decide (Fact.lit x k ∈ fs)
  let ⟨known⟩ ← ensure (Fact.lit (if left then x else y) k ∈ fs)
  return ⟨d,if left then y else x,by
    rintro m last prog seen ⟨_,walk⟩
    obtain ⟨_,_,_,_,_,_,_,hu,hv,atRight,cell,res,check,_⟩ := takeStep prog walk d x win
    have hz := slot_eq (reads src atRight cell)
    have hx := slot_eq hv
    dsimp only [i] at op
    simp only [Asserts,op.1] at check
    simp only [ResultRule,op.2] at res
    obtain ⟨l,r,rfl,rfl,eq⟩ := res
    have mulEq := (slot_eq hu).trans (Option.some.inj (check.symm.trans eq))
    have literal := seen _ known
    dsimp only [Fact.Holds] at literal ⊢
    cases h : left <;> simp only [h,Bool.false_eq_true,↓reduceIte] at literal ⊢
    · have same : r = Felt.ofNat k := Value.felt.inj (hz.symm.trans literal)
      exact ⟨l,hx,same ▸ mulEq⟩
    · have same : l = Felt.ofNat k := Value.felt.inj (hx.symm.trans literal)
      exact ⟨r,hz,mulEq.trans (by rw [same,mul_comm])⟩⟩

namespace Flow
variable {q : Class} {t : Goal}

/-- Pass a checked scale fact to the next reader. Validate the register
transition separately from the operand equation and preserve the call stack. -/
def stackScale (k : Nat) (next : Reader q t) : Reader q t := fun pc ap fp ks fs => do
  let i := opcode (code q) pc
  let inc := i.apUpdate == .add1
  let ⟨move⟩ ← assertion q pc ap fp i.size inc
  let row ← stackScaled q pc ap fp k fs
  let ⟨more⟩ ← next (pc+i.size) (ap+inc.toNat) fp ks (.scale row.dst row.operand k :: fs)
  return ⟨fun prog zero saved seen here =>
    more prog zero saved (cons seen (row.forced prog seen here)) (move prog here)⟩

/-- A successful check proves the continuation goal on every successful
execution of this path, including the incoming stack and return constraints. -/
theorem stackScale_sound {k pc ap fp : Nat} {ks : Frames} {fs : List Fact}
    {next : Reader q t} (ok : (stackScale k next pc ap fp ks fs).isSome) :
    Bound q t pc ap fp ks fs :=
  ((stackScale k next pc ap fp ks fs).get ok).down

#print axioms stackScaled
#print axioms stackScale
#print axioms stackScale_sound
end Flow
end MeteredPayment
