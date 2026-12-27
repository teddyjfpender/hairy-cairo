import MeteredOZApprovalTape

/-! Actors specialize the address and map calculations. Check every
instruction against the VM semantics for arbitrary amount limbs and
gas, including the instructions with literal multipliers. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredPayment.Progress
open MeteredOZ.Spend
open private checked loadCell liftResult from MeteredPaymentCPU

namespace MeteredOZ.Approval.Plan

private def fixed (t : Tape) (size : Nat) (r next : Registers) :
    Test (∀ (x : Data), Ready .success x → ∀ (c : Statement) (m : Store),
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

private def validateRows (t : Tape) (size : Nat) (last : Registers) :
    (r : Registers) → (rows : List Registers) → Test (Chain .success t size last r rows)
  | r, [] => validate .success t size last r []
  | r, n :: tail => do
    let ⟨first⟩ ← step .success t size r n <|> fixed t size r n
    let ⟨rest⟩ ← validateRows t size last n tail
    return ⟨by
      intro x ok c m origin len same fin
      exact Bool.and_eq_true_iff.mpr
        ⟨first x ok c m origin len same,rest x ok c m origin len same fin⟩⟩

/-- Recomputing an entire stack and its map hash per operand would
obscure the cost of checking instructions. Collect each segment once. -/
structure Buffer where
  get : Int → Array Cell

def store (f : Int → Array Cell) : List Int → Buffer
  | [] => ⟨f⟩
  | i :: ks =>
    let xs := f i
    let tail := store f ks
    ⟨fun j => if j = i then xs else tail.get j⟩

theorem store_eq (f : Int → Array Cell) (ids : List Int) : (store f ids).get = f := by
  induction ids with
  | nil => rfl
  | cons i ks ih =>
    funext j
    simp only [store,ih]
    split <;> simp_all

def pieces : List Int := [0,1,2,3,4,6,8,32,33,34,35]

def cached (p : Plan) (cls : Class) : Tape :=
  let segments := store (p.segment cls) pieces
  fun addr => if base addr.segment ≤ addr.offset then
    (segments.get addr.segment)[addr.offset - base addr.segment]?
  else none

def cpu (p : Plan) (cls : Class) :=
  (validateRows (p.cached cls) (image cls).size (exitReg p.top) (initial approveEntry) p.rows).isSome

theorem cpu_sound {p : Plan} {cls : Class} (ok : p.cpu cls) :
    Chain .success (p.tape cls) (image cls).size (exitReg p.top) (initial approveEntry) p.rows := by
  have eq : cached p cls = tape p cls := by simp only [cached,store_eq]; rfl
  rw [← eq]
  exact ((validateRows (p.cached cls) (image cls).size (exitReg p.top)
    (initial approveEntry) p.rows).get ok).down

#print axioms store_eq
#print axioms cpu_sound
end MeteredOZ.Approval.Plan
