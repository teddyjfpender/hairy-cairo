import MeteredOZRotationFrame

/-! Public construction over arbitrary well-typed states and caller values.
Specialize the candidate reader to the selected replacement address before
using the theorem. No private frame is an input. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress

namespace MeteredOZ.Rotation
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def target (table : Table) (cls : Class) (p : Track) :=
  MeteredABI.validate table && decide (cls.entries = table.map Prod.fst) &&
  recognizes cls && p.confirms cls

def valid (p : Track) (q : Query) :=
  q.caller < 2^251 && q.address < 2^251 && p.minimum ≤ q.budget && q.budget ≤ 2^63 &&
  p.steps ≤ q.limit && q.before.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus) &&
  q.before.get ownerKey < 2^251 && 0 < p.replacement && p.replacement < 2^251 &&
  decide ((p.route = .denied ↔ q.caller ≠ q.before.get ownerKey) ∧
    (p.route = .late → q.budget < 98220))

def data (p : Track) (q : Query) : Data :=
  ⟨q.caller,q.address,q.before.get ownerKey,0,0,0,0,q.budget+p.shift⟩

def build (cls : Class) (p : Track) (q : Query) : Evidence :=
  let x := data p q
  ⟨p.request cls q.before x q.limit,entry,p.receipt q.before x,
    p.witness cls q.before x q.limit⟩

variable {cls : Class} {table : Table} {q : Query} {p : Track}

private theorem prepared (funded : valid p q) : p.Funded (data p q) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at funded
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨who,address⟩,enough⟩,budget⟩,_⟩,_⟩,live⟩,_⟩,typed⟩,denied,late⟩ := funded
  have shift : p.shift ≤ 62990 := Track.coordinateBound p
  have large : p.law.prepay ≤ q.budget+p.shift := by
    refine Nat.le_trans ?_ (Nat.add_le_add_right enough p.shift)
    rw [Track.coordinate]
    unfold Track.minimum Track.law
    cases p.route <;> decide
  have zero : 0 < MeteredPayment.B := by decide
  refine ⟨⟨who,address,live,zero,zero,zero,zero,show q.budget+p.shift < 2^64 by omega,
    large,.inr (.inr ?_)⟩,typed,?_⟩
  · simp only [Track.law,Path.select,data,denied]
    split <;> simp_all [MeteredPayment.B]
  · simpa [data]

/-- Existence, real gas, step count, exact return and final world. The
minimum for each route applies to the construction. The separate safety
theorem does not presume any of these route choices. -/
theorem rotation_progress (ok : target table cls p) (funded : valid p q) :
    let ev := build cls p q
    MeteredOZ.accepted table ev ∧ ev.entry = entry ∧
    ev.request = ⟨.cairoTesting222,cls,.external,⟨q.caller,q.address,entry.selector,false⟩,
      #[Felt.ofNat p.replacement],q.budget,q.before,q.limit⟩ ∧
    ev.result.outcome = ⟨decide (p.route ≠ .success),p.answer⟩ ∧
    ev.result.after = (if p.route = .success then rotate q.before p.replacement else q.before) ∧
    ev.result.steps = p.steps ∧ ev.result.remaining = q.budget-p.cost := by
  have ready := prepared funded
  have proof := Bool.and_eq_true_iff.mp ok
  have dispatch := (Bool.and_eq_true_iff.mp proof.1).1
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at funded
  obtain ⟨⟨⟨⟨⟨⟨_,steps⟩,cells⟩,_⟩,_⟩,_⟩,_⟩ := funded
  have frame := Track.complete proof.2 ready rfl cells steps
  have accepted : MeteredOZ.accepted table (build cls p q) := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨dispatch,(Bool.and_eq_true_iff.mp frame).2⟩,frame⟩
  refine ⟨accepted,rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [build,Track.request,Track.ctx,data]
  · change q.budget+p.shift-(p.shift+p.cost) = q.budget-p.cost
    rw [← Nat.sub_sub,Nat.add_sub_cancel]

#print axioms rotation_progress
end MeteredOZ.Rotation
