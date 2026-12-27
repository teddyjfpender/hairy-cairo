import MeteredOZPayMemory
import MeteredOZPayWords

/-! Validate both physical builtin segments independently. The bounds
and stop addresses refer to the exact stack in the proposal. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress

namespace MeteredOZ.Pay.Plan

variable {p : Plan} {cls : Class} {x : Data} {m : Store}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem atCell {t : Tape} {a : Address} {d : Cell}
    (view : m.read = MeteredPayment.Progress.read t x) (h : t a = some d) :
    m.read a = some (d.eval x) := by simp [view,MeteredPayment.Progress.read,h]

private theorem extent {t : Tape} {z : Builtin.Binding}
    (view : m.read = MeteredPayment.Progress.read t x)
    (hi : ∀ {a : Address} {v : Value}, m.read a = some v → a.segment = z.allocation.segment →
      a.offset < z.allocation.usedCells)
    (top : (t (z.allocation.addr (z.allocation.usedCells-1))).isSome) :
    z.ExactExtent m.read := by
  exact ⟨hi,.inr (by simpa [view,MeteredPayment.Progress.read] using top)⟩

def rcPort (p : Plan) := Port.rc.binding p.rc (p.top-5-2+1)
def hashPort (p : Plan) := Port.pedersen.binding p.hashes (p.top-5-2+0)

def rangeCheck (p : Plan) (cls : Class) :=
  decide p.rcPort.Fits && (p.tape cls ⟨2,p.rc-1⟩).isSome &&
  decide (p.tape cls ⟨1,p.top-5-2+1⟩ = some (.fixed (.relocatable p.rcPort.stop))) &&
  (p.cols 2).all (narrow p.b)

theorem range_ok (fit : Fits p.b x) (ok : p.rangeCheck cls)
    (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    p.rcPort.Valid m.read := by
  simp only [rangeCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fits,last⟩,stop⟩,all⟩ := ok
  let a : Builtin.Allocation := ⟨2,p.rc,p.rc,some ⟨1,p.top-5-2+1⟩⟩
  apply (Builtin.Binding.validate_iff _ _).mp
  change (Builtin.RangeCheck.binding .standard a).validate m
  rw [Builtin.RangeCheck.validate_iff]
  refine ⟨fits,extent view ?_ last,atCell view stop,?_⟩
  · rintro ⟨s,i⟩ v h hs
    change s = 2 at hs
    subst s
    change i < p.rc
    simpa [base,segment,pieces,rc] using bound view (Store.mem_bindings_iff.mpr h)
  · intro i h
    change i < (p.cols 2).size at h
    have tag : p.tape cls ⟨2,i⟩ = some (p.cols 2)[i] := by
      simp [tape,segment,pieces,base,h]
    obtain ⟨f,eq,small⟩ := narrow_ok fit (Array.all_eq_true_iff_forall_mem.mp all _ (Array.getElem_mem h))
    exact ⟨f,(atCell view tag).trans (congrArg some eq),small⟩

def tripleOK (t : Tape) (i : Nat) : Bool :=
  match t ⟨8,i⟩,t ⟨8,i+1⟩ with
  | some (.fixed (.felt u)),some (.fixed (.felt v)) =>
    decide (t ⟨8,i+2⟩ = some (.fixed (.felt (Builtin.Pedersen.hash u v))))
  | _,_ => false

private theorem triple_ok {t : Tape} {i : Nat} (ok : tripleOK t i)
    (view : m.read = MeteredPayment.Progress.read t x) :
    Builtin.Pedersen.ValidInstance m.read ⟨8,i⟩ := by
  unfold tripleOK at ok
  split at ok
  · rename_i u v ha hb
    refine ⟨u,v,(Builtin.Pedersen.inputs_iff _ _ _ _).mpr ?_,?_⟩
    · exact ⟨atCell view ha,atCell view hb⟩
    · intro z h
      exact Option.some.inj (h.symm.trans (atCell view (of_decide_eq_true ok)))
  · contradiction

def hashesCheck (p : Plan) (cls : Class) :=
  decide p.hashPort.Fits && (p.tape cls ⟨8,p.hashes-1⟩).isSome &&
  decide (p.tape cls ⟨1,p.top-5-2+0⟩ = some (.fixed (.relocatable p.hashPort.stop))) &&
  (List.range p.hashPort.count).all (fun i => tripleOK (p.tape cls) (i*3))

theorem hashes_ok (ok : p.hashesCheck cls)
    (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    p.hashPort.Valid m.read := by
  simp only [hashesCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fits,last⟩,stop⟩,all⟩ := ok
  let a : Builtin.Allocation := ⟨8,p.hashes,p.hashes,some ⟨1,p.top-5-2+0⟩⟩
  apply (Builtin.Binding.validate_iff _ _).mp
  change (Builtin.Pedersen.binding a).validate m
  rw [Builtin.Pedersen.validate_iff]
  refine ⟨fits,extent view ?_ last,atCell view stop,?_⟩
  · rintro ⟨s,i⟩ v h hs
    change s = 8 at hs
    subst s
    change i < p.hashes
    simpa [base,segment,pieces,hashes] using bound view (Store.mem_bindings_iff.mpr h)
  · rintro ⟨i,h⟩
    have row := List.all_eq_true.mp all i (List.mem_range.mpr h)
    change Builtin.Pedersen.ValidInstance m.read ⟨8,0+i*3⟩
    rw [Nat.zero_add]
    exact triple_ok row view

#print axioms atCell
#print axioms range_ok
#print axioms hashes_ok
end MeteredOZ.Pay.Plan
