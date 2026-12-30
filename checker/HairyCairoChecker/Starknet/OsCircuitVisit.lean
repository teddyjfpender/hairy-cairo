import HairyCairoChecker.Starknet.OsDispatchCalls
import HairyCairoSpec.Trust.OsBatchProjection

/-! # EvalCircuit at a particular step of a checked OS call

The local check consumes the trace rather than an assumed Sierra branch.
The call theorem additionally binds the two advances to selected ports
through the actual ten-row validation and the same dispatch partition.
These are statements about a fragment. The public contract checker keeps
its separate policy for libfuncs, signatures and builtin coverage.
-/

namespace HairyCairoChecker.V1.OsCircuitVisit

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Sierra.Circuit HairyCairoSpec.Trust.OsBatchVisit
open HairyCairoChecker.V1.OsObserved (Frame Schedule)

/-- Require observed data, matching code and references on both memories,
and no earlier exit. The trace check and segment scans can be shared. -/
def visit (image H : Memory) (tr : Nat → Registers) (start count : Nat)
    (a b : Span) (c : Compiled) (ins : List RefExpr) (l : Layout) (q : Query) : Bool :=
  let s := tr start
  let z := tr (start+count)
  records image a b l q q.nm &&
  site image c ins q s z 0 && site H c ins q s z 0 &&
  (List.range count).all (fun i => decide (InRange s.pc c.size (tr (start+i)).pc))

/-- The actual exit frame supplies the result of the circuit and the
original two tables hold gate by gate in its execution heap. -/
def Evaluated (H : Memory) (tr : Nat → Registers) (start count : Nat)
    (c : Compiled) (l : Layout) (q : Query) : Prop :=
  c.Outcome (evaluate l H) H (tr start) (tr (start+count)) count q.args 0 (q.outputs l) ∧
  HairyCairoSpec.Sierra.Heap.Cells H (q.base l).val [1,0,0,0] ∧
  (∀ x ∈ l.adds, Equation (· + ·) H (q.base l) q.m x.row) ∧
  (∀ x ∈ l.muls, Equation (· * ·) H (q.base l) q.m x.row)

variable {m H : Memory} {tr : Nat → Registers} {start count n : Nat}
  {a b : Span} {c : Compiled} {target : Int} {ins : List RefExpr} {l : Layout} {q : Query}

/-- Any checked trace on the indicated total completion gives the run
premise of the compiled libfunc proof. The records stay sparse. -/
theorem evaluated (agree : OsBatch.Completion m H) (total : ∀ i, (H i).isSome)
    (cpu : Trace H n tr) (fits : start+count ≤ n)
    (compiled : circuitEvalImpl l target ins = some c)
    (ok : visit m H tr start count a b c ins l q)
    (add : OsBatch.check .add m a.base a.stop) (mul : OsBatch.check .mul m b.base b.stop) :
    Evaluated H tr start count c l q := by
  simp only [visit,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨data,_⟩,whereAt⟩,inside⟩ := ok
  refine executed_success agree total compiled whereAt ?_ data add mul
  refine OsTrace.window cpu fits ?_
  intro i lo hi
  have step := List.all_eq_true.mp inside (i-start) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at step
  exact of_decide_eq_true step

/-- Absolute vector endpoints at this index, including untouched gaps
between the adjacent calls. -/
def interval (t : Schedule) (i : Nat) (k : Trust.Kind) : Span :=
  let s := t.segment k
  ⟨s.base.val,s.stop.val,(s.before i).val,(s.after i).val⟩

/-- Require a selected slot and the exact vector cells used for this row. -/
def selected (m : Memory) (t : Schedule) (i : Nat) (v : Frame) (k : Trust.Kind) : Bool :=
  let j := Felt.ofNat' (OsValidate.index k)
  (v.call.segment k).isSome && decide (
    m (Felt.ofNat' v.p+j).val = some ((t.segment k).before i) ∧
    m (Felt.ofNat' v.q+j).val = some ((t.segment k).after i))

/-- Both addresses really are the callee's input and output stack values. -/
def Advances (m : Memory) (t : Schedule) (i : Nat) (v : Frame) (k : Trust.Kind) : Prop :=
  ∃ p, v.call.segment k = some p ∧
    p.given.read m v.call.start = some ((t.segment k).before i) ∧
    p.back.read m v.call.stop = some ((t.segment k).after i)

variable {t : Schedule} {i : Nat} {image : Array (Option Felt)} {d : Felt} {cuts : OsDispatch.Cuts}

private theorem advances {v : Frame} {w : Felt} {k : Trust.Kind}
    (bound : OsDispatch.Bound m w v) (ok : selected m t i v k) : Advances m t i v k := by
  simp only [selected,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp ok.1
  have ports := bound.others k p h
  exact ⟨p,h,ports.1.trans ok.2.1,ports.2.trans ok.2.2⟩

/-- The evaluator is wholly inside the named call. Its slices come from
the two ports proved by dispatch, in the same memory as the CPU steps.
The projection must agree with the sparse CPU memory where defined.
Only the consecutive states of this fragment are needed by the local
check. Any choice of remaining values is permitted. -/
theorem in_call {localHeap : Memory} (cpu : OsTrace.mismatch (OsObserved.sparse image) tr 0 n = none)
    (windows : OsWindows.check tr 16377 n 0 t.windows = true)
    (setup : OsDispatch.setup (OsObserved.sparse image) tr n cuts t.range = true)
    (dispatch : OsDispatch.validCalls (OsObserved.sparse image) tr cuts t = true)
    (included : m.Le (OsObserved.sparse image))
    (mods : OsObserved.batches m t = true)
    (lt : i < t.visits.size) (beginAt : t.visits[i].first ≤ start)
    (endAt : start + count ≤ t.visits[i].window.last)
    (add : selected (OsObserved.sparse image) t i t.visits[i] .addMod)
    (mul : selected (OsObserved.sparse image) t i t.visits[i] .mulMod)
    (compiled : circuitEvalImpl l target ins = some c)
    (ok : visit m localHeap (fun k => tr (start+k)) 0 count
      (interval t i .addMod) (interval t i .mulMod) c ins l q) :
    Advances (OsObserved.sparse image) t i t.visits[i] .addMod ∧
    Advances (OsObserved.sparse image) t i t.visits[i] .mulMod ∧
    (∀ j, start ≤ j → j < start+count → t.visits[i].window.contains j) ∧
    Evaluated (OsTrace.complete image d) tr start count c l q := by
  have bound := (OsDispatch.coverage cpu windows setup dispatch).2.1 i lt
  refine ⟨advances bound add,advances bound mul,fun j lo hi =>
    ⟨Nat.le_trans beginAt lo,Nat.lt_of_lt_of_le hi endAt⟩,?_⟩
  have run : Trace (OsTrace.complete image d) n tr := fun j hj =>
    Step.mono OsObserved.extendsImage (OsTrace.trace cpu j hj)
  have kept : m.Le (OsTrace.complete image d) := fun j x h =>
    OsObserved.extendsImage j x (included _ _ h)
  have agree : OsBatch.Completion m (OsTrace.complete image d) := by
    constructor
    · intro j; exact (OsTrace.periodic image d j).symm
    · intro j x seen
      unfold OsBatch.observed at seen
      split at seen
      · exact kept _ _ seen
      · contradiction
  have fragment : visit m (OsTrace.complete image d) tr start count
      (interval t i .addMod) (interval t i .mulMod) c ins l q := by
    simp only [visit,Nat.add_zero,Nat.zero_add,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨ok.1.1,site_mono kept ok.1.1.2⟩,ok.2⟩
  have frame := OsWindows.valid windows (Schedule.contains lt)
  exact evaluated agree (fun _ => rfl) run (Nat.le_trans endAt (Nat.le_of_lt frame.fits)) compiled fragment
    (List.all_eq_true.mp mods .add (by simp)) (List.all_eq_true.mp mods .mul (by simp))

end HairyCairoChecker.V1.OsCircuitVisit
