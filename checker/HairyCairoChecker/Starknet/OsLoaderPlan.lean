import HairyCairoChecker.Starknet.OsLoaderCuts
import HairyCairoSpec.Trust.OsLoaderRun

/-! # From the trace header and direct task cuts to the range schedule

Use the count actually read by the simple loader. Each continuation
must reach the next recorded entry, or the final row for the last task.
The local example supplies the outer range segment by reading all cells
in that interval. This is separate from a deployed AIR guarantee. -/

namespace HairyCairoChecker.V1.OsLoaderPlan

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open OsLoaderSchedule OsLoaderCuts

/-- The row offsets tested in one CPU trace. -/
structure Plan where
  /-- Split preparation at word 670. -/
  first : Nat
  /-- Name and width initialization at word 679. -/
  init : Nat
  /-- The first loop setup at word 723. -/
  loop : Nat
  /-- Ordered program loads and OS invocations. -/
  visits : Array Visit

namespace Plan

/-- The header frame at the first cut. -/
def frame (p : Plan) (tr : Nat → Registers) := (tr p.first).fp

/-- The stack origin of the first loader loop. -/
def base (p : Plan) (tr : Nat → Registers) := (tr p.loop).ap

/-- Candidate direct invocation. Only indices below the checked header
count are used. -/
def visit (p : Plan) (i : Nat) : Visit := p.visits[i]?.getD default

/-- The OS frame and charge inferred from the suggested rows. -/
def task (p : Plan) (tr : Nat → Registers) (i : Nat) := (p.visit i).task tr

/-- The loader continues up to the next entry or the terminal row. -/
def stop (p : Plan) (n i : Nat) := if i+1 < p.visits.size then (p.visit (i+1)).enter else n

/-- Range pointer at the start of the simple loader. -/
def received (p : Plan) (m : Memory) (tr : Nat → Registers) : Felt :=
  (m (p.frame tr-11)).getD 0

/-- The end of the range interval comes from the final loader result. -/
def returned (m : Memory) (tr : Nat → Registers) (n : Nat) : Felt :=
  (m ((tr n).ap-9)).getD 0

end Plan

/-- A positive count from the output pointer, setup in a common frame
and no earlier departures from the loader. -/
def header (m : Memory) (tr : Nat → Registers) (n : Nat) (p : Plan) : Bool :=
  let g := p.frame tr
  let ptr := (m (g-13)).getD 0
  let enter := (p.visit 0).enter
  decide (0 < p.visits.size ∧ p.visits.size < PRIME ∧
    p.first ≤ p.init ∧ p.init ≤ p.loop ∧ p.loop ≤ enter ∧ enter ≤ n ∧
    13 ≤ g ∧ g+33 < 2^64 ∧ m (g-13) = some ptr ∧ m ptr.val = some (Felt.ofNat' p.visits.size) ∧
    m (g-11) = some (p.received m tr) ∧ tr p.first = ⟨671,(tr p.first).ap,g⟩ ∧
    tr p.init = ⟨680,(tr p.init).ap,g⟩ ∧ tr p.loop = ⟨724,p.base tr,g⟩ ∧
    ¬loader (tr enter).pc) &&
  within tr 1 1182 p.first p.init && within tr 1 1182 p.init p.loop &&
  within tr 1 1182 p.loop enter

/-- One physical frame and one first-exit check per direct invocation. -/
def calls (m : Memory) (tr : Nat → Registers) (n : Nat) (p : Plan) : Bool :=
  (List.range p.visits.size).all fun i =>
    let earliest := if i = 0 then p.loop else (p.visit (i-1)).back
    decide (earliest ≤ (p.visit i).load) &&
    valid m tr n (origin (p.base tr) (p.task tr) i) (p.stop n i) (p.visit i) (p.task tr i)

variable {m : Memory} {tr : Nat → Registers} {n i : Nat} {p : Plan}

/-- The rechecked CPU path through the simple loader, on the
same memory used by the ordinary OS runs. -/
theorem schedule (cpu : Casm.Trace m n tr) (im : code m = true) (setup : header m tr n p = true)
    (checked : calls m tr n p = true) :
    0 < p.visits.size ∧ OsLoaderSchedule.Trace m 1 (p.frame tr) (p.base tr)
      p.visits.size (p.received m tr) (p.task tr) := by
  simp only [header,Bool.and_eq_true,decide_eq_true_eq] at setup
  obtain ⟨⟨⟨order,early⟩,init⟩,loop⟩ := setup
  obtain ⟨pos,small,_,j,k,fit,lo,hi,pointer,count,input,start,beginAt,atLoop,away⟩ := order
  have one := cut cpu (by omega) early
  have two := cut cpu (by omega) init
  have three := cut cpu fit loop
  rw [start,beginAt] at one
  rw [beginAt,atLoop] at two
  rw [atLoop] at three
  refine ⟨pos,image im,⟨by decide,lo,hi⟩,⟨_,_,pointer,count,?_⟩,input,
    ⟨_,_,_,_,_,_,one,two,three,away⟩,?_⟩
  · rw [Felt.val_ofNat',Nat.mod_eq_of_lt small]
  · intro i hi
    have both := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at both
    exact execution cpu both.2

/-- Every cell in this direct loader interval is present and in range.
Bound the scan by the number of CPU rows before allocating the index list. -/
def complete (m : Memory) (n : Nat) (base stop : Felt) : Bool :=
  decide (base.val ≤ stop.val ∧ stop.val < 2^64 ∧ stop.val-base.val ≤ n) &&
  (List.range (stop.val-base.val)).all fun i =>
    match m (base.val+i) with
    | some x => decide (x.val < 2^128)
    | none => false

/-- Cell-by-cell tests imply the range predicate on this memory. -/
theorem segment {base stop : Felt} (h : complete m n base stop = true) :
    RcSegment m base.val stop.val ∧ ∀ a, base.val ≤ a → a < stop.val → (m a).isSome := by
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨le,bound,_⟩,cells⟩ := h
  have full : ∀ a, base.val ≤ a → a < stop.val → ∃ v, m a = some v ∧ v.val < 2^128 := by
    intro a lo hi
    have seen := List.all_eq_true.mp cells (a-base.val) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le lo] at seen
    cases eq : m a with
    | none => simp [eq] at seen
    | some v => exact ⟨v,rfl,by simpa [eq] using seen⟩
  constructor
  · refine ⟨le,bound,?_⟩
    intro a lo hi v read
    obtain ⟨w,other,good⟩ := full a lo hi
    cases read.symm.trans other
    exact good
  · intro a lo hi
    obtain ⟨v,read,_⟩ := full a lo hi
    simp [read]

/-- The direct path has no surrounding pre- or post-processing. Compare
the loader result with the range slot of the last OS vector. -/
def interval (m : Memory) (tr : Nat → Registers) (n : Nat) (p : Plan) : Bool :=
  let a := p.received m tr
  let z := Plan.returned m tr n
  let cnt := p.visits.size
  decide (9 ≤ (tr n).ap ∧ m ((tr n).ap-9) = some z ∧
    m (address (p.frame tr) (p.base tr) (p.task tr) cnt) = some z ∧
    a.val + total (OsTaskRange.cost (gaps (p.task tr))) cnt + 2^64 ≤ PRIME) &&
  complete m n a z

-- Keep the large charge symbolic while adding the two zero costs.
private theorem padded {a t c : Nat} (h : a+t+c ≤ PRIME) : a+0+t+c+0 ≤ PRIME := by
  simpa only [Nat.add_zero] using h

private theorem endpoints {g x k : Nat} {tasks : Nat → Task} {lo hi : Felt}
    (last : m (address g x tasks k) = some hi)
    (budget : lo.val + total (OsTaskRange.cost (gaps tasks)) k + 2^64 ≤ PRIME)
    (good : complete m n lo hi = true) : Public m g x k lo hi lo tasks 0 0 := by
  refine ⟨(segment good).1,?_,?_,?_⟩
  · exact (Felt.add_ofNat'_zero _).symm
  · intro e read
    rw [Option.some.inj (read.symm.trans last), Felt.add_ofNat'_zero]
  · exact padded budget

/-- Derive all the local outer conditions, including the arithmetic
budget, from observations on the supplied memory. -/
theorem local_range (h : interval m tr n p = true) :
    Public m (p.frame tr) (p.base tr) p.visits.size (p.received m tr) (Plan.returned m tr n)
      (p.received m tr) (p.task tr) 0 0 := by
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,_,last,budget⟩,good⟩ := h
  exact endpoints last budget good

/-- The checked cuts identify the range of every direct OS invocation,
including the actual length equation read at its initial address. -/
theorem task_range (cpu : Casm.Trace m n tr) (im : code m = true) (setup : header m tr n p = true)
    (checked : calls m tr n p = true) (endpoints : interval m tr n p = true) (hi : i < p.visits.size) :
    let pt := point m (p.frame tr) (p.base tr) (p.task tr)
    RcSegment m (pt i).val (pt (i+1)).val ∧ pt i ≠ pt (i+1) ∧
    m (pt i).val = some (pt (i+1) - osSplit m (p.frame tr) (p.base tr) (p.task tr) i) :=
  OsLoaderSchedule.task_range (schedule cpu im setup checked).2 (local_range endpoints) hi

/-- The reported cut rows have the exact registers forced by the OS
invocation and return. Neither the entry AP and FP nor the return PC
and FP are compared by the candidate-row search. -/
structure Observed (m : Memory) (tr : Nat → Registers) (p : Plan) (i n : Nat) : Prop where
  /-- The loader's 200-step call ends at this main. -/
  cost : (p.visit i).enter - (p.visit i).call = 200
  /-- Full-width main with its two stack registers. -/
  entry : tr (p.visit i).enter = OsLoaderRun.entry (p.task tr i)
  /-- The closing frame belongs to this same main. -/
  close : tr (p.visit i).close =
    ⟨(p.task tr i).os+16148,(p.task tr i).z,(p.task tr i).a+154⟩
  /-- The actual OS return restores the saved loader frame. -/
  back : tr (p.visit i).back =
    ⟨632,(p.task tr i).z+21,origin (p.base tr) (p.task tr) i+28⟩
  /-- Complete body, first exit from closing code and the loader
  continuation, all on this trace up to the next entry or final row. -/
  through : OsLoaderRun.Through m 1 (origin (p.base tr) (p.task tr) i) (p.task tr i)
    (p.stop n i - (p.visit i).enter) (tr (p.stop n i))

/-- Use first-exit uniqueness twice to identify both sides of each
observed call with the invocation and return in the compiled proof. -/
theorem observed (cpu : Casm.Trace m n tr) (im : code m = true) (setup : header m tr n p = true)
    (checked : calls m tr n p = true) (hi : i < p.visits.size) : Observed m tr p i n := by
  have trace := (schedule cpu im setup checked).2
  have task := (OsLoaderSchedule.link trace hi).2.2
  have both := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at both
  have good := both.2
  change valid m tr n (origin (p.base tr) (p.task tr) i) (p.stop n i) (p.visit i) (p.task tr i) = true at good
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨⟨⟨_,order⟩,_⟩,_⟩,prepare⟩,leave⟩,after⟩ := good
  obtain ⟨_,_,_,c3,c4,c5,c6,_,_,call,external,close,away,out⟩ := order
  have enter := cut cpu (by omega) prepare
  have exit := cut cpu (by omega) leave
  have tail := cut cpu c6 after
  have short : Casm.Trace m (p.visit i).close tr := fun j lt => cpu j (by omega)
  have body := short.run c3
  rw [call] at enter
  rw [close] at body exit
  have apart := (trace.executions i hi).apart
  have off : ¬loader ((p.task tr i).os+16090) := by unfold loader InRange; omega
  obtain ⟨cost,start⟩ := OsLoaderRun.unique enter external task.call off
  obtain ⟨_,resume⟩ := task.resume
  have outside : ¬InRange (p.task tr i).os 16376 632 := by unfold InRange; omega
  obtain ⟨_,back⟩ := OsLoaderRun.unique exit away resume outside
  rw [start] at body
  rw [back] at exit tail
  exact ⟨cost,start,close,back,_,_,_,by omega,body,exit,tail,out⟩

end HairyCairoChecker.V1.OsLoaderPlan
