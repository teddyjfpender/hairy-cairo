import HairyCairoChecker.Starknet.OsLoaderPlan

/-! # Recover and verify direct loader tasks in the joined replay

The PC scan proposes row numbers only. Acceptance tests the loader and
closing instructions, concrete frame cells, execution regions and all
range cells. CPU validity must be checked on this same trace and memory.
This executable profile checks loads using no additional range cells.
-/

namespace HairyCairoChecker.V1.OsLoaderReplay

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust OsLoaderCuts OsLoaderPlan

private def seek (tr : Nat → Registers) (pc i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if (tr i).pc = pc then i else seek tr pc (i+1) n

/-- Find the count from the output header, then collect each visit in
execution order. Each lookup is bounded by the remaining trace length. -/
def discover (m : Memory) (tr : Nat → Registers) (n : Nat) : Except String Plan := do
  let find := fun pc i => seek tr pc i (n-i)
  let first := find 671 0
  let init := find 680 first
  let loop := find 724 init
  unless loop < n do throw "missing loader setup"
  let g := (tr first).fp
  let some ptr := m (g-13) | throw "missing loader output pointer"
  let some count := m ptr.val | throw "missing direct task count"
  unless 0 < count.val && count.val ≤ (n-8)/608 do throw "direct task count outside CPU budget"
  let mut next := loop
  let mut visits : Array Visit := #[]
  for _ in [:count.val] do
    let load := find 588 next
    let copy := find 613 load
    let call := find 622 copy
    let enter := call+200
    unless enter < n do throw "truncated loader invocation"
    let close := find ((tr enter).pc+58) enter
    let back := find 632 close
    unless back < n do throw "missing direct task return"
    visits := visits.push (⟨load,copy,call,enter,close,back,0⟩ : Visit)
    next := back
  return ⟨first,init,loop,visits⟩

/-- Test the proposed plan before reporting any direct task evidence. -/
def accept (m : Memory) (tr : Nat → Registers) (n : Nat) (p : Plan) : Bool :=
  code m && header m tr n p && calls m tr n p && interval m tr n p

/-- Emit a compact observation for comparison to the independent
segmented reader. Report the first task’s entry, closing row, initial
range and split, then the last return and the enclosing range. -/
def report (m : Memory) (tr : Nat → Registers) (n : Nat) (p : Plan) : String :=
  let first := p.visit 0
  let last := p.visit (p.visits.size-1)
  let lo := (p.received m tr).val
  let hi := (Plan.returned m tr n).val
  let beginAt := OsLoaderSchedule.point m (p.frame tr) (p.base tr) (p.task tr) 0
  let split := OsLoaderSchedule.osSplit m (p.frame tr) (p.base tr) (p.task tr) 0
  s!"LOADER_TASKS {p.visits.size} {first.enter} {first.close} {beginAt.val} {split.val} " ++
    s!"{last.back} {lo} {hi} {hi-lo}"

/-- Direct ordered tasks, with no appeal to an accepted proof. -/
def check (m : Memory) (tr : Nat → Registers) (n : Nat) : Except String String :=
  match discover m tr n with
  | .error e => .error e
  | .ok p => if accept m tr n p then .ok (report m tr n p)
    else .error "direct loader image, task cuts or range interval failed"

variable {m : Memory} {tr : Nat → Registers} {n : Nat} {s : String}

/-- Nothing in the discovery pass can skip the checks or substitute a
different observation after acceptance. -/
theorem checked (ok : check m tr n = .ok s) :
    ∃ p, s = report m tr n p ∧ accept m tr n p = true := by
  unfold check at ok
  cases found : discover m tr n with
  | error e => rw [found] at ok; contradiction
  | ok p =>
    rw [found] at ok
    by_cases h : accept m tr n p = true
    · simp only [h,↓reduceIte,Except.ok.injEq] at ok
      exact ⟨p,ok.symm,h⟩
    · simp [h] at ok

/-- Successful replay plus the CPU check implies a positive, connected
direct task schedule and the whole local range premise for that schedule.
The output identifies the same checked record. -/
theorem sound (cpu : Casm.Trace m n tr) (ok : check m tr n = .ok s) :
    ∃ p : Plan, s = report m tr n p ∧ 0 < p.visits.size ∧
      OsLoaderSchedule.Trace m 1 (p.frame tr) (p.base tr)
        p.visits.size (p.received m tr) (p.task tr) ∧
      OsLoaderSchedule.Public m (p.frame tr) (p.base tr) p.visits.size (p.received m tr)
        (Plan.returned m tr n) (p.received m tr) (p.task tr) 0 0 := by
  obtain ⟨p,reported,h⟩ := checked ok
  simp only [accept,Bool.and_eq_true] at h
  obtain ⟨⟨⟨im,setup⟩,visits⟩,endpoints⟩ := h
  obtain ⟨pos,actual⟩ := schedule cpu im setup visits
  exact ⟨p,reported,pos,actual,local_range endpoints⟩

/-- The two executable checks on a shared memory identify every visit,
the CPU subruns at its physical rows, the range interval and its closing
length. Present the visit and the interval under the same index. -/
theorem observed_ranges (cpu : OsTrace.mismatch m tr 0 n = none) (ok : check m tr n = .ok s) :
    ∃ p : Plan, s = report m tr n p ∧ 0 < p.visits.size ∧ ∀ i, i < p.visits.size →
      let pt := OsLoaderSchedule.point m (p.frame tr) (p.base tr) (p.task tr)
      Observed m tr p i n ∧ Refine.RcSegment m (pt i).val (pt (i+1)).val ∧
      pt i ≠ pt (i+1) ∧ m (pt i).val = some (pt (i+1) -
        OsLoaderSchedule.osSplit m (p.frame tr) (p.base tr) (p.task tr) i) := by
  obtain ⟨p,reported,h⟩ := checked ok
  simp only [accept,Bool.and_eq_true] at h
  obtain ⟨⟨⟨im,setup⟩,visits⟩,endpoints⟩ := h
  have valid := OsTrace.trace cpu
  exact ⟨p,reported,(schedule valid im setup visits).1,fun _ hi =>
    ⟨observed valid im setup visits hi,task_range valid im setup visits endpoints hi⟩⟩

end HairyCairoChecker.V1.OsLoaderReplay
