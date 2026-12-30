import HairyCairoSpec.Trust.OsBatch
import HairyCairoChecker.Starknet.OsControls
import HairyCairoChecker.Starknet.OsWindows
import HairyCairoSpec.Trust.OsTaskRange
import HairyCairoSpec.Trust.OsNames

/-! # Pointer evidence over the same sparse memory as the CPU trace

Record every crossing of the program boundary and read ten comparisons
from validation frames. An omitted builtin still needs advance and handoff
tests. The segment theorem keeps whole-instance rules explicit.
-/

namespace HairyCairoChecker.V1.OsObserved

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoChecker.V1.Starknet.OsControls
open HairyCairoSpec.Casm (Memory Registers)

/-- An executed call with its full pointer vectors. -/
structure Frame where
  /-- Actual entry and return registers and selected ports. -/
  call : OsCall
  /-- Index of the first instruction outside the OS program. -/
  first : Nat
  /-- Transitions executed before coming back to the OS. -/
  count : Nat
  /-- Input vector address. -/
  p : Nat
  /-- Output vector address. -/
  q : Nat
  /-- First count cell. -/
  rc : Nat

/-- The endpoints and intermediate pointers recovered from a run. -/
structure Schedule where
  /-- Calls in execution order. -/
  visits : Array Frame
  /-- Range-check endpoints and cells. -/
  range : OsRange
  /-- Other builtin intervals. -/
  segment : Trust.Kind → OsSegment

/-- Call at an index used by the chain predicates. -/
def Schedule.call (t : Schedule) (i : Nat) : OsCall :=
  match t.visits[i]? with
  | some v => v.call
  | none => ⟨⟨0,0,0⟩, ⟨0,0,0⟩, none, fun _ => none⟩

/-- Keep the execution interval and the two actual registers of the same call. -/
def Frame.window (v : Frame) : OsWindows.Window :=
  ⟨v.first, v.count, v.call.start, v.call.stop⟩

/-- The entire ordered list. No filtering by success, format or builtin usage. -/
def Schedule.windows (t : Schedule) : List OsWindows.Window :=
  t.visits.toList.map Frame.window

/-- The window at a chain index belongs to the checked partition. -/
theorem Schedule.contains {t : Schedule} {j : Nat} (lt : j < t.visits.size) :
    t.visits[j].window ∈ t.windows :=
  List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem lt), rfl⟩

/-- The seven segment kinds with Trust contracts. -/
def kinds : List Trust.Kind := [.pedersen, .bitwise, .ecOp, .poseidon, .rc96, .addMod, .mulMod]

/-- All rules except the separately supplied whole-instance premise. -/
def pointers (m : Memory) (t : Schedule) (K : Trust.Kind) (x : SegmentRule) : Bool :=
  if x = .whole then true else
    segmentB zeros K m t.visits.size t.call t.range (t.segment K) x

/-- All range rules and every non-instance segment rule. -/
def valid (m : Memory) (t : Schedule) : Bool :=
  (RangeRule.all.all fun x => rangeB m t.visits.size t.call t.range x) &&
  kinds.all fun K => SegmentRule.all.all (pointers m t K)

variable {t : Schedule} {m : Memory}

theorem rangeChain (h : valid m t = true) : OsChain m t.visits.size t.call t.range := by
  simp only [valid, Bool.and_eq_true] at h
  exact osChain_iff.mpr fun x => (rangeB_iff x).mp
    (List.all_eq_true.mp h.1 x x.mem_all)

theorem segmentChain (h : valid m t = true) {K : Trust.Kind} (is : K ∈ kinds) {F : AirFns}
    (whole : SegmentRule.Holds F K m t.visits.size t.call t.range (t.segment K) .whole) :
    OsSegmentChain F K m t.visits.size t.call t.range (t.segment K) := by
  simp only [valid, Bool.and_eq_true] at h
  apply osSegmentChain_iff.mpr
  intro x
  by_cases eq : x = .whole
  · subst x; exact whole
  · have hx := List.all_eq_true.mp (List.all_eq_true.mp h.2 K is) x x.mem_all
    simp only [pointers, ite_eq_right eq] at hx
    exact (pointers_iff x eq).mp hx

/-- Field addressing preserves holes as well as explicit observations. -/
def sparse (cells : Array (Option Felt)) : Memory := fun a => cells[a % PRIME]?.join

/-- For the recorded memory itself we need no choice of missing values. -/
theorem sparse_completion (cells : Array (Option Felt)) :
    OsBatch.Completion (sparse cells) (sparse cells) := by
  constructor
  · intro a; simp only [sparse, Nat.mod_mod]
  · intro a x e
    unfold OsBatch.observed at e
    split at e
    · exact e
    · contradiction

/-- Check both header arrays against the same memory used by the CPU. -/
def batches (m : Memory) (t : Schedule) : Bool :=
  [OsBatch.Family.add, .mul].all fun k =>
    let s := t.segment k.kind
    OsBatch.check k m s.base.val s.stop.val

/-- Combining two successful checks supplies the whole-instance premise
for both modular kinds on this memory, including references past a slice. -/
theorem modularChain {cells : Array (Option Felt)} (h : valid (sparse cells) t = true)
    (ok : batches (sparse cells) t = true) (k : OsBatch.Family) (F : AirFns) :
    OsSegmentChain F k.kind (sparse cells) t.visits.size t.call t.range (t.segment k.kind) := by
  apply segmentChain h (by cases k <;> decide)
  have has : k ∈ [OsBatch.Family.add, .mul] := by cases k <;> simp
  exact OsBatch.whole (lo := (t.segment k.kind).base) (hi := (t.segment k.kind).stop)
    (List.all_eq_true.mp ok k has) (sparse_completion cells) F

/-- Whole records for ordinary builtins, tested against the supplied functions. -/
def records (F : AirFns) (m : Memory) (t : Schedule) : Bool :=
  plain.all fun K => segmentB F K m t.visits.size t.call t.range (t.segment K) .whole

/-- All seven segment predicates, on precisely the memory used for the range chain.
The supplied functions can be finite reference tables. This does not identify them
with deployed AIR functions outside the recorded inputs. -/
theorem allSegments {cells : Array (Option Felt)} {F : AirFns} (h : valid (sparse cells) t = true)
    (ok : batches (sparse cells) t = true) (test : records F (sparse cells) t = true)
    (K : Trust.Kind) : OsSegmentChain F K (sparse cells) t.visits.size t.call t.range (t.segment K) := by
  have regular (J : Trust.Kind) (mem : J ∈ plain) (supported : J ∈ kinds) :
      OsSegmentChain F J (sparse cells) t.visits.size t.call t.range (t.segment J) :=
    segmentChain h supported ((segmentB_iff mem (sparse_completion cells).field .whole).mp
      (List.all_eq_true.mp test J mem))
  cases K
  case addMod => exact modularChain h ok .add F
  case mulMod => exact modularChain h ok .mul F
  all_goals exact regular _ (by decide) (by decide)

private def read (mem : Memory) (a : Nat) : Except String Felt :=
  match mem a with
  | some v => .ok v
  | none => .error s!"missing OS word at {a}"

private def require (b : Bool) (s : String) : Except String Unit :=
  if b then .ok () else .error s

private def frame (mem : Memory) (legacy : Bool) (first count : Nat) (start stop update : Registers) :
    Except String Frame := do
  let p := (← read mem (update.fp-6)).val
  let q := (← read mem update.fp).val
  let rc := (← read mem (update.fp-8)).val
  let len := (← read mem (update.fp-5)).val
  let names := (← read mem (update.fp-4)).val
  require (len ≤ 10 && start.fp ≥ 6+len && stop.ap ≥ 5+len) "invalid builtin frame"
  let args ← if legacy then do pure ((← read mem (start.fp-5)).val+1)
    else pure (start.fp-6-len)
  let back := stop.ap-len-(if legacy then 2 else 5)
  require ((← read mem (update.fp-3)).val == back) "wrong return vector"
  let mut ports : Array (Option Ports) := Array.replicate 10 none
  let mut next := 0
  for j in [:len] do
    let name ← read mem (names+j)
    let some i := (List.range 10).find? (fun i => OsNames.nameAt i == name)
      | throw "unknown builtin"
    require (next ≤ i) "reordered or duplicate builtin"
    next := i+1
    let a : Int := (args : Int) + j - start.fp
    let b : Int := (back : Int) + j - stop.ap
    ports := ports.set! i (some ⟨⟨.fp, a⟩, ⟨.ap, b⟩⟩)
    require ((← read mem (args+j)) == (← read mem (p+i)) &&
      (← read mem (back+j)) == (← read mem (q+i))) "selected cells differ"
  let call : OsCall := ⟨start, stop, ports[1]!, fun k => ports[OsValidate.index k]?.join⟩
  return ⟨call,first,count,p,q,rc⟩

private def comparison (mem : Memory) (v : Frame) (fp j : Nat) : Except String Unit := do
  let w := ([3,1,2,5,7,6,3,1,7,7] : List Nat).getD j 0
  require ((← read mem (fp-6)).val == v.rc+j && (← read mem (fp-3)).val == w &&
    (← read mem (fp-5)) == (← read mem (v.p+j)) &&
    (← read mem (fp-4)) == (← read mem (v.q+j))) "validator frame differs"
  let c ← read mem (v.rc+j)
  require ((← read mem (v.q+j)) - (← read mem (v.p+j)) == c * Felt.ofNat' w)
    "validator count differs"

private def collect (mem : Memory) (tr : Nat → Registers) (steps limit : Nat) :
    Except String (Array Frame) := do
  let mut visits : Array Frame := #[]
  let mut inside := true
  let mut sent : Option Registers := none
  let mut first := 0
  let mut entry := tr 0
  let mut returned : Option (Nat × Registers) := none
  let mut left := 0
  let mut cursor := (← read mem ((tr 0).fp - 11)).val + 1
  let split ← read mem ((tr 0).fp+5)
  let mut closing := 0
  let main := (tr 0).pc
  for i in [:steps] do
    let r := tr i
    let pc := r.pc
    if pc < 1 || pc ≥ limit then
      if inside then
        require (sent.isSome && returned.isNone) "unmatched OS exit"
        first := i
        entry := r
        inside := false
    else
      if !inside then
        let some site := sent | throw "unknown incoming call"
        require (pc == site.pc+1 && r.fp == site.fp && entry.fp == site.ap+2 &&
          entry.ap == entry.fp) "unexpected return frame"
        returned := some (i, r)
        inside := true
      if pc == 6919 || pc == 8907 then
        require (sent.isNone && left == 0 && closing == 0 &&
          (tr (i+1)).pc ≥ limit) "bad dispatch"
        sent := some r
      else if pc == 1502 then
        let some site := sent | throw "unmatched update"
        let some (last, ret) := returned | throw "missing return"
        require (i > 0 && (tr (i-1)).pc == site.pc+15 && r.fp == (tr (i-1)).ap+2)
          "update caller"
        let v ← frame mem (site.pc == 8907) first (last-first) entry ret r
        require (cursor ≤ v.rc && v.rc+10 ≤ split.val) "invalid count reservation"
        cursor := v.rc+10
        visits := visits.push v
        sent := none
        returned := none
        left := 10
      else if pc == 1383 then
        let some v := visits.back? | throw "validator before entry"
        require (left > 0 && i+2 < steps && (tr (i+2)).pc == 1385 &&
          (tr (i+2)).fp == r.fp) "unexpected validation"
        comparison mem v r.fp (10-left)
        left := left-1
      else if pc == main+60 then
        require (closing == 0 && left == 0 && sent.isNone && r.fp == (tr 0).fp &&
          (← read mem (r.ap-2)) == split && (← read mem (r.ap-1)) == split) "relocation"
        closing := 1
      else if pc == main+64 then
        require (closing == 1 && r.fp == (tr 0).fp &&
          (← read mem (r.ap-2)) == (← read mem (r.fp-11)) &&
          (← read mem (r.ap-1)) == (← read mem (r.fp+8))) "closing endpoints"
        closing := 2
      else if pc == main+67 then
        require (closing == 2 && r.fp == (tr 0).fp &&
          (← read mem (r.ap-1)) == (← read mem (← read mem (r.fp-11)).val)) "first range word"
        closing := 3
  require (inside && closing == 3 && (tr (steps-1)).pc == main+79) "incomplete OS return"
  return visits

/-- Derive the data for both chain predicates from the trace and the relocated
PIE segment starts. All observed vectors have already passed comparison. -/
def recover (mem : Memory) (tr : Nat → Registers) (steps : Nat) (bases : Array Nat) :
    Except String Schedule := do
  require (bases.size ≥ 16 && steps > 0) "invalid OS header"
  let visits ← collect mem tr steps bases[1]!
  let fp := (tr 0).fp
  let ap := (tr steps).ap
  let mut inputs : Array Felt := #[]
  let mut outputs : Array Felt := #[]
  for j in [:11] do
    let a ← read mem (fp-13+j)
    let b ← read mem (ap-11+j)
    require (a.val == bases[j+2]! && b.val == bases[j+3]!) "wrong OS segment endpoints"
    inputs := inputs.push a
    outputs := outputs.push b
  let p (i j : Nat) := ((visits[i]?).bind fun v => mem (v.p+j)).getD 0
  let q (i j : Nat) := ((visits[i]?).bind fun v => mem (v.q+j)).getD 0
  let c (i j : Nat) := ((visits[i]?).map fun v => v.rc+j).getD 0
  let last ← read mem (fp+8)
  let r : OsRange := ⟨Felt.ofNat' bases[4]!, Felt.ofNat' bases[5]!, inputs[2]!, outputs[2]!,
    ← read mem (fp+5), fun i => if i < visits.size then p i 1 else last, fun i => q i 1,
    fun i => c i 1⟩
  let seg (K : Trust.Kind) : OsSegment :=
    let j := OsValidate.index K
    let k := OsTaskRange.index K
    let before (i : Nat) := if i < visits.size then p i j else outputs[k]!
    let own (i : Nat) :=
      ((before i).val - (if i == 0 then inputs[k]! else q (i-1) j).val) / K.width
    ⟨Felt.ofNat' bases[k+2]!, Felt.ofNat' bases[k+3]!, inputs[k]!, outputs[k]!,
      before, fun i => q i j, fun i => c i j, own⟩
  return ⟨visits, r, seg⟩

end HairyCairoChecker.V1.OsObserved

namespace HairyCairoChecker.V1.OsObserved

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.Casm (Memory Registers)
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Target (maxGrowth)
open HairyCairoChecker.V1.Target (Artifact)
open HairyCairoChecker.V1.Starknet
open HairyCairoChecker.V1.Starknet.OsControls

variable {image : Array (Option Felt)} {tr : Nat → Registers} {n : Nat} {t : Schedule}
  {F : AirFns} {d : Felt}

/-- Check the range, pointer and ordinary builtin rules on the *total* field
memory used for a class theorem. Modular batches must still pass on the image,
so a default value cannot supply a missing batch limb or header. -/
def totalRules (F : AirFns) (image : Array (Option Felt)) (t : Schedule) (d : Felt) : Bool :=
  valid (OsTrace.complete image d) t && records F (OsTrace.complete image d) t

/-- Choosing a value for a hole never changes a positive CPU memory assertion. -/
theorem extendsImage : (sparse image).Le (OsTrace.complete image d) := by
  intro j x found
  unfold sparse at found
  simp only [OsTrace.complete, found, Option.getD_some]

private theorem completion : OsBatch.Completion (sparse image) (OsTrace.complete image d) := by
  constructor
  · intro j; exact (OsTrace.periodic image d j).symm
  · intro j x found
    apply extendsImage
    exact (sparse_completion image).agrees j x found

/-- The two modular checks use the original observations even in a total heap. -/
theorem totalSegments (h : totalRules F image t d = true) (ok : batches (sparse image) t = true)
    (K : Trust.Kind) : OsSegmentChain F K (OsTrace.complete image d)
      t.visits.size t.call t.range (t.segment K) := by
  simp only [totalRules, Bool.and_eq_true] at h
  obtain ⟨pointers, values⟩ := h
  apply segmentChain pointers (by cases K <;> decide)
  have regular (J : Trust.Kind) (mem : J ∈ plain) :
      SegmentRule.Holds F J (OsTrace.complete image d) t.visits.size t.call t.range (t.segment J) .whole :=
    (segmentB_iff mem completion.field .whole).mp (List.all_eq_true.mp values J mem)
  have batch (k : OsBatch.Family) :
      SegmentRule.Holds F k.kind (OsTrace.complete image d) t.visits.size t.call t.range (t.segment k.kind) .whole :=
    OsBatch.whole (lo := (t.segment k.kind).base) (hi := (t.segment k.kind).stop)
      (List.all_eq_true.mp ok k (by cases k <;> simp)) completion F
  cases K
  case addMod => exact batch .add
  case mulMod => exact batch .mul
  all_goals exact regular _ (by decide)

/-- Each interval of a checked trace executes on every constant completion.
Only pre-return states are required to differ from the halt PC. -/
theorem runToHalt (cpu : OsTrace.mismatch (sparse image) tr 0 n = none)
    {start steps halt : Nat} (fits : start + steps ≤ n)
    (before : ∀ i, start ≤ i → i < start + steps → (tr i).pc ≠ halt) :
    Casm.RunS (OsTrace.complete image d) (fun r => r.pc ≠ halt) steps (tr start) (tr (start+steps)) := by
  induction steps generalizing start with
  | zero => exact .done _
  | succ k ih =>
    rw [show start + (k+1) = start+1+k by omega]
    exact .step (before start (by omega) (by omega))
      (Casm.Step.mono extendsImage (OsTrace.trace cpu start (by omega)))
      (ih (by omega) (fun i lo hi => before i (by omega) (by omega)))

/-- Connect the CPU interval and the checked segments to the finished-call theorem.
Entry identity, public code and ABI cells, prices, budget, host and observation
remain premises. This only concerns the supplied memory. -/
theorem sound {p : Sierra} {a : Class Gas.Costs} {b : Class Artifact} {cap : Nat}
    {i : HairyCairoSpec.Starknet.Frame cap} {l : Seat} {j start steps : Nat}
    (cert : Certified p a b) (cpu : OsTrace.mismatch (sparse image) tr 0 n = none)
    (rules : totalRules F image t d = true) (mods : batches (sparse image) t = true)
    (lt : j < t.visits.size) (here : Is p b i l t.call j (tr (start+steps)))
    (enters : HairyCairoChecker.V1.Starknet.turned (b.find i) i = none)
    (fits : (platform F p cap).fits b i l)
    (loaded : ∀ c ∈ (platform F p cap).cells b i l, OsTrace.complete image d c.1 = some c.2)
    (room : start + steps ≤ n) (entry : tr start = (platform F p cap).start b i l)
    (before : ∀ k, start ≤ k → k < start + steps → (tr k).pc ≠ (platform F p cap).halt l)
    (halted : (tr (start+steps)).pc = (platform F p cap).halt l)
    (short : l.layout.fp + steps * maxGrowth < 2 ^ 64)
    (prices : Tabled p b.code.md ⟨OsTrace.complete image d, l.layout.base + b.code.casm.bytecode.toList.length⟩)
    {events : Trace Request Reply} {o : Outcome} {k : Nat}
    (shows : (platform F p cap).read b i l (OsTrace.complete image d) steps (tr (start+steps)) = (events, o, k))
    (conforms : (starknet cap).Conforms i [] events) :
    o.Settled ∧ Accepted F p a i events o := by
  have run := runToHalt (d := d) cpu room before
  rw [entry] at run
  have checks := rules
  simp only [totalRules, Bool.and_eq_true] at checks
  exact cert.sound_in_chain (seg := t.segment) (rangeChain checks.1)
    (fun _ _ _ _ K _ => totalSegments rules mods K) lt here enters fits (fun _ => rfl)
    loaded run halted completion.field short prices shows conforms


/-- For an indexed frame, the partition check supplies its extent, start row,
first return, and growth bound. The class and platform hypotheses must still
refer to this frame and to the exact same completed memory. -/
theorem checkedCall {p : Sierra} {a : Class Gas.Costs} {b : Class Artifact} {cap : Nat}
    {i : HairyCairoSpec.Starknet.Frame cap} {l : Seat} {j limit : Nat}
    (cert : Certified p a b) (cpu : OsTrace.mismatch (sparse image) tr 0 n = none)
    (partition : OsWindows.check tr limit n 0 t.windows = true)
    (rules : totalRules F image t d = true) (mods : batches (sparse image) t = true)
    (lt : j < t.visits.size) (here : Is p b i l t.call j t.visits[j].call.stop)
    (enters : HairyCairoChecker.V1.Starknet.turned (b.find i) i = none)
    (fits : (platform F p cap).fits b i l)
    (loaded : ∀ c ∈ (platform F p cap).cells b i l, OsTrace.complete image d c.1 = some c.2)
    (halted : t.visits[j].call.stop.pc = (platform F p cap).halt l)
    (prices : Tabled p b.code.md ⟨OsTrace.complete image d, l.layout.base + b.code.casm.bytecode.toList.length⟩)
    {events : Trace Request Reply} {o : Outcome} {k : Nat}
    (shows : (platform F p cap).read b i l (OsTrace.complete image d) t.visits[j].count
      t.visits[j].call.stop = (events, o, k))
    (conforms : (starknet cap).Conforms i [] events) :
    o.Settled ∧ Accepted F p a i events o := by
  have checked := OsWindows.valid partition (Schedule.contains lt)
  have stop : tr (t.visits[j].first + t.visits[j].count) = t.visits[j].call.stop := checked.back
  have start : t.visits[j].call.start = (platform F p cap).start b i l := by
    obtain ⟨e, f, he, hf, _⟩ := fits enters
    have eq := congrArg OsCall.start (here e f he hf)
    simp only [Schedule.call, Array.getElem?_eq_getElem lt, callOf] at eq
    change t.visits[j].call.start = l.layout.start ((b.find i).getD 0)
    rw [he]
    exact eq
  have short : t.visits[j].call.start.fp + t.visits[j].count * maxGrowth < 2^64 :=
    checked.growth
  rw [start] at short
  refine sound (k := k) (start := t.visits[j].first) (steps := t.visits[j].count)
    cert cpu rules mods lt ?_ enters fits loaded (Nat.le_of_lt checked.fits)
    (checked.entry.trans start) ?_ ?_ short prices ?_ conforms
  · rw [stop]; exact here
  · intro r lo hi
    rw [← halted]
    exact checked.firstReturn lo hi
  · rw [stop]; exact halted
  · rw [stop]; exact shows

end HairyCairoChecker.V1.OsObserved
