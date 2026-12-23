import HairyCairoChecker.SierraCasm.OwnershipRun
import HairyCairoSpec.Trust.Allocator

/-! # Allocation sites from the artifact, and the contract on concrete runs

`HairyCairoSpec.Trust.AllocatorContract` is the single trusted premise of the
ownership receipt. This file derives its inputs from the artifact and checks
it on concrete traces.

* `classify` puts each hint of the CASM artifact in one of three classes. An
  `AllocSegment`, or an `AllocConstantSize` with an immediate size, is an
  allocation, accepted only when re-rendering the parsed site gives back the
  exact string (`classify_alloc`). A hint that may create memory at a place the
  artifact does not name (dictionary allocation, system calls, cheatcodes) is a
  *maker* (`makerHint`). A hint on the explicit list of hints that create no
  memory is pure (`pureHint`).
* `allocSites c` and `makerSites c` list the words of the first two classes.
  Any other hint makes `allocSites` fail, because the contract's `cover` clause
  would not be known to hold. `allocSites_sound`, `makerSites_sound` and
  `allocSites_complete` state both directions.
* `contractB` decides `AllocatorContract` for a listed trace
  (`contractB_sound`).
* `program_contract_sound` is `Own.program_sound` with the layout derived
  from the relocation, the image and the entry `fp`, instead of an arbitrary
  layout. Under the contract, the derived layout is the only one used, so a
  degenerate layout cannot empty the ledger.

`demo_contract` is the non-vacuity witness on the `array_append` trace of
`OwnershipSites`. `demo_degenerate`, `demo_overlap`, `demo_late` and
`demo_below_floor` are the negative controls, both as theorems and as
rejections by `contractB`. String parsing does not reduce in the kernel, so
the hint classification is exercised by `tools/check_allocator_sites.lean`
(the registry's own renderings are accepted, a `SystemCall` is a maker, and a
forged rendering, a non-immediate size and an unknown hint are refused).
-/

namespace HairyCairoChecker.V1.Alloc

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own

/-! ## Allocation sites of the artifact -/

/-- Upstream's rendering of `AllocSegment { dst }`. -/
def renderSegment (d : CellRef) : String :=
  s!"Core(Core(AllocSegment \{ dst: {renderCell d} }))"

/-- Upstream's rendering of `AllocConstantSize { size: Immediate(n), dst }`. -/
def renderConstant (n : Nat) (d : CellRef) : String :=
  s!"Core(Core(AllocConstantSize \{ size: Immediate(BigIntAsHex \{ value: {n} }), dst: {renderCell d} }))"

/-- The rendering of an allocation hint with this destination and size. -/
def renderAlloc (d : CellRef) : Option Nat → String
  | none => renderSegment d
  | some n => renderConstant n d

/-- The registry's `array_new` hint is the `AllocSegment` rendering. -/
theorem hints_arrayNew (ins : List RefExpr) : Impl.hints .arrayNew ins = [(0, renderSegment ⟨.ap, 0⟩)] :=
  rfl

/-- The registry's `into_box` and `blake2s` hints are the `AllocConstantSize` rendering. -/
theorem renderAllocation_eq (n : Nat) : renderAllocation n = [(0, renderConstant n ⟨.ap, 0⟩)] := rfl

/-- `CellRef { register: R, offset: k` without the closing brace. -/
def parseCellBody (s : String) : Option CellRef :=
  match s.splitOn "CellRef { register: " with
  | ["", r] =>
    match r.splitOn ", offset: " with
    | [reg, off] => do
      let reg ← if reg == "AP" then some Register.ap else if reg == "FP" then some .fp else none
      let o ← off.toInt?
      pure ⟨reg, o⟩
    | _ => none
  | _ => none

/-- A candidate allocation hint: destination and optional immediate size. -/
def parseAlloc (s : String) : Option (CellRef × Option Nat) :=
  match s.splitOn " } }))" with
  | [head, ""] =>
    match head.splitOn "Core(Core(AllocSegment { dst: " with
    | ["", cell] => (parseCellBody cell).map (·, none)
    | _ =>
      match head.splitOn "Core(Core(AllocConstantSize { size: Immediate(BigIntAsHex { value: " with
      | ["", rest] =>
        match rest.splitOn " }), dst: " with
        | [num, cell] => do
          let n ← num.toNat?
          let d ← parseCellBody cell
          pure (d, some n)
        | _ => none
      | _ => none
  | _ => none

/-- Core hints that write only cells of existing segments, or none, and
create no memory. The dictionary hints here fill in an access record, read the
arena or drive the squash loop. `EvalCircuit` fills value cells the circuit
already allocated. -/
def pureHints : List String :=
  ["TestLessThan", "TestLessThanOrEqual", "TestLessThanOrEqualAddress", "WideMul128", "DivMod",
    "Uint256DivMod", "Uint512DivModByUint256", "SquareRoot", "Uint256SquareRoot", "LinearSplit",
    "FieldSqrt", "U256InvModN", "RandomEcPoint", "DebugPrint", "AssertLeFindSmallArcs",
    "AssertLeIsFirstArcExcluded", "AssertLeIsSecondArcExcluded", "Felt252DictEntryInit",
    "Felt252DictEntryUpdate", "GetSegmentArenaIndex", "InitSquashData", "GetCurrentAccessIndex",
    "ShouldSkipSquashLoop", "GetCurrentAccessDelta", "ShouldContinueSquashLoop", "GetNextDictKey",
    "EvalCircuit"]

/-- The hint is one of `pureHints`, or the runner's `AddTrace` marker, which
only records a flag or a backtrace outside the VM's memory. -/
def pureHint (s : String) : Bool :=
  (pureHints.any fun name => s.startsWith ("Core(Core(" ++ name ++ " {")) ||
    s.startsWith "External(AddTrace {"

/-- Hints that may create segments at places the artifact does not name:
`AllocFelt252Dict` puts the new dictionary's base in the segment arena, and a
system call or a cheatcode returns pointers to new segments. -/
def makerHints : List String :=
  ["Core(Core(AllocFelt252Dict {", "Starknet(SystemCall {", "Starknet(Cheatcode {"]

/-- The hint is one of `makerHints`. -/
def makerHint (s : String) : Bool := makerHints.any fun head => s.startsWith head

/-- What the allocator contract says about a hint. -/
inductive HintClass where
  /-- Allocates one segment, whose base goes to this cell, of this size if one is given. -/
  | alloc (d : CellRef) (size : Option Nat)
  /-- Creates no memory. -/
  | pure
  /-- May create memory at an unnamed place. -/
  | maker
  deriving DecidableEq, Repr

/-- The class of a hint, `none` for a hint on no list. An allocation is
accepted only when its rendering is exactly the hint. -/
def classify (s : String) : Option HintClass :=
  match parseAlloc s with
  | some (d, size) => if renderAlloc d size == s then some (.alloc d size) else none
  | none => if pureHint s then some .pure else if makerHint s then some .maker else none

theorem classify_alloc {s : String} {d : CellRef} {size : Option Nat}
    (h : classify s = some (.alloc d size)) : renderAlloc d size = s := by
  unfold classify at h
  split at h
  · split at h
    · next e _ _ he =>
      simp only [Option.some.injEq, HintClass.alloc.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using he
    · contradiction
  · split at h
    · simp at h
    · split at h <;> simp at h

theorem classify_pure {s : String} (h : classify s = some .pure) : pureHint s = true := by
  unfold classify at h
  split at h
  · split at h <;> simp at h
  · split at h
    · assumption
    · split at h <;> simp at h

theorem classify_maker {s : String} (h : classify s = some .maker) : makerHint s = true := by
  unfold classify at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · assumption
      · simp at h

/-- The sites of one hint. -/
def hintSites (pc : Nat) (s : String) : Option (List AllocSite) :=
  match classify s with
  | some (.alloc d size) => some [⟨pc, d, size⟩]
  | some _ => some []
  | none => none

/-- The sites of a list of hints, failing on any unclassified hint. -/
def collect : List (Nat × String) → Option (List AllocSite)
  | [] => some []
  | (pc, s) :: rest => do
    let a ← hintSites pc s
    let b ← collect rest
    pure (a ++ b)

/-- All hints of the artifact, one entry per hint. -/
def allHints (c : Casm) : List (Nat × String) := c.hints.flatMap fun (pc, hs) => hs.map (pc, ·)

/-- **The allocation sites of an artifact**, or `none` when some hint is on no list. -/
def allocSites (c : Casm) : Option (List AllocSite) := collect (allHints c)

/-- **The makers of an artifact**: the word offsets of its hints that may
create memory at an unnamed place. -/
def makerSites (c : Casm) : List Nat :=
  (allHints c).filterMap fun (pc, s) => if classify s = some .maker then some pc else none

theorem collect_sound : ∀ {xs : List (Nat × String)} {L : List AllocSite}, collect xs = some L →
    ∀ site ∈ L, ∃ s, (site.pc, s) ∈ xs ∧ classify s = some (.alloc site.dst site.size)
  | [], L, h, site, mem => by simp only [collect, Option.some.injEq] at h; subst h; simp at mem
  | (pc, s) :: rest, L, h, site, mem => by
    simp only [collect, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_append.mp mem with m | m
    · unfold hintSites at ha
      split at ha
      · next d size e =>
        simp only [Option.some.injEq] at ha
        subst ha
        simp only [List.mem_singleton] at m
        subst m
        exact ⟨s, List.mem_cons_self, e⟩
      · simp only [Option.some.injEq] at ha; subst ha; simp at m
      · contradiction
    · obtain ⟨s', hs', e⟩ := collect_sound hb site m
      exact ⟨s', List.mem_cons_of_mem _ hs', e⟩

theorem collect_complete : ∀ {xs : List (Nat × String)} {L : List AllocSite}, collect xs = some L →
    ∀ pc s, (pc, s) ∈ xs → classify s = some .pure ∨ classify s = some .maker ∨
      ∃ site ∈ L, site.pc = pc ∧ renderAlloc site.dst site.size = s
  | [], _, _, _, _, mem => by simp at mem
  | (pc, s) :: rest, L, h, pc', s', mem => by
    simp only [collect, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.mp mem with e | m
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      unfold hintSites at ha
      split at ha
      · next d size e =>
        simp only [Option.some.injEq] at ha
        subst ha
        exact .inr (.inr ⟨⟨pc', d, size⟩, by simp, rfl, classify_alloc e⟩)
      · next k ne e =>
        cases k with
        | alloc d size => exact absurd rfl (ne d size)
        | pure => exact .inl e
        | maker => exact .inr (.inl e)
      · contradiction
    · rcases collect_complete hb pc' s' m with p | q | ⟨site, hs, e⟩
      · exact .inl p
      · exact .inr (.inl q)
      · exact .inr (.inr ⟨site, List.mem_append_right _ hs, e⟩)

/-- Every derived site is an allocation hint of the artifact, rendered exactly. -/
theorem allocSites_sound {c : Casm} {L : List AllocSite} (h : allocSites c = some L) {site : AllocSite}
    (mem : site ∈ L) : ∃ hs, (site.pc, hs) ∈ c.hints ∧ renderAlloc site.dst site.size ∈ hs := by
  obtain ⟨s, hs, e⟩ := collect_sound h site mem
  simp only [allHints, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hs
  obtain ⟨⟨pc, hs'⟩, mem', s', ms, rfl, rfl⟩ := hs
  exact ⟨hs', mem', by rw [classify_alloc e]; exact ms⟩

/-- **Every hint of the artifact is classified.** It creates no memory, or
its word is a maker, or it is a derived site. -/
theorem allocSites_complete {c : Casm} {L : List AllocSite} (h : allocSites c = some L) {pc : Nat}
    {hs : List String} (mem : (pc, hs) ∈ c.hints) {s : String} (ms : s ∈ hs) :
    pureHint s = true ∨ pc ∈ makerSites c ∨ ∃ site ∈ L, site.pc = pc ∧ renderAlloc site.dst site.size = s := by
  have all : (pc, s) ∈ allHints c := by
    simp only [allHints, List.mem_flatMap, List.mem_map]; exact ⟨_, mem, s, ms, rfl⟩
  rcases collect_complete h pc s all with p | q | r
  · exact .inl (classify_pure p)
  · exact .inr (.inl (List.mem_filterMap.mpr ⟨_, all, by simp [q]⟩))
  · exact .inr (.inr r)

/-- Every maker is the word of a dictionary, system-call or cheatcode hint of the artifact. -/
theorem makerSites_sound {c : Casm} {pc : Nat} (h : pc ∈ makerSites c) :
    ∃ s, (pc, s) ∈ allHints c ∧ makerHint s = true := by
  obtain ⟨⟨pc', s⟩, mem, e⟩ := List.mem_filterMap.mp h
  by_cases q : classify s = some .maker
  · simp only [q, ↓reduceIte, Option.some.injEq] at e
    subst e
    exact ⟨s, mem, classify_maker q⟩
  · simp [q] at e

/-! ## Deciding the contract on a listed trace -/

/-- Two segments share no cell. -/
def disjB (g g' : Segment) : Bool :=
  decide (g.stop ≤ g'.base) || decide (g'.stop ≤ g.base) || decide (g.stop ≤ g.base) ||
    decide (g'.stop ≤ g'.base)

theorem disjB_sound {g g' : Segment} (h : disjB g g' = true) : g.Disjoint g' := by
  intro c a b
  simp only [disjB, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at a b
  omega

/-- `AllocSite.Hit` as a test. -/
def hitB (base : Nat) (m : Memory) (s : Registers) (site : AllocSite) (a : Allocation) : Bool :=
  s.pc == base + site.pc && (CellRef.read m s site.dst).map (·.val) == some a.seg.base &&
    match site.size with
    | some z => a.seg.stop == a.seg.base + z
    | none => true

theorem hitB_sound {base : Nat} {m : Memory} {s : Registers} {site : AllocSite} {a : Allocation}
    (h : hitB base m s site a = true) : site.Hit base m s a := by
  simp only [hitB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨pc, v⟩, z⟩ := h
  refine ⟨pc, v, fun z' e => ?_⟩
  rw [e] at z
  simpa using z

/-- **The contract on a listed trace of `n` steps.** -/
def contractB (R : Relocation) (base : Nat) (ws : List Int) (sites : List AllocSite) (makers : List Nat)
    (m : Memory) (states : List Registers) (n : Nat) (allocs : List Allocation) : Bool :=
  let tr := traceOf states
  let Lay := R.layout ws (tr 0).fp
  R.origin == base && decide (ws.length ≤ R.program) && decide (R.execBase ≤ (tr 0).fp) &&
    decide ((tr 0).fp ≤ R.builtinBase) && decide (R.floor < 2^64) &&
    ((List.range n).all fun k => (directCells m (tr k)).all Lay.direct) && boundedB m tr n &&
    ((List.range n).all fun k => sites.all fun site =>
      (tr k).pc != base + site.pc || allocs.any fun a => a.step == k && hitB base m (tr k) site a) &&
    (allocs.all fun a => decide (a.step < n) && (sites.any (fun site => hitB base m (tr a.step) site a) ||
        makers.any fun o => (tr a.step).pc == base + o) &&
      decide (R.floor ≤ a.seg.base) && decide (a.seg.base ≤ a.seg.stop) && decide (a.seg.stop < 2^64) &&
      untouchedB m a.seg.has tr a.step) &&
    decide (allocs.Pairwise fun a b => disjB a.seg b.seg = true) &&
    ((List.range n).all fun k => (accessCells m (tr k)).all fun c =>
      !decide (R.floor ≤ c) || allocs.any fun a => a.seg.has c)

theorem contractB_sound {R : Relocation} {base : Nat} {ws : List Int} {sites : List AllocSite}
    {makers : List Nat} {m : Memory} {states : List Registers} {n : Nat} {allocs : List Allocation}
    (h : contractB R base ws sites makers m states n allocs = true) :
    AllocatorContract R base ws sites makers m (traceOf states) n allocs := by
  simp only [contractB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.any_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨origin, image⟩, fr1⟩, fr2⟩, fl⟩, direct⟩, bd⟩, complete⟩, each⟩, pw⟩, cover⟩ := h
  refine ⟨origin, image, ⟨fr1, fr2⟩, fl, fun k hk c d => direct k hk c (directCells_complete d),
    boundedB_sound bd, fun k hk site mem pc => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha => ?_, pw.imp fun e => disjB_sound e, fun k hk c acc lo => ?_⟩
  · rcases complete k hk site mem with ne | ⟨a, ha, ek, hit⟩
    · exact absurd pc ne
    · exact ⟨a, ha, ek, hitB_sound hit⟩
  · obtain ⟨⟨⟨⟨⟨lt, src⟩, _⟩, _⟩, _⟩, _⟩ := each a ha
    refine ⟨lt, src.imp ?_ id⟩
    rintro ⟨site, ms, hit⟩
    exact ⟨site, ms, hitB_sound hit⟩
  · obtain ⟨⟨⟨⟨_, lo⟩, le⟩, _⟩, _⟩ := each a ha
    exact ⟨lo, le⟩
  · obtain ⟨⟨_, lt⟩, _⟩ := each a ha
    exact lt
  · exact untouchedB_sound (each a ha).2
  · rcases cover k hk c (accessCells_complete acc) with lt | ⟨a, ha, hc⟩
    · exact absurd lo lt
    · exact ⟨a, ha, hc⟩

/-! ## The backend theorem with the derived layout -/

/-- **Soundness for every run, with the derived layout.** For a program that
passes `verifyProgram`, the live run of `Automatic.Run` has, for every
relocation, allocation sites and allocations satisfying the allocator
contract, a placed ledger of its first heap accesses under the layout derived
from that relocation, the image and the entry `fp`, and each claim is made at
a listed site of a modeled statement or at an immediate slot. -/
theorem program_contract_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (ok : verifyProgram p c cert md r.envs = true) {f : SFunc} {args : List Sierra.Value}
    {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      ∀ R sites makers allocs, AllocatorContract R base c.bytecode.toList sites makers m tr N allocs →
        let Lay := R.layout c.bytecode.toList s₀.fp
        (realize m tr N Lay).Placed m tr N Lay ∧
          (∀ c k, (∃ i j, (realize m tr N Lay).Claims i j c k) ↔ HeapFirst m tr N Lay c k) ∧
          ∀ {i j cell k}, (realize m tr N Lay).Claims i j cell k →
            base ≤ (tr k).pc ∧ ∃ g, ((tr k).pc - base, g) ∈ sitesOf p c cert md r.envs ∧
              g.modeled = true := by
  obtain ⟨N, tr, h0, hn, ht, rest⟩ := program_sound ok run
  refine ⟨N, tr, h0, hn, ht, fun R sites makers allocs hc => ?_⟩
  have seg := hc.seg
  rw [h0] at seg
  exact rest _ seg hc.bounded

/-! ## Non-vacuity and negative controls -/

/-- Program `[0, 2)`, execution `[2, 64)`, no builtins: heap from 64. -/
def demoReloc : Relocation := ⟨0, 2, 62, [], []⟩

/-- The pointer at `[fp+1]` comes from an `AllocSegment` hint at word 0. -/
def demoSites : List AllocSite := [⟨0, ⟨.fp, 1⟩, none⟩]

/-- The segment `[100, 102)` allocated at step 0. -/
def demoAllocs : List Allocation := [⟨0, ⟨100, 102⟩⟩]

theorem demo_contractB :
    contractB demoReloc 0 demoImage demoSites [] demoAppendMemory demoAppendStates 2 demoAllocs = true := by
  decide

/-- **Non-vacuity.** The `array_append` trace satisfies the contract, its
derived layout has floor 64, and the realized ledger under that layout claims
cell 101 at step 1. -/
theorem demo_contract :
    AllocatorContract demoReloc 0 demoImage demoSites [] demoAppendMemory (traceOf demoAppendStates) 2
        demoAllocs ∧
      (demoReloc.layout demoImage 8).floor = 64 ∧
      ∃ i j, (realize demoAppendMemory (traceOf demoAppendStates) 2 (demoReloc.layout demoImage 8)).Claims
        i j 101 1 := by
  have hc := contractB_sound demo_contractB
  refine ⟨hc, rfl, ?_⟩
  have ht : Trace demoAppendMemory 2 (traceOf demoAppendStates) := fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> exact stepB_sound (by decide)
  have seg := hc.seg
  have acc : Accesses demoAppendMemory (traceOf demoAppendStates 1) 101 := accessesB_sound (by decide)
  refine realize_write seg (by decide) (by decide) acc ?_
  intro j hj
  have : j = 0 := by omega
  subst this
  exact stepB_sound (by decide)

/-- A relocation whose execution segment reaches `2^64 - 1`. -/
def degenerateReloc : Relocation := ⟨0, 2, 2^64 - 3, [], []⟩

/-- **Negative control: degenerate layout.** Its floor `2^64 - 1` lies above
the pointer 100 the run receives from the allocation hint, so it is rejected. -/
theorem demo_degenerate :
    ¬AllocatorContract degenerateReloc 0 demoImage demoSites [] demoAppendMemory (traceOf demoAppendStates) 2
        demoAllocs ∧
      contractB degenerateReloc 0 demoImage demoSites [] demoAppendMemory demoAppendStates 2 demoAllocs = false := by
  refine ⟨not_of_low_alloc (k := 0) (site := ⟨0, ⟨.fp, 1⟩, none⟩) (v := 100) (by decide) (by simp [demoSites])
    rfl rfl (by decide), by decide⟩

/-- Two allocations sharing cell 101. -/
def overlapAllocs : List Allocation := [⟨0, ⟨100, 102⟩⟩, ⟨0, ⟨101, 103⟩⟩]

/-- **Negative control: overlapping allocations.** -/
theorem demo_overlap :
    ¬AllocatorContract demoReloc 0 demoImage demoSites [] demoAppendMemory (traceOf demoAppendStates) 2
        overlapAllocs ∧
      contractB demoReloc 0 demoImage demoSites [] demoAppendMemory demoAppendStates 2 overlapAllocs = false :=
  ⟨not_of_overlap (i := 0) (j := 1) (c := 101) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide⟩

/-- The hint moved to word 1: the segment is allocated after step 0 read cell 100. -/
def lateSites : List AllocSite := [⟨1, ⟨.fp, 1⟩, none⟩]

/-- The segment `[100, 102)` allocated at step 1. -/
def lateAllocs : List Allocation := [⟨1, ⟨100, 102⟩⟩]

/-- **Negative control: late allocation.** A segment containing a cell an
earlier step read is not fresh. -/
theorem demo_late :
    ¬AllocatorContract demoReloc 0 demoImage lateSites [] demoAppendMemory (traceOf demoAppendStates) 2
        lateAllocs ∧
      contractB demoReloc 0 demoImage lateSites [] demoAppendMemory demoAppendStates 2 lateAllocs = false :=
  ⟨not_of_early (a := ⟨1, ⟨100, 102⟩⟩) (c := 100) (k := 0) (by simp [lateAllocs]) (by decide) (by decide)
    (accessesB_sound (by decide)), by decide⟩

/-- **Negative control: an allocation over the frame.** -/
theorem demo_below_floor :
    ¬AllocatorContract demoReloc 0 demoImage demoSites [] demoAppendMemory (traceOf demoAppendStates) 2
      [⟨0, ⟨8, 10⟩⟩] :=
  not_of_below_floor (a := ⟨0, ⟨8, 10⟩⟩) (by simp) (by decide)

/-- **Makers.** The same allocation, made by a hint that does not name its
destination: accepted when word 0 is a maker, refused when no list has it. -/
theorem demo_maker :
    AllocatorContract demoReloc 0 demoImage [] [0] demoAppendMemory (traceOf demoAppendStates) 2 demoAllocs ∧
      contractB demoReloc 0 demoImage [] [] demoAppendMemory demoAppendStates 2 demoAllocs = false ∧
      contractB demoReloc 0 demoImage [] [1] demoAppendMemory demoAppendStates 2 demoAllocs = false :=
  ⟨contractB_sound (by decide), by decide, by decide⟩

/-- The execution segment ends at 60 and the caller's memory `[60, 102)` follows it. -/
def priorReloc : Relocation := ⟨0, 2, 58, [], [42]⟩

/-- **Prior segments.** A run that only reads memory its caller made satisfies
the contract with no allocation when `prior` lists that memory. Without it the
read is of a heap cell no allocation covers. -/
theorem demo_prior :
    AllocatorContract priorReloc 0 demoImage [] [] demoAppendMemory (traceOf demoAppendStates) 2 [] ∧
      contractB ⟨0, 2, 58, [], []⟩ 0 demoImage [] [] demoAppendMemory demoAppendStates 2 [] = false :=
  ⟨contractB_sound (by decide), by decide⟩

end HairyCairoChecker.V1.Alloc
