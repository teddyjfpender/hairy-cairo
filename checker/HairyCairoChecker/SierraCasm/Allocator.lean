import HairyCairoChecker.SierraCasm.OwnershipRun
import HairyCairoSpec.Trust.Allocator

/-! # Allocation sites from the artifact, and the contract on concrete runs

`HairyCairoSpec.Trust.AllocatorContract` is the single trusted premise of the
ownership receipt. This file derives its inputs from the artifact and checks
it on concrete traces.

* `allocSites c` reads the allocation hints of the CASM artifact. Each hint
  string is either an `AllocSegment` or `AllocConstantSize` hint with an
  immediate size, accepted only when re-rendering the parsed site gives back
  the exact string (`classify_alloc`), or a hint on the explicit list of
  hints that do not create memory (`pureHint`). Any other hint (dictionary
  allocation, system calls, cheatcodes, unknown text) makes `allocSites`
  fail, because the contract's `cover` clause would not hold for memory such
  a hint creates. `allocSites_sound` and `allocSites_complete` state both
  directions.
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
(the registry's own renderings are accepted; a `SystemCall`, a forged
rendering and a non-immediate size are refused).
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

/-- Hints that write only cells of existing segments and create no memory. -/
def pureHints : List String :=
  ["TestLessThan", "TestLessThanOrEqual", "TestLessThanOrEqualAddress", "WideMul128", "DivMod",
    "Uint256DivMod", "Uint512DivModByUint256", "SquareRoot", "Uint256SquareRoot", "LinearSplit",
    "FieldSqrt", "U256InvModN", "RandomEcPoint", "DebugPrint", "AssertLeFindSmallArcs",
    "AssertLeIsFirstArcExcluded", "AssertLeIsSecondArcExcluded"]

/-- The hint is one of `pureHints`. -/
def pureHint (s : String) : Bool := pureHints.any fun name => s.startsWith ("Core(Core(" ++ name ++ " {")

/-- `some (some (d, size))` for an allocation hint, `some none` for a pure
hint, `none` for any other hint. An allocation is accepted only when its
rendering is exactly the hint. -/
def classify (s : String) : Option (Option (CellRef × Option Nat)) :=
  match parseAlloc s with
  | some (d, size) => if renderAlloc d size == s then some (some (d, size)) else none
  | none => if pureHint s then some none else none

theorem classify_alloc {s : String} {d : CellRef} {size : Option Nat}
    (h : classify s = some (some (d, size))) : renderAlloc d size = s := by
  unfold classify at h
  split at h
  · split at h
    · next e _ _ he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using he
    · contradiction
  · split at h <;> simp at h

theorem classify_pure {s : String} (h : classify s = some none) : pureHint s = true := by
  unfold classify at h
  split at h
  · split at h <;> simp at h
  · split at h
    · assumption
    · simp at h

/-- The sites of one hint. -/
def hintSites (pc : Nat) (s : String) : Option (List AllocSite) :=
  match classify s with
  | some (some (d, size)) => some [⟨pc, d, size⟩]
  | some none => some []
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

/-- **The allocation sites of an artifact**, or `none` when some hint is
neither an allocation nor a pure hint. -/
def allocSites (c : Casm) : Option (List AllocSite) := collect (allHints c)

theorem collect_sound : ∀ {xs : List (Nat × String)} {L : List AllocSite}, collect xs = some L →
    ∀ site ∈ L, ∃ s, (site.pc, s) ∈ xs ∧ classify s = some (some (site.dst, site.size))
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
    ∀ pc s, (pc, s) ∈ xs → pureHint s = true ∨ ∃ site ∈ L, site.pc = pc ∧ renderAlloc site.dst site.size = s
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
        exact .inr ⟨⟨pc', d, size⟩, by simp, rfl, classify_alloc e⟩
      · next e => exact .inl (classify_pure e)
      · contradiction
    · rcases collect_complete hb pc' s' m with p | ⟨site, hs, e⟩
      · exact .inl p
      · exact .inr ⟨site, List.mem_append_right _ hs, e⟩

/-- Every derived site is an allocation hint of the artifact, rendered exactly. -/
theorem allocSites_sound {c : Casm} {L : List AllocSite} (h : allocSites c = some L) {site : AllocSite}
    (mem : site ∈ L) : ∃ hs, (site.pc, hs) ∈ c.hints ∧ renderAlloc site.dst site.size ∈ hs := by
  obtain ⟨s, hs, e⟩ := collect_sound h site mem
  simp only [allHints, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hs
  obtain ⟨⟨pc, hs'⟩, mem', s', ms, rfl, rfl⟩ := hs
  exact ⟨hs', mem', by rw [classify_alloc e]; exact ms⟩

/-- **Every hint of the artifact is classified.** It is either a pure hint or a derived site. -/
theorem allocSites_complete {c : Casm} {L : List AllocSite} (h : allocSites c = some L) {pc : Nat}
    {hs : List String} (mem : (pc, hs) ∈ c.hints) {s : String} (ms : s ∈ hs) :
    pureHint s = true ∨ ∃ site ∈ L, site.pc = pc ∧ renderAlloc site.dst site.size = s :=
  collect_complete h pc s (by simp only [allHints, List.mem_flatMap, List.mem_map]; exact ⟨_, mem, s, ms, rfl⟩)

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
def contractB (R : Relocation) (base : Nat) (ws : List Int) (sites : List AllocSite) (m : Memory)
    (states : List Registers) (n : Nat) (allocs : List Allocation) : Bool :=
  let tr := traceOf states
  let Lay := R.layout ws (tr 0).fp
  R.origin == base && decide (ws.length ≤ R.program) && decide (R.execBase ≤ (tr 0).fp) &&
    decide ((tr 0).fp ≤ R.builtinBase) && decide (R.floor < 2^64) &&
    ((List.range n).all fun k => (directCells m (tr k)).all Lay.direct) && boundedB m tr n &&
    ((List.range n).all fun k => sites.all fun site =>
      (tr k).pc != base + site.pc || allocs.any fun a => a.step == k && hitB base m (tr k) site a) &&
    (allocs.all fun a => decide (a.step < n) && sites.any (fun site => hitB base m (tr a.step) site a) &&
      decide (R.floor ≤ a.seg.base) && decide (a.seg.base ≤ a.seg.stop) && decide (a.seg.stop < 2^64) &&
      untouchedB m a.seg.has tr a.step) &&
    decide (allocs.Pairwise fun a b => disjB a.seg b.seg = true) &&
    ((List.range n).all fun k => (accessCells m (tr k)).all fun c =>
      !decide (R.floor ≤ c) || allocs.any fun a => a.seg.has c)

theorem contractB_sound {R : Relocation} {base : Nat} {ws : List Int} {sites : List AllocSite}
    {m : Memory} {states : List Registers} {n : Nat} {allocs : List Allocation}
    (h : contractB R base ws sites m states n allocs = true) :
    AllocatorContract R base ws sites m (traceOf states) n allocs := by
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
  · obtain ⟨⟨⟨⟨⟨lt, site, ms, hit⟩, _⟩, _⟩, _⟩, _⟩ := each a ha
    exact ⟨lt, site, ms, hitB_sound hit⟩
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
      ∀ R sites allocs, AllocatorContract R base c.bytecode.toList sites m tr N allocs →
        let Lay := R.layout c.bytecode.toList s₀.fp
        (realize m tr N Lay).Placed m tr N Lay ∧
          (∀ c k, (∃ i j, (realize m tr N Lay).Claims i j c k) ↔ HeapFirst m tr N Lay c k) ∧
          ∀ {i j cell k}, (realize m tr N Lay).Claims i j cell k →
            base ≤ (tr k).pc ∧ ∃ g, ((tr k).pc - base, g) ∈ sitesOf p c cert md r.envs ∧
              g.modeled = true := by
  obtain ⟨N, tr, h0, hn, ht, rest⟩ := program_sound ok run
  refine ⟨N, tr, h0, hn, ht, fun R sites allocs hc => ?_⟩
  have seg := hc.seg
  rw [h0] at seg
  exact rest _ seg hc.bounded

/-! ## Non-vacuity and negative controls -/

/-- Program `[0, 2)`, execution `[2, 64)`, no builtins: heap from 64. -/
def demoReloc : Relocation := ⟨0, 2, 62, []⟩

/-- The pointer at `[fp+1]` comes from an `AllocSegment` hint at word 0. -/
def demoSites : List AllocSite := [⟨0, ⟨.fp, 1⟩, none⟩]

/-- The segment `[100, 102)` allocated at step 0. -/
def demoAllocs : List Allocation := [⟨0, ⟨100, 102⟩⟩]

theorem demo_contractB :
    contractB demoReloc 0 demoImage demoSites demoAppendMemory demoAppendStates 2 demoAllocs = true := by
  decide

/-- **Non-vacuity.** The `array_append` trace satisfies the contract, its
derived layout has floor 64, and the realized ledger under that layout claims
cell 101 at step 1. -/
theorem demo_contract :
    AllocatorContract demoReloc 0 demoImage demoSites demoAppendMemory (traceOf demoAppendStates) 2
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
def degenerateReloc : Relocation := ⟨0, 2, 2^64 - 3, []⟩

/-- **Negative control: degenerate layout.** Its floor `2^64 - 1` lies above
the pointer 100 the run receives from the allocation hint, so it is rejected. -/
theorem demo_degenerate :
    ¬AllocatorContract degenerateReloc 0 demoImage demoSites demoAppendMemory (traceOf demoAppendStates) 2
        demoAllocs ∧
      contractB degenerateReloc 0 demoImage demoSites demoAppendMemory demoAppendStates 2 demoAllocs = false := by
  refine ⟨not_of_low_alloc (k := 0) (site := ⟨0, ⟨.fp, 1⟩, none⟩) (v := 100) (by decide) (by simp [demoSites])
    rfl rfl (by decide), by decide⟩

/-- Two allocations sharing cell 101. -/
def overlapAllocs : List Allocation := [⟨0, ⟨100, 102⟩⟩, ⟨0, ⟨101, 103⟩⟩]

/-- **Negative control: overlapping allocations.** -/
theorem demo_overlap :
    ¬AllocatorContract demoReloc 0 demoImage demoSites demoAppendMemory (traceOf demoAppendStates) 2
        overlapAllocs ∧
      contractB demoReloc 0 demoImage demoSites demoAppendMemory demoAppendStates 2 overlapAllocs = false :=
  ⟨not_of_overlap (i := 0) (j := 1) (c := 101) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide⟩

/-- The hint moved to word 1: the segment is allocated after step 0 read cell 100. -/
def lateSites : List AllocSite := [⟨1, ⟨.fp, 1⟩, none⟩]

/-- The segment `[100, 102)` allocated at step 1. -/
def lateAllocs : List Allocation := [⟨1, ⟨100, 102⟩⟩]

/-- **Negative control: late allocation.** A segment containing a cell an
earlier step read is not fresh. -/
theorem demo_late :
    ¬AllocatorContract demoReloc 0 demoImage lateSites demoAppendMemory (traceOf demoAppendStates) 2
        lateAllocs ∧
      contractB demoReloc 0 demoImage lateSites demoAppendMemory demoAppendStates 2 lateAllocs = false :=
  ⟨not_of_early (a := ⟨1, ⟨100, 102⟩⟩) (c := 100) (k := 0) (by simp [lateAllocs]) (by decide) (by decide)
    (accessesB_sound (by decide)), by decide⟩

/-- **Negative control: an allocation over the frame.** -/
theorem demo_below_floor :
    ¬AllocatorContract demoReloc 0 demoImage demoSites demoAppendMemory (traceOf demoAppendStates) 2
      [⟨0, ⟨8, 10⟩⟩] :=
  not_of_below_floor (a := ⟨0, ⟨8, 10⟩⟩) (by simp) (by decide)

end HairyCairoChecker.V1.Alloc
