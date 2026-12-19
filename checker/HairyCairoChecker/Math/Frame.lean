import HairyCairoChecker.Math.Site
import HairyCairoChecker.Math.FrameLayout
import HairyCairoChecker.SierraCasm.Executable
import HairyCairoSpec.Refine.MathFrame

/-! # Dense allocation prefix at a checked function entry

An eligible prefix starts at a unique function entry and ends with one
positive finalize_locals. Every row is checked at its real PC, including
the nominal output, slot, AP change and concrete reservation instruction.
This local rule supplies no initialized payload to later instructions.
-/

namespace HairyCairoChecker.Math.Frame

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.Frame MathFrame V1

/-- Allocation order is the order of Sierra statements. -/
structure Plan where
  /-- Function entry statement. -/
  start : Nat
  /-- One positive slot per allocation. -/
  slots : List Local
  deriving DecidableEq, Repr

/-- Index of the unique reservation. -/
def Plan.stop (u : Plan) := u.start + u.slots.length

private def targets : SStmt → List Nat
  | .invoke _ _ bs => bs.filterMap (·.target)
  | .ret _ => []

private def boundary (p : V1.Sierra) (start : Nat) : Bool :=
  start == 0 || match p.stmts[start-1]? with
    | some (.ret _) => true
    | some (.invoke _ _ bs) => bs.all (·.target.isSome)
    | none => false

private def nameAt (p : V1.Sierra) (i : Nat) : Option String := do
  let .invoke id _ _ ← p.stmts[i]? | none
  return (← p.libfuncs.lookup id).generic

private def frameRow (p : V1.Sierra) (i : Nat) : Bool :=
  (nameAt p i).any (fun name => name == "alloc_local" || name == "finalize_locals")

/-- The next function entry, or the statement count. -/
def Plan.limit (u : Plan) (p : V1.Sierra) : Nat :=
  ((p.funcs.map SFunc.entry).filter (fun j => u.start < j)).foldl Nat.min p.stmts.size

private def successors (p : V1.Sierra) (i : Nat) : List Nat :=
  match p.stmts[i]? with
  | some (.invoke _ _ bs) => bs.map (fun b => b.target.getD (i+1))
  | _ => []

private def closed (p : V1.Sierra) (u : Plan) : Bool :=
  u.stop < u.limit p && (List.range' u.start (u.limit p - u.start)).all (fun i =>
    (!frameRow p i || i ≤ u.stop) && (successors p i).all (fun j =>
      if i < u.stop then j == i+1 else u.stop < j && j < u.limit p))

private def entries (p : V1.Sierra) (u : Plan) :=
  p.funcs.filter fun f => u.start ≤ f.entry && f.entry ≤ u.stop

/-- Match both entry tables, exclude all interior targets and aliases of
the two physical words, and rule out another reservation in this body. -/
def Origin (p : V1.Sierra) (t : Cert) (u : Plan) : Prop :=
  (p.funcs.map SFunc.id).Nodup ∧ (p.libfuncs.map Prod.fst).Nodup ∧
    (entries p u).map SFunc.entry = [u.start] ∧
    ((entries p u).flatMap (fun f => f.params.map Prod.fst) ++ (u.slots.map Local.result)).Nodup ∧
    t.entries.length = p.funcs.length ∧
    ((p.funcs.map SFunc.entry).zip t.entries).lookup u.start = some (some (pcOfCert t u.start)) ∧
    boundary p u.start ∧
    (p.stmts.toList.flatMap targets).all (fun j => j < u.start || u.stop < j) ∧
    (List.range p.stmts.size).all (fun j =>
      let pc := pcOfCert t u.start
      if u.start ≤ j && j ≤ u.stop then pcOfCert t j == pc
      else pcOfCert t j < pc || pc+2 ≤ pcOfCert t j) ∧
    closed p u

instance (p : V1.Sierra) (t : Cert) (u : Plan) : Decidable (Origin p t u) := by
  unfold Origin
  infer_instance

/-- Bind the actual wrapper, result variable, and all the FP references. -/
def Allocated (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site)
    (x : Local) (slot : Nat) : Prop :=
  d.generic = "alloc_local" ∧ argument d = some x.ty ∧ storage p x.ty = some (x.wrapper, x.width) ∧
    s.branches.map (·.results) = [[x.result]] ∧ ctx.outs = [[localCells slot x.width]] ∧
    s.Fallthrough p (.allocLocal slot x.width) 0 0 (some 0) [localCells slot x.width] ∧
    p.implFor d ctx = some (.allocLocal slot x.width)

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (x : Local) (slot : Nat) :
    Decidable (Allocated p d ctx s x slot) := by
  unfold Allocated
  infer_instance

/-- The positive amount comes from the allocation widths. Both code words
must match before the registry's decoded amount can be used. -/
def Reserved (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (k : Nat) : Prop :=
  d.generic = "finalize_locals" ∧ d.args = [] ∧ ctx.outs = [[]] ∧
    s.Fallthrough p (.finalizeLocals k) 0 2 (some k) [] ∧
    s.image.slice s.pc 2 = wordsOf (reservation k).code ∧ s.image.hintsIn s.pc (s.pc+2) = [] ∧
    (ctx.code ()).take 2 = wordsOf (reservation k).code ∧ p.implFor d ctx = some (.finalizeLocals k)

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (k : Nat) :
    Decidable (Reserved p d ctx s k) := by
  unfold Reserved
  infer_instance

private def atRow (p : V1.Sierra) (s : Site) (i : Nat)
    (test : V1.Decl → ImplCtx → Site → Bool) : Bool :=
  match p.stmts[i]? with
  | some (.invoke id args bs) =>
    (p.libfuncs.lookup id).any fun d =>
      test d (implCtx {} s.image s.cert i) ⟨s.image, s.cert, i, args, bs⟩
  | _ => false

private def localAt (p : V1.Sierra) (s : Site) (u : Plan) (i : Nat) : Bool :=
  u.slots[i]?.any fun x => atRow p s (u.start+i) fun d ctx a =>
    decide (Allocated p d ctx a x (offset u.slots i))

/-- Complete validation of the prefix, independent of the row queried. -/
def Certified (p : V1.Sierra) (s : Site) (u : Plan) : Prop :=
  Admitted u.slots ∧ (p.types.map Prod.fst).Nodup ∧ (p.sizes.map Prod.fst).Nodup ∧
    (p.declared.map Prod.fst).Nodup ∧ Origin p s.cert u ∧
    (List.range u.slots.length).all (localAt p s u) ∧
    atRow p s u.stop (fun d ctx a => decide (Reserved p d ctx a (size u.slots)))

instance (p : V1.Sierra) (s : Site) (u : Plan) : Decidable (Certified p s u) := by
  unfold Certified
  infer_instance

/-- The queried row also uses its original metadata-bearing context. -/
def Selected (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (u : Plan) : Prop :=
  Certified p s u ∧ u.start ≤ s.index ∧
    if s.index = u.stop then Reserved p d ctx s (size u.slots)
    else (u.slots[s.index-u.start]?.any fun x =>
      decide (Allocated p d ctx s x (offset u.slots (s.index-u.start)))) = true

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (u : Plan) :
    Decidable (Selected p d ctx s u) := by
  unfold Selected
  split <;> infer_instance

private def slotFor (p : V1.Sierra) (i : Nat) : Option Local := do
  let .invoke id [] [⟨none, [result]⟩] ← p.stmts[i]? | none
  let ty ← argument (← p.libfuncs.lookup id)
  let (wrapper, width) ← storage p ty
  return ⟨ty, wrapper, result, width⟩

private def candidate (p : V1.Sierra) (s : Site) : Option Plan := do
  let start := ((p.funcs.map SFunc.entry).filter (· ≤ s.index)).foldl Nat.max 0
  let rows := (List.range' start (p.stmts.size-start)).takeWhile fun i =>
    nameAt p i == some "alloc_local"
  return ⟨start, ← rows.mapM (slotFor p)⟩

/-- Look up the containing prefix. A candidate still needs Certified evidence. -/
def containing (p : V1.Sierra) (s : Site) : Option Plan := candidate p s

/-- Publication requires the whole prefix, including a nonempty frame. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) :
    Option {u // Selected p d ctx s u} := do
  let u ← candidate p s
  if h : Selected p d ctx s u then some ⟨u, h⟩ else none

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {s : Site} {u : Plan}

theorem origin (h : Certified p s u) : Origin p s.cert u := h.2.2.2.2.1

/-- The only function starting anywhere in the prefix is its owner. -/
theorem owner (h : Certified p s u) :
    ∃ f ∈ p.funcs, f.entry = u.start ∧
      (∀ g ∈ p.funcs, u.start ≤ g.entry → g.entry ≤ u.stop → g = f) ∧
      ((p.funcs.map SFunc.entry).zip s.cert.entries).lookup u.start = some (some (pcOfCert s.cert u.start)) ∧
      (f.params.map Prod.fst ++ u.slots.map Local.result).Nodup := by
  obtain ⟨_, _, starts, names, _, pc, _⟩ := origin h
  obtain ⟨f, alone, eq⟩ := List.map_eq_singleton_iff.mp starts
  have included : f ∈ entries p u := by simp [alone]
  rw [alone] at names
  refine ⟨f, (List.mem_filter.mp included).1, eq, ?_, pc, by simpa using names⟩
  intro g valid lo hi
  have found : g ∈ entries p u := List.mem_filter.mpr ⟨valid, by simp [lo, hi]⟩
  exact List.mem_singleton.mp (alone ▸ found)

/-- No non-fallthrough edge enters the function's allocation prefix. -/
theorem no_target (h : Certified p s u) {lf args bs} (inv : SStmt.invoke lf args bs ∈ p.stmts.toList)
    {b : SBranch} (branch : b ∈ bs) {j : Nat} (target : b.target = some j) :
    j < u.start ∨ u.stop < j := by
  obtain ⟨_, _, _, _, _, _, _, edges, _⟩ := origin h
  have hit : j ∈ p.stmts.toList.flatMap targets :=
    List.mem_flatMap.mpr ⟨_, inv, List.mem_filterMap.mpr ⟨b, branch, target⟩⟩
  simpa using List.all_eq_true.mp edges j hit

/-- A preceding instruction cannot fall through into the entry. -/
theorem no_predecessor (h : Certified p s u) (prior : 0 < u.start) {lf args bs}
    (inv : p.stmts[u.start-1]? = some (.invoke lf args bs)) {b : SBranch} (br : b ∈ bs) :
    b.target ≠ none := by
  obtain ⟨_, _, _, _, _, _, isolated, _⟩ := origin h
  simp [boundary, inv, Nat.ne_of_gt prior] at isolated
  intro absent
  have := isolated b br
  simp [absent] at this

/-- From the reservation onward no branch of this function can reach
another allocation or repeat its reservation. -/
theorem confined (h : Certified p s u) {i : Nat} (lo : u.stop ≤ i) (hi : i < u.limit p)
    {lf args bs} (inv : p.stmts[i]? = some (.invoke lf args bs)) {b : SBranch} (br : b ∈ bs) :
    let j := b.target.getD (i+1)
    u.stop < j ∧ j < u.limit p ∧ nameAt p j ≠ some "alloc_local" ∧
      nameAt p j ≠ some "finalize_locals" := by
  obtain ⟨_, _, _, _, _, _, _, _, _, safe⟩ := origin h
  simp only [closed, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1] at safe
  have span : u.start ≤ u.stop := by simp [Plan.stop]
  have atI := (safe.2 i (by omega)).2
  let j := b.target.getD (i+1)
  have next : j ∈ successors p i := by
    rw [successors, inv]
    exact List.mem_map.mpr ⟨b, br, rfl⟩
  have bounds := atI j next
  simp [Nat.not_lt_of_ge lo] at bounds
  have later := (safe.2 j (by omega)).1
  have after : ¬ j ≤ u.stop := by omega
  simp [after, frameRow] at later
  refine ⟨bounds.1, bounds.2, ?_, ?_⟩
  · intro e; change nameAt p j = _ at e; simp [e] at later
  · intro e; change nameAt p j = _ at e; simp [e] at later

/-- There is no second logical entry at either of the reservation words. -/
theorem physical (h : Certified p s u) {i : Nat} (hi : i < p.stmts.size) :
    let pc := pcOfCert s.cert u.start
    if u.start ≤ i ∧ i ≤ u.stop then pcOfCert s.cert i = pc
    else pcOfCert s.cert i < pc ∨ pc+2 ≤ pcOfCert s.cert i := by
  obtain ⟨_, _, _, _, _, _, _, _, positions, _⟩ := origin h
  have here := List.all_eq_true.mp positions _ (List.mem_range.mpr hi)
  simpa using here

private theorem lookup {i : Nat} {test : V1.Decl → ImplCtx → Site → Bool}
    (h : atRow p s i test) :
    ∃ id args bs d, p.stmts[i]? = some (.invoke id args bs) ∧ p.libfuncs.lookup id = some d ∧
      test d (implCtx {} s.image s.cert i) ⟨s.image, s.cert, i, args, bs⟩ := by
  unfold atRow at h
  split at h <;> try contradiction
  next id args bs inv =>
    cases found : p.libfuncs.lookup id with
    | none => simp [found] at h
    | some d => exact ⟨id, args, bs, d, inv, found, by simpa [found] using h⟩

/-- Recover the actual allocation row at any position in the prefix. -/
theorem allocation_at (h : Certified p s u) (i : Nat) (hi : i < u.slots.length) :
    let j := u.start+i
    ∃ id args bs d, p.stmts[j]? = some (.invoke id args bs) ∧ p.libfuncs.lookup id = some d ∧
      Allocated p d (implCtx {} s.image s.cert j) ⟨s.image, s.cert, j, args, bs⟩
        u.slots[i] (offset u.slots i) := by
  have selected := List.all_eq_true.mp h.2.2.2.2.2.1 _ (List.mem_range.mpr hi)
  rw [localAt, List.getElem?_eq_getElem hi] at selected
  obtain ⟨id, args, bs, d, inv, decl, ok⟩ := lookup (p := p) (s := s)
    (i := u.start+i) (test := fun d ctx a =>
      decide (Allocated p d ctx a u.slots[i] (offset u.slots i))) selected
  exact ⟨id, args, bs, d, inv, decl, of_decide_eq_true ok⟩

theorem reservation_at (h : Certified p s u) :
    ∃ id args bs d, p.stmts[u.stop]? = some (.invoke id args bs) ∧ p.libfuncs.lookup id = some d ∧
      Reserved p d (implCtx {} s.image s.cert u.stop) ⟨s.image, s.cert, u.stop, args, bs⟩
        (size u.slots) := by
  obtain ⟨id, args, bs, d, inv, decl, ok⟩ := lookup h.2.2.2.2.2.2
  exact ⟨id, args, bs, d, inv, decl, of_decide_eq_true ok⟩

/-- The last row reserves exactly the allocation total and advances two words. -/
theorem words (h : Certified p s u) :
    let pc := pcOfCert s.cert u.start
    s.image.slice pc 2 = wordsOf (reservation (size u.slots)).code ∧
      pcOfCert s.cert (u.stop + 1) = pc + 2 ∧ s.image.hintsIn pc (pc + 2) = [] := by
  obtain ⟨_, _, _, _, inv, _, _, _, _, span, code, hints, _⟩ := reservation_at h
  obtain ⟨_, _, _, _, _, next, _⟩ := span
  have position := physical h (Array.getElem?_eq_some_iff.mp inv).choose
  have eq : pcOfCert s.cert u.stop = pcOfCert s.cert u.start := by
    simpa [Plan.stop] using position
  simp only [Site.pc, eq] at next code hints
  exact ⟨code, next, hints⟩

/-- The current invocation is either the finalizer or the allocation at
the precise offset determined by the earlier declarations. -/
theorem current (h : Selected p d ctx s u) :
    (s.index = u.stop ∧ Reserved p d ctx s (size u.slots)) ∨
    ∃ i, ∃ hi : i < u.slots.length, s.index = u.start + i ∧
      Allocated p d ctx s u.slots[i] (offset u.slots i) := by
  obtain ⟨_, start, chosen⟩ := h
  split at chosen
  · exact .inl ⟨by assumption, chosen⟩
  · cases atSlot : u.slots[s.index-u.start]? with
    | none => simp [atSlot] at chosen
    | some x =>
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atSlot
      rw [atSlot] at chosen
      exact .inr ⟨_, hi, by omega, of_decide_eq_true chosen⟩

/-- A checked execution is possible on one common image. The evaluator
uses the zero filler for tokens. Every admissible future tuple, including
a nonzero one, gives the same token and is possible on the machine. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (u : Plan) : Prop :=
  Selected p d ctx s u ∧
    (∀ i, ∀ hi : i < u.slots.length,
      let x := u.slots[i]
      let slot := offset u.slots i
      let impl := Impl.allocLocal slot x.width
      (∀ target, impl.build target [] = some (allocation slot x.width)) ∧
      (∀ R fresh, Executable.run R fresh impl [] = some (0, [List.replicate x.width 0])) ∧
      (∀ R b ys, (impl.sem R).rel b [] ys ↔ erase x b ys = token x) ∧
      ∀ v : Sierra.Value, v.length = x.width →
        ∃ mem r, Execution u.slots mem r ∧ (localCells slot x.width).eval mem r = some v) ∧
    (let k := size u.slots
     let impl := Impl.finalizeLocals k
     (∀ target, impl.build target [] = some (reservation k)) ∧
     (∀ R fresh, Executable.run R fresh impl [] = some (0, [])) ∧
     (∀ R b ys, (impl.sem R).rel b [] ys ↔ b = 0 ∧ ys = [])) ∧
    (∃ mem r, Execution u.slots mem r) ∧
    ∀ mem r, Entry (size u.slots) mem r → Execution u.slots mem r

theorem complete (h : Selected p d ctx s u) : Evidence p d ctx s u := by
  have valid := h.1.1
  refine ⟨h, ?_, ⟨fun _ => reserve_built valid.2.1, fun _ _ => rfl, ?_⟩, realized valid,
    fun _ _ => progress valid⟩
  · intro i hi
    exact ⟨fun _ => built _ _, fun _ _ => rfl, fun _ => allocation_iff _,
      arbitrary valid i hi⟩
  · intro R b ys
    change Sierra.nothing.rel b [] ys ↔ _
    simp [Sierra.nothing]

/-- A caller loading the actual certified words can execute the prefix
at any relocation with a fresh frame. -/
theorem loaded (h : Evidence p d ctx s u) (mem : Memory) (r : Registers)
    (fresh : r.ap = r.fp) (afterCode : r.pc+2 ≤ r.fp) (fits : r.fp+size u.slots < 2^64)
    (code : Loaded mem r.pc (s.image.slice (pcOfCert s.cert u.start) 2))
    (total : ∀ a, (mem a).isSome) : Execution u.slots mem r := by
  rw [(words h.1.1).1] at code
  exact h.2.2.2.2 mem r ⟨fresh, afterCode, fits, code, total⟩

end HairyCairoChecker.Math.Frame
