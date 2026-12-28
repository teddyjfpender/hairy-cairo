import HairyCairoChecker.SierraCasm.OwnershipWrite
import HairyCairoSpec.Refine.OwnershipAbstract

/-! # `array_append` freshness, from rights checked on the bytecode

`Write.program_write_fresh` leaves `array_append` open: its stores need the
right to write past the array's end. Here the checker computes that right for
each program and verifies it.

* `solve` proposes an `AbsState` for every offset: which cells hold the end of
  an array the run may still append to. It is a search and is not trusted.
* `rightsOk` decides that the proposal is an invariant of the control-flow
  table: no function entry and no return site of a `call` claims a right, and
  every edge of the table carries at least the rights its target claims.
* `appendsOk` decides that every store of every `array_append` is at the end of
  a right claimed at its own offset.
* `land` lists the edges a step can take between table entries, and
  `rights_trace` proves that the rights hold at every state of every run.
* `program_append_fresh`: for a program that passes `ownedOk`, in every run of the
  backend theorem and under the contracts `alloc.segments` and
  `alloc.provenance`, every step at any store of any `array_append` satisfies
  `AppendProvenance` and is the first access of the cell it stores. The step
  may be in any iteration, branch or call depth.

Exclusivity comes from the run's own instructions, through `Owned`. Neither
the declared Sierra types nor a producer's linearity claim is used.

What it does not accept: a function may be the root of a run, so a function
that appends to an array it receives needs ownership of its argument, which
  no contract states. A program with a `blake2s` instruction is refused too
(`noBlake`), because the abstract step does not model that opcode's memory. Rights are also not kept across a `call`, nor past a read
through a pointer the analysis cannot place, such as a range-check read. A
program with such an append fails `appendsOk` and its obligation stays open.
-/

namespace HairyCairoChecker.V1.Append

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Abstract HairyCairoSpec.Trust
open HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow HairyCairoChecker.V1.Write

/-! ## The invariant check -/

/-- The claimed rights, by offset. -/
abbrev Rights := Array AbsState

/-- The rights claimed at offset `o`. -/
def Rights.at (σ : Rights) (o : Nat) : AbsState := σ[o]?.getD []

/-- The edges of the entry at `o` carry the rights their targets claim. -/
def edgeOk (sites : List AllocSite) (σ : Rights) (o : Nat) (ins : Instr) : Bool :=
  let s := next sites o ins (σ.at o)
  match ins.body with
  | .assertEq .. | .qm31 .. | .blake .. | .addAp _ => covers s (σ.at (o + ins.size))
  | .jump (.imm v) _ => (target o v).all fun x => covers s (σ.at x)
  | .jnz (.imm v) _ => covers s (σ.at (o + ins.size)) && (target o v).all fun x => covers s (σ.at x)
  | .call (.imm v) _ =>
    (σ.at (o + ins.size)).isEmpty && (target o v).all fun x => (σ.at x).isEmpty
  | .ret => true
  | _ => false

/-- **The rights are an invariant of the table.** -/
def rightsOk (t : Table) (sites : List AllocSite) (entries : List Nat) (σ : Rights) : Bool :=
  entries.all (fun e => (σ.at e).isEmpty) && (List.range t.size).all fun o =>
    match t.at o with
    | some (ins, _) => edgeOk sites σ o ins
    | none => true

theorem rightsOk_edge {t : Table} {sites : List AllocSite} {entries : List Nat} {σ : Rights}
    (ok : rightsOk t sites entries σ = true) {o : Nat} {ins : Instr} {f : Option Footprint}
    (e : t.at o = some (ins, f)) : edgeOk sites σ o ins = true := by
  simp only [rightsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  simpa [e] using ok.2 o (Table.at_lt e)

/-- No return site of a `call` claims a right. -/
theorem rightsOk_retSite {t : Table} {sites : List AllocSite} {entries : List Nat} {σ : Rights}
    (ok : rightsOk t sites entries σ = true) {o : Nat} (h : t.retSite o = true) : σ.at o = [] := by
  obtain ⟨o', ins, f, e, ic, rfl⟩ := Table.retSite_call h
  have := rightsOk_edge ok e
  rcases ins with ⟨body, inc⟩
  cases body with
  | call tg rel =>
    cases tg with
    | deref _ => simp [edgeOk] at this
    | imm v =>
      simp only [edgeOk, Bool.and_eq_true, List.isEmpty_iff] at this
      exact this.1
  | _ => simp [isCall] at ic

/-! ## Edges -/

/-- The entry at `o` can hand control to `a` without returning. -/
def Edge (o : Nat) (ins : Instr) (a : Nat) : Prop :=
  match ins.body with
  | .assertEq .. | .qm31 .. | .blake .. | .addAp _ => a = o + ins.size
  | .jump (.imm v) _ | .call (.imm v) _ => target o v = some a
  | .jnz (.imm v) _ => a = o + ins.size ∨ target o v = some a
  | _ => False

/-- **Where a step lands.** A step onto an entry comes along an edge of the
entry it left, or is a return to the return site of a `call`. -/
theorem land {ws : List Int} {t : Table} {rets : Nat → Bool} {entries : List Nat}
    (ok : flowOk ws t rets entries = true) {m : Memory} {base : Nat} (hl : Loaded m base ws)
    (hb : base + ws.length < 2 ^ 64) {F₀ : Nat} {x y : Registers}
    (retPc : ∀ o, rets o = true → x.pc = base + o → x.fp ≠ F₀)
    (runtime : base + ws.length ≤ x.pc → Loaded m x.pc retInstr.words)
    (inv : Inv m base ws t F₀ x) (step : Step m x y) {a : Nat} (hy : y.pc = base + a) :
    (∃ o ins f, x.pc = base + o ∧ t.at o = some (ins, f) ∧ Edge o ins a) ∨ t.retSite a = true := by
  rcases inv.pc with ⟨o, pc, st⟩ | ⟨rt, cal⟩
  · obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp st
    obtain ⟨_, _, so⟩ := flowOk_entry ok e
    have along : ∀ {b}, y.pc = base + b → b = a := fun to => Nat.add_left_cancel (to.symm.trans hy)
    have edge (ed : Edge o ins a) : (∃ o ins f, x.pc = base + o ∧ t.at o = some (ins, f) ∧ Edge o ins a) ∨
        t.retSite a = true := .inl ⟨o, ins, f, pc, e, ed⟩
    cases (leaves ok hl hb e pc step).2 with
    | next falls to _ =>
      refine edge ?_
      rcases ins with ⟨body, _⟩
      cases body <;> first | exact (along to).symm | cases falls
    | jump hz to _ => exact edge (along to ▸ hz)
    | pass _ to _ => exact edge (.inl (along to).symm)
    | taken _ _ hz to _ => exact edge (.inr (along to ▸ hz))
    | call hz to => exact edge (along to ▸ hz)
    | ret sem => exact .inr ((inv.frame.callee (retPc o so pc)).lands sem hy)
  · exact .inr (cal.lands (Instr.sem_of_step (by decide) (runtime rt) step) hy)

/-! ## The rights hold along a run -/

/-- A checked edge delivers the rights its target claims. -/
theorem edge_holds {H : Heap} {k : Nat} {r : Registers} {σ : Rights} {o a : Nat} {ins : Instr}
    (ok : edgeOk H.sites σ o ins = true) (e : Edge o ins a)
    (h : Holds H k r (next H.sites o ins (σ.at o))) : Holds H k r (σ.at a) := by
  rcases ins with ⟨body, inc⟩
  cases body with
  | assertEq _ _ => exact h.covers (e ▸ ok)
  | qm31 _ _ _ _ => exact h.covers (e ▸ ok)
  | blake _ _ _ _ => exact h.covers (e ▸ ok)
  | addAp _ => exact h.covers (e ▸ ok)
  | ret => exact e.elim
  | jump tg _ =>
    cases tg with
    | deref _ => exact e.elim
    | imm v =>
      simp only [Edge] at e
      simp only [edgeOk, e, Option.all_some] at ok
      exact h.covers ok
  | jnz tg _ =>
    cases tg with
    | deref _ => exact e.elim
    | imm v =>
      simp only [edgeOk, Bool.and_eq_true] at ok
      rcases e with e | e
      · exact h.covers (e ▸ ok.1)
      · have := ok.2
        simp only [e, Option.all_some] at this
        exact h.covers this
  | call tg _ =>
    cases tg with
    | deref _ => exact e.elim
    | imm v =>
      simp only [Edge] at e
      simp only [edgeOk, e, Option.all_some, Bool.and_eq_true, List.isEmpty_iff] at ok
      exact ok.2 ▸ .nil

/-- **The rights hold at every state.** -/
theorem rights_trace {H : Heap} (v : H.Valid) {t : Table} {rets : Nat → Bool} {entries : List Nat}
    {σ : Rights} {ws : List Int}
    (flow : flowOk ws t rets entries = true)
    (ok : rightsOk t H.sites entries σ = true) (hl : Loaded H.mem H.base ws)
    (hb : H.base + ws.length < 2 ^ 64) {F₀ : Nat}
    (runtime : ∀ j, j < H.n → H.base + ws.length ≤ (H.tr j).pc →
      Loaded H.mem (H.tr j).pc retInstr.words)
    (inv : ∀ j, j ≤ H.n → Inv H.mem H.base ws t F₀ (H.tr j))
    (retPc : ∀ j, j < H.n → ∀ o, rets o = true → (H.tr j).pc = H.base + o → (H.tr j).fp ≠ F₀)
    (hap : ∀ j, j ≤ H.n → (H.tr j).ap < 2 ^ 64) {e : Nat} (he : e ∈ entries)
    (init : (H.tr 0).pc = H.base + e) :
    ∀ k, k ≤ H.n → ∀ a, (H.tr k).pc = H.base + a → t.start a = true → Holds H k (H.tr k) (σ.at a)
  | 0, _, a, pc, _ => by
    have : a = e := by omega
    subst this
    simp only [rightsOk, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at ok
    exact ok.1 a he ▸ .nil
  | k + 1, hk, a, pc, sa => by
    have hk' : k < H.n := by omega
    rcases land flow hl hb (retPc k hk') (runtime k hk') (inv k (by omega)) (v.trace k hk') pc with
      ⟨o, ins, f, po, eo, ed⟩ | rs
    · have ih := rights_trace v flow ok hl hb runtime inv retPc hap he init k (by omega) o po
        (Table.start_iff.mpr ⟨_, eo⟩)
      obtain ⟨sl, hv, _⟩ := flowOk_entry flow eo
      have ex : Executes H.mem H.tr H.n k ins := ⟨hk', po ▸ loaded_slice hl sl, hv⟩
      exact edge_holds (rightsOk_edge ok eo) ed (ih.instr v ex po (hap k (by omega)))
    · exact rightsOk_retSite ok rs ▸ .nil

/-! ## The search -/

/-- The rights both states hold, in order. Untrusted. -/
def meet : AbsState → AbsState → AbsState
  | [], _ => []
  | t :: ts, s =>
    match pick t s with
    | some (i, rest) => i :: meet ts rest
    | none => meet ts s
where
  /-- The first right of the state that shares a cell with `t`. -/
  pick (t : AbsToken) : AbsState → Option (AbsToken × AbsState)
    | [] => none
    | u :: us =>
      let i := t.filter fun e => u.contains e
      if i.isEmpty then pick t us else some (i, us)

/-- What each successor of the entry at `o` receives. Untrusted. -/
def send (sites : List AllocSite) (o : Nat) (ins : Instr) (s : AbsState) : List (Nat × AbsState) :=
  let s := next sites o ins s
  let far := fun v => (target o v).toList.map (·, s)
  match ins.body with
  | .jump (.imm v) _ => far v
  | .jnz (.imm v) _ => (o + ins.size, s) :: far v
  | .call .. => [(o + ins.size, [])]
  | .ret => []
  | _ => [(o + ins.size, s)]

/-- Propose rights by a worklist from the entries. Untrusted: `rightsOk`
checks the result. The fuel only bounds the search. -/
def solve (t : Table) (sites : List AllocSite) (entries : List Nat) : Rights := Id.run do
  let mut found : Array (Option AbsState) := Array.replicate t.size none
  let mut work := entries
  for e in entries do found := found.setIfInBounds e (some [])
  let mut fuel := 200 * t.size + entries.length
  while fuel > 0 do
    fuel := fuel - 1
    let o :: rest := work | break
    work := rest
    if let (some (ins, _), some s) := (t.at o, (found[o]?).join) then
      for (a, s') in send sites o ins s do
        if t.start a then
          match (found[a]?).join with
          | none =>
            found := found.setIfInBounds a (some s')
            work := a :: work
          | some old =>
            unless covers s' old do
              found := found.setIfInBounds a (some (meet old s'))
              work := a :: work
  return found.map (·.getD [])

/-! ## The checks of a program -/

/-- The instruction at `o` is `ins`, a store at the end of a right claimed there. -/
def storeOk (t : Table) (σ : Rights) (o : Nat) (ins : Instr) : Bool :=
  (t.at o).any (fun e => e.1 == ins) && ins.isAssert &&
    match ins.through with
    | some (b, off) => (σ.at o).any (atEnd b off)
    | none => false

/-- Every store of every `array_append` is at the end of a claimed right. -/
def appendsOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (σ : Rights) : Bool :=
  (List.range p.stmts.size).all fun i =>
    match instAt p c cert md i with
    | some (.arrayAppend, _, _) =>
      match compAt p c cert md envs i with
      | some comp => (List.range comp.code.length).all fun j =>
          comp.code[j]?.any fun ins =>
            storeOk (table p c cert md envs) σ (posOf (pcOfCert cert i) comp.code j) ins
      | none => false
    | _ => true

/-- **The append check of a program**, for the artifact's sites and given rights. -/
def ownedOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (sites : List AllocSite) (σ : Rights) : Bool :=
  verifyWrite p c cert md envs sites && noBlake (table p c cert md envs) &&
    rightsOk (table p c cert md envs) sites (entriesOf cert) σ && appendsOk p c cert md envs σ

/-- The receipt's verdict, with the rights `solve` proposes. -/
def appendOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  match Alloc.allocSites c with
  | some sites =>
    ownedOk p c cert md envs sites (solve (table p c cert md envs) sites (entriesOf cert))
  | none => false

/-- The `array_append` statements, whose obligation `program_append_fresh` covers. -/
def appendStatements (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : List Nat :=
  (List.range p.stmts.size).filter fun i =>
    match instAt p c cert md i with
    | some (.arrayAppend, _, _) => true
    | _ => false

/-! ## Freshness of every append -/

theorem noBlake_ext {t : Table} (h : noBlake t = true) {o : Nat} {ins : Instr}
    {f : Option Footprint} (e : t.at o = some (ins, f)) :
    ins.repr.1.opcodeExtension = .stone ∨ ins.repr.1.opcodeExtension = .qm31 := by
  have := List.all_eq_true.mp h o (List.mem_range.mpr (Table.at_lt e))
  simp only [e] at this
  rcases ins with ⟨b, inc⟩
  cases b <;> simp [isBlake] at this <;> simp [Instr.repr, mkInstruction]

/-- What `ownedOk` proves of the appends of a run under both contracts. -/
def AppendFresh (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (R : Relocation) (allocs : List Allocation) (m : Memory) (base : Nat) (tr : Nat → Registers)
    (N : Nat) : Prop :=
  ∀ i as brs comp, i < p.stmts.size → instAt p c cert md i = some (.arrayAppend, as, brs) →
    compAt p c cert md envs i = some comp →
    ∀ j (hj : j < comp.code.length), ∀ k, k < N →
      (tr k).pc = base + posOf (pcOfCert cert i) comp.code j →
      ∃ cell, comp.code[j].throughCell m (tr k) = some cell ∧
        AppendProvenance allocs m tr k cell 1 ∧
        HeapFirst m tr N (R.layout c.bytecode.toList (tr 0).fp) cell k

/-- `ownedOk` proves `AppendFresh` for every live trace. -/
theorem append_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {sites : List AllocSite} {σ : Rights} (ok : ownedOk p c cert md envs sites σ = true)
    {m : Memory} {base : Nat} {tr : Nat → Registers} {N : Nat}
    (live : LiveTrace p c cert md envs (innerAt p c cert md envs) m base tr N) {R : Relocation}
    {makers : List Nat} {allocs : List Allocation}
    (hc : AllocatorContract R base c.bytecode.toList sites makers m tr N allocs)
    (hs : SegmentProvenance base sites m tr N allocs) :
    AppendFresh p c cert md envs R allocs m base tr N := by
  simp only [ownedOk, verifyWrite, verifyFlow, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ctl, _⟩, _⟩, _⟩, _⟩, _⟩, nb⟩, rights⟩, apps⟩ := ok
  have flow := controlOk_flow ctl
  obtain ⟨e, emem, epc⟩ := live.entry
  intro i as brs comp hi inst hcomp j hj k hk pc
  let H : Heap := ⟨R, base, c.bytecode.toList, sites, makers, m, tr, N, allocs⟩
  have v : H.Valid := by
    refine ⟨live.trace, hc, hs, fun k hk w ins hw hd => ?_⟩
    rcases (live.inv k (Nat.le_of_lt hk)).pc with ⟨o, po, st⟩ | ⟨rtk, _⟩
    · obtain ⟨⟨ins', f'⟩, eo⟩ := Table.start_iff.mp st
      have hl' : Loaded m (tr k).pc ins'.words := po ▸ loaded_slice live.code (flowOk_entry flow eo).1
      rw [fetch_decode hl' hw hd]
      exact noBlake_ext nb eo
    · rw [fetch_decode (live.runtime k hk rtk) hw hd]
      exact .inl (by decide)
  have row := List.all_eq_true.mp apps i (List.mem_range.mpr hi)
  simp only [inst, hcomp, List.all_eq_true, List.mem_range] at row
  have row := row j hj
  simp only [List.getElem?_eq_getElem hj, Option.any_some, storeOk, Bool.and_eq_true] at row
  obtain ⟨⟨here, asrt⟩, held⟩ := row
  cases eo : (table p c cert md envs).at (posOf (pcOfCert cert i) comp.code j) with
  | none => simp [eo] at here
  | some e' =>
    obtain ⟨ins', f'⟩ := e'
    simp only [eo, Option.any_some, beq_iff_eq] at here
    subst here
    obtain ⟨sl, hv, _⟩ := flowOk_entry flow eo
    have ex : Executes m tr N k comp.code[j] := ⟨hk, pc ▸ loaded_slice live.code sl, hv⟩
    have hold := rights_trace (H := H) v flow rights live.code live.bound live.runtime live.inv
      live.rets live.ap emem epc k (Nat.le_of_lt hk) _ pc (Table.start_iff.mpr ⟨_, eo⟩)
    split at held
    · next b off thr => exact hold.store v ex asrt thr held
    · contradiction

/-- **Append freshness.** For a program that passes `ownedOk` with the
artifact's sites, in every run of the backend theorem, under `AllocatorContract`
and `SegmentProvenance`: every step at the `j`-th store of any `array_append`
stores one cell, the store satisfies `AppendProvenance`, and it is the first
access of that cell under the layout derived from the relocation. -/
theorem program_append_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {sites : List AllocSite} {σ : Rights} (ok : ownedOk p c cert md r.envs sites σ = true)
    {f : SFunc} {args : List Sierra.Value} {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      ∀ R makers allocs, AllocatorContract R base c.bytecode.toList sites makers m tr N allocs →
        SegmentProvenance base sites m tr N allocs →
        AppendFresh p c cert md r.envs R allocs m base tr N := by
  have ctl := ok
  simp only [ownedOk, verifyWrite, verifyFlow, Bool.and_eq_true] at ctl
  obtain ⟨N, tr, h0, hn, live⟩ := live_trace ctl.1.1.1.1.1.1.1.1 run
  exact ⟨N, tr, h0, hn, live.trace, fun _ _ _ hc hs => append_fresh ok live hc hs⟩

end HairyCairoChecker.V1.Append
