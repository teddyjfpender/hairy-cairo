import HairyCairoSpec.Refine.OwnershipCode
import HairyCairoSpec.Trust.Allocator

/-! # Write-site freshness

`HairyCairoSpec.Refine.OwnershipRun.realize` claims a run's first heap
accesses, so every claim of the realized ledger is fresh by construction.
That does not say that the stores of `into_box` or `array_append` are first
accesses. This file proves it at the write site: a step that executes the
`j`-th store of the libfunc's code is `HeapFirst` for the cell it stores.
Nothing here is defined in terms of `realize`.

* `block_fresh` is the general lemma. A straight block of assertions whose
  `j`-th instruction reads `[[p] + k]` at cell `P + j`, entered at step `k₀`
  of a trace, is `HeapFirst` at `P + j` and step `k₀ + j`, provided no step
  before `k₀` touched the cells `P + j` (the *entry* premise). Inside the
  block, earlier stores read other cells (`P + j'`, `j' < j`) and directly
  addressed cells, which `SegHyp` puts below the floor. The block's steps
  are assertions, so they have no opcode extension that reads memory outside
  `Accesses` (`Step.hide_of_avoids`).
* `AllocatorContract.intoBox_fresh`: the entry premise of `into_box` follows
  from the allocator contract alone. The `AllocConstantSize` hint at the
  first word of `into_box` makes an allocation at the entry step whose
  segment is exactly the box, and the contract's `fresh` clause says no
  earlier step touched it.
* `AllocatorContract.append_fresh`: the entry premise of `array_append`
  follows from the contract together with `AppendProvenance`, a statement
  of Sierra's linear use of arrays and of the pointer provenance of the end
  pointer. `AppendProvenance` is **not** proved here and is not part of the
  allocator contract. It says the end pointer lies in one allocated segment
  with room for the stores, and that since that allocation no step touched
  the segment at or beyond the end pointer. Until it is discharged for an
  artifact, array-ownership rows stay open.
  `AppendProvenance.not_of_read` is the negative control: it fails as soon
  as any earlier step read the cell the append stores.

What stays open:
* `blake2s` reads and writes memory through its opcode extension, which
  `Accesses` does not list. `block_fresh` needs every step of the block to
  be an assertion, and the `blake2s` allocation is not covered.
* That every step at a store's word was preceded by the step at the
  libfunc's first word (no jump into the middle of the block) is the
  control-flow invariant; these theorems quantify over steps at the entry.
-/

namespace HairyCairoSpec.Refine.Ownership

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

variable {m : Memory} {tr : Nat → Registers} {n : Nat} {Lay : Layout}

/-! ## Hiding cells a step does not read -/

theorem Memory.hide_eq {S : Nat → Bool} {m : Memory} {j : Nat} (h : S j = false) :
    m.hide S j = m j := by
  simp [Memory.hide, h]

/-- **A step that reads no hidden cell holds with them hidden**, when its
opcode extension reads no memory of its own. This is the converse of
`Step.avoids`; `blake2s` steps are excluded because their message and output
words are not in `Accesses`. -/
theorem Step.hide_of_avoids {S : Nat → Bool} {s t : Registers} (h : Step m s t)
    (ext : ∀ w i, m s.pc = some w → decode w.val = some i →
      i.opcodeExtension = .stone ∨ i.opcodeExtension = .qm31)
    (avoid : ∀ c, Accesses m s c → S c = false) : Step (m.hide S) s t := by
  cases h with
  | mk fetch dec hx dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts pc ap fp =>
    have e1 := avoid _ Accesses.fetch
    have e2 := avoid _ (Accesses.dst fetch dec dstAddr)
    have e3 := avoid _ (Accesses.op0 fetch dec op0Addr)
    have e4 := avoid _ (Accesses.op1 fetch dec op0Addr op0Val op1Addr)
    refine .mk (by rw [Memory.hide_eq e1]; exact fetch) dec ?_ dstAddr op0Addr
      (by rw [Memory.hide_eq e2]; exact dstVal) (by rw [Memory.hide_eq e3]; exact op0Val) op1Addr
      (by rw [Memory.hide_eq e4]; exact op1Val) resDef asserts pc ap fp
    rcases ext _ _ fetch dec with e | e <;> simp only [extensionHolds, e] at hx ⊢ <;>
      first | trivial | exact hx

/-- An assertion assembles without an opcode extension. -/
theorem Instr.ext_of_assert {ins : Instr} (h : ins.isAssert = true) :
    ins.repr.1.opcodeExtension = .stone := by
  rcases ins with ⟨b, inc⟩
  cases b <;> simp [Instr.isAssert] at h
  simp [Instr.repr, mkInstruction]

/-- The pointer operand of an instruction, as a step finds it: a cell holds the pointer, and its offset gives
the address. -/
theorem Step.pointer {s t : Registers} (h : Step m s t) {ins : Instr}
    (hl : Loaded m s.pc ins.words) (hv : ins.valid = true) {c : Nat}
    (hc : ins.throughCell m s = some c) : ∃ w i b y, m s.pc = some w ∧ decode w.val = some i ∧ i.op1Addr = .op0 ∧
      addr (s.base i.op0Register) i.off1.val = some b ∧ m b = some y ∧ addr y.val i.off2.val = some c := by
  cases ht : ins.through with
  | none => rw [Instr.throughCell_none ht] at hc; contradiction
  | some pk =>
    obtain ⟨p, k⟩ := pk
    cases h with
    | mk fetch dec hx dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts hpc hap hfp =>
      rename_i w i o dstA op0A op1A
      have hi := fetch_decode hl fetch dec
      subst hi
      obtain ⟨e, hreg, h1, h2, m1, m2⟩ := Instr.repr_through ht
      have ok := Instr.offsetOk_of_valid hv
      have ha := op0Addr
      rw [hreg, h1, Offset.val_ofInt (ok _ m1)] at ha
      have hr : p.read m s = some o.op0 := by simp [CellRef.read, CellRef.addr, ha, op0Val]
      rw [Instr.throughCell_some ht hr] at hc
      exact ⟨w, _, op0A, o.op0, fetch, dec, e, op0Addr, op0Val, by rw [h2, Offset.val_ofInt (ok _ m2)]; exact hc⟩

/-- **A step reads its instruction's pointer operand.** -/
theorem Step.accesses_through {s t : Registers} (h : Step m s t) {ins : Instr}
    (hl : Loaded m s.pc ins.words) (hv : ins.valid = true) {c : Nat}
    (hc : ins.throughCell m s = some c) : Accesses m s c := by
  obtain ⟨_, i, _, y, fetch, dec, e, cell, holds, there⟩ := Step.pointer h hl hv hc
  exact .op1 fetch dec cell holds (by simpa only [op1Address, op1AddressOf, e] using there)

/-! ## Straight blocks of assertions -/

theorem Instr.Sem.assert_next {ins : Instr} (h : ins.isAssert = true) {s s' : Registers}
    (hs : ins.Sem m s s') : s' = s.afterAssert ins := by
  rcases ins with ⟨b, inc⟩
  cases b <;> simp [Instr.isAssert] at h
  obtain ⟨_, hpc, hap, hfp⟩ := hs
  rcases s' with ⟨tp, ta, tf⟩
  simp only [Registers.afterAssert] at hpc hap hfp ⊢
  rw [hpc, hap, hfp]

theorem afterAsserts_append_one (s : Registers) (xs : List Instr) (x : Instr) :
    s.afterAsserts (xs ++ [x]) = (s.afterAsserts xs).afterAssert x := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append, Registers.afterAsserts, ih]

/-- **A trace through a block of assertions.** From the step that enters the
block, the states are the registers after each prefix of the block. -/
theorem block_states (tr_ok : Trace m n tr) {code : List Instr} {s : Registers}
    (hl : Loaded m s.pc (wordsOf code)) (hv : code.all Instr.valid = true)
    (ha : code.all Instr.isAssert = true) {k₀ : Nat} (h0 : tr k₀ = s) :
    ∀ j, j ≤ code.length → k₀ + j ≤ n → tr (k₀ + j) = s.afterAsserts (code.take j)
  | 0, _, _ => by simp [Registers.afterAsserts, h0]
  | j + 1, hj, hn => by
    have ih := block_states tr_ok hl hv ha h0 j (by omega) (by omega)
    have lt : j < code.length := by omega
    have pc : (tr (k₀ + j)).pc = s.pc + codeSize (code.take j) := by
      rw [ih, Registers.afterAsserts_pc]
    have sem := Instr.sem_of_step (valid_at hv j lt) (pc ▸ loaded_at hl j lt) (tr_ok (k₀ + j) (by omega))
    have next := Instr.Sem.assert_next (List.all_eq_true.mp ha _ (List.getElem_mem lt)) sem
    rw [show k₀ + (j + 1) = k₀ + j + 1 by omega, next, ih, List.take_add_one,
      List.getElem?_eq_getElem lt, Option.toList_some, afterAsserts_append_one]

/-- **Freshness inside a block.** If the `j`-th assertion of a block reads
`[[p] + k]` at cell `P + j`, every cell `P + j` lies at or above the floor,
and no step before the block's entry touched `P + j`, then the `j`-th
store is the first access of its cell: `HeapFirst` at step `k₀ + j`. -/
theorem block_fresh (tr_ok : Trace m n tr) (seg : SegHyp m tr n Lay) {code : List Instr}
    {s : Registers} (hl : Loaded m s.pc (wordsOf code)) (hv : code.all Instr.valid = true)
    (ha : code.all Instr.isAssert = true) {k₀ : Nat} (h0 : tr k₀ = s) {P : Nat}
    (lo : Lay.floor ≤ P)
    (cells : ∀ j (hj : j < code.length),
      code[j].throughCell m (s.afterAsserts (code.take j)) = some (P + j))
    {j : Nat} (entry : Untouched m (only (P + j)) tr k₀) (hj : j < code.length) (hn : k₀ + j < n) :
    HeapFirst m tr n Lay (P + j) (k₀ + j) := by
  have states := block_states tr_ok hl hv ha h0
  have at_j : ∀ j' (hj' : j' < code.length), k₀ + j' < n →
      Loaded m (tr (k₀ + j')).pc code[j'].words ∧ code[j'].valid = true ∧
        code[j'].throughCell m (tr (k₀ + j')) = some (P + j') ∧ code[j'].isAssert = true := by
    intro j' hj' hn'
    have e := states j' (by omega) (by omega)
    have pc : (tr (k₀ + j')).pc = s.pc + codeSize (code.take j') := by
      rw [e, Registers.afterAsserts_pc]
    exact ⟨pc ▸ loaded_at hl j' hj', valid_at hv j' hj', e ▸ cells j' hj',
      List.all_eq_true.mp ha _ (List.getElem_mem hj')⟩
  obtain ⟨lj, vj, cj, _⟩ := at_j j hj hn
  refine ⟨hn, by omega, Step.accesses_through (tr_ok _ hn) lj vj cj, fun i hi => ?_⟩
  by_cases before : i < k₀
  · exact entry i before
  · obtain ⟨j', rfl⟩ : ∃ j', i = k₀ + j' := ⟨i - k₀, by omega⟩
    have hj' : j' < code.length := by omega
    have hn' : k₀ + j' < n := by omega
    obtain ⟨l', v', c', a'⟩ := at_j j' hj' hn'
    refine Step.hide_of_avoids (tr_ok _ hn') (fun w ins hw hd => ?_) (fun c acc => ?_)
    · rw [fetch_decode l' hw hd]
      exact .inl (Instr.ext_of_assert a')
    · simp only [only, beq_eq_false_iff_ne, ne_eq]
      rintro rfl
      rcases Accesses.of_instr l' v' acc with d | e
      · have := seg.ordered.below (seg.direct_runner hn' d)
        omega
      · rw [c'] at e
        have := Option.some.inj e
        omega

/-! ## `into_box` -/

/-- The `j`-th store of a block of checks reads `[[p] + off]` at the cell
`p` points to at entry, offset by `off`. -/
theorem Checks.throughCell_emit {qs : Checks} {j : Nat} (hj : j < qs.length) {p : CellRef}
    {off : Int} (hr : qs[j].rhs = .doubleDeref p off) {s : Registers} {P : Felt}
    (hp : p.read m s = some P) :
    ((qs.emit 0)[j]'(by rwa [Checks.emit_length])).throughCell m
      (s.afterAsserts ((qs.emit 0).take j)) = addr P.val off := by
  rw [Checks.emit_getElem, Nat.zero_add]
  have hap : (s.afterAsserts ((qs.emit 0).take j)).ap = s.ap + Checks.incs (qs.take j) := by
    rw [Registers.afterAsserts_ap, Checks.emit_take, Checks.apIncs_emit]
  have hfp : (s.afterAsserts ((qs.emit 0).take j)).fp = s.fp := Registers.afterAsserts_fp _ _
  have ht := Check.emit_through qs[j] (Checks.incs (qs.take j))
  rw [hr] at ht
  simp only [ResOperand.through, Option.map_some] at ht
  have hr' : (p.shift (Checks.incs (qs.take j))).read m (s.afterAsserts ((qs.emit 0).take j)) =
      some P := by rw [CellRef.read_shift hap hfp, hp]
  exact Instr.throughCell_some ht hr'

theorem Checks.emit_asserts (qs : Checks) (d : Nat) : (qs.emit d).all Instr.isAssert = true := by
  induction qs generalizing d with
  | nil => rfl
  | cons q qs ih => simp [Checks.emit, Check.emit, Instr.isAssert, ih]

/-- **The code of a nonempty `into_box`.** One store per cell, all
assertions, the `j`-th reading `[[ap] + j]` in the entry registers. -/
theorem intoBox_code {nc : Nat} {r : RefExpr} {c : Compiled} (built : intoBoxImpl nc [r] = some c)
    (pos : 0 < nc) :
    c.code.length = nc ∧ c.code.all Instr.valid = true ∧ c.code.all Instr.isAssert = true ∧
      ∀ {s : Registers} {P : Felt}, (tmp 0).read m s = some P →
        ∀ j (hj : j < c.code.length),
          c.code[j].throughCell m (s.afterAsserts (c.code.take j)) = some (P.val + j) := by
  simp only [intoBoxImpl, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨cells, _, built⟩ := built
  split at built
  case isFalse => cases built
  rename_i hlen
  obtain ⟨code, valid⟩ := linear_code built
  cases cells with
  | nil => simp at hlen; omega
  | cons c0 cs =>
    have hb : boxChecks (c0 :: cs) = writeCells (tmp 0) 0 true (c0 :: cs) := rfl
    rw [hb] at code valid
    have len : c.code.length = nc := by
      rw [code, Checks.emit_length, writeCells_length, hlen]
    refine ⟨len, code ▸ valid, code ▸ Checks.emit_asserts _ 0, fun {s P} hp j hj => ?_⟩
    have hjq : j < (writeCells (tmp 0) 0 true (c0 :: cs)).length := by
      rw [writeCells_length, hlen, ← len]; exact hj
    have hr := writeCells_rhs (tmp 0) 0 true (c0 :: cs) j hjq
    have cell := Checks.throughCell_emit hjq hr hp
    rw [Nat.zero_add, addr_nat] at cell
    simp only [code]
    exact cell

/-- **`into_box` stores are fresh, from the allocator contract alone.** If
the step `k₀` is at the first word of a nonempty `into_box`, whose word
carries the artifact's `AllocConstantSize { size: nc, dst: [ap + 0] }` hint,
then the hint's pointer `P` is in `[ap]` at entry and every store `j` the
trace executes is the first access of cell `P + j`, under the layout derived
from the relocation. -/
theorem _root_.HairyCairoSpec.Trust.AllocatorContract.intoBox_fresh {R : Relocation} {base : Nat}
    {ws : List Int} {sites : List AllocSite} {makers : List Nat} {allocs : List Allocation}
    (hc : AllocatorContract R base ws sites makers m tr n allocs) (tr_ok : Trace m n tr)
    {nc : Nat} {r : RefExpr} {c : Compiled} (built : intoBoxImpl nc [r] = some c) (pos : 0 < nc)
    {off : Nat} (site : ⟨off, tmp 0, some nc⟩ ∈ sites) {k₀ : Nat} (hk : k₀ < n)
    (pc : (tr k₀).pc = base + off) (hl : Loaded m (tr k₀).pc (wordsOf c.code)) :
    ∃ P : Felt, (tmp 0).read m (tr k₀) = some P ∧
      ∀ j, j < nc → k₀ + j < n → HeapFirst m tr n (R.layout ws (tr 0).fp) (P.val + j) (k₀ + j) := by
  obtain ⟨len, hv, ha, cells⟩ := intoBox_code (m := m) built pos
  obtain ⟨a, ha', step, _, hp, hz⟩ := hc.complete k₀ hk _ site pc
  have stop := hz nc rfl
  cases e : (tmp 0).read m (tr k₀) with
  | none => rw [e] at hp; contradiction
  | some P =>
    rw [e] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    refine ⟨P, rfl, fun j hj hn => ?_⟩
    have ab := hc.above a ha'
    refine block_fresh tr_ok hc.seg hl hv ha rfl (by simp only [Relocation.layout]; omega)
      (fun j hj => cells e j hj) ?_ (by omega) hn
    refine (step ▸ hc.fresh a ha').mono fun x hx => ?_
    simp only [only, beq_iff_eq] at hx
    subst hx
    simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-! ## `array_append` -/

/-- **Linear use and provenance at an `array_append` entry** (an open
premise, not part of the allocator contract). At step `k₀`, whose `array_append`
stores `len` cells from address `e` (the end pointer plus its offset), there
is an allocation at or before `k₀` whose segment holds all `len` cells, and no
step since that allocation touched the segment at or beyond `e`.

In the Cairo VM the first part is pointer provenance: the end pointer is a
relocatable value in the array's own segment, and the segment grows to hold
every cell written through it. The second part is Sierra's linear use of
arrays: only the array's own appends write past its end, and each one moves
the end. Neither is derived here. -/
structure AppendProvenance (allocs : List Allocation) (m : Memory) (tr : Nat → Registers)
    (k₀ e len : Nat) : Prop where
  /-- The owning allocation, with room for the stores and an untouched tail. -/
  owner : ∃ a ∈ allocs, a.step ≤ k₀ ∧ (∀ j, j < len → a.seg.has (e + j) = true) ∧
    ∀ k, a.step ≤ k → k < k₀ → Step (m.hide fun c => a.seg.has c && decide (e ≤ c)) (tr k) (tr (k+1))

/-- **`array_append` stores are fresh, from the contract and
`AppendProvenance`.** If step `k₀` is at the first word of `array_append`,
whose end pointer `pe` (with offset `ke`) satisfies `AppendProvenance` for the
first `len` stores, each of those the trace executes is the first access of its
cell `pe + ke + j`. -/
theorem _root_.HairyCairoSpec.Trust.AllocatorContract.append_fresh {R : Relocation} {base : Nat}
    {ws : List Int} {sites : List AllocSite} {makers : List Nat} {allocs : List Allocation}
    (hc : AllocatorContract R base ws sites makers m tr n allocs) (tr_ok : Trace m n tr)
    {es ee : CellExpr} {elem : RefExpr} {c : Compiled} {ce : CellRef} {ke : Nat}
    (built : arrayAppendImpl [[es, ee], elem] = some c) (he : RefExpr.asBuffer [ee] = some (ce, ke))
    {k₀ : Nat} (hl : Loaded m (tr k₀).pc (wordsOf c.code)) {pe : Felt}
    (hp : ce.read m (tr k₀) = some pe)
    {len : Nat} (prov : AppendProvenance allocs m tr k₀ (pe.val + ke) len)
    {j : Nat} (hlen : j < len) (hj : j < c.code.length) (hn : k₀ + j < n) :
    HeapFirst m tr n (R.layout ws (tr 0).fp) (pe.val + (ke + j)) (k₀ + j) := by
  obtain ⟨hv, ha, ap0, thr⟩ := arrayAppendImpl_cells built he
  obtain ⟨a, mem, le, room, tail⟩ := prov.owner
  have cells : ∀ j (hj : j < c.code.length),
      c.code[j].throughCell m ((tr k₀).afterAsserts (c.code.take j)) = some (pe.val + ke + j) := by
    intro j hj
    have hap : ((tr k₀).afterAsserts (c.code.take j)).ap = (tr k₀).ap := by
      rw [Registers.afterAsserts_ap,
        apIncs_eq_zero (fun x hx => ap0 x (List.mem_of_mem_take hx)), Nat.add_zero]
    have hfp := Registers.afterAsserts_fp (tr k₀) (c.code.take j)
    have hr : ce.read m ((tr k₀).afterAsserts (c.code.take j)) = some pe := by
      rw [CellRef.read_congr hap hfp, hp]
    rw [Instr.throughCell_some (thr j hj) hr, addr_nat, Nat.add_assoc]
  have r0 := room 0 (by omega)
  have ab := hc.above a mem
  simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq, Nat.add_zero] at r0
  rw [← Nat.add_assoc]
  refine block_fresh tr_ok hc.seg hl hv ha rfl (by simp only [Relocation.layout]; omega) cells
    (fun i hi => ?_) hj hn
  have inseg := room j hlen
  by_cases early : i < a.step
  · refine (hc.fresh a mem i early).mono (Memory.hide_anti (fun x hx => ?_) m)
    simp only [only, beq_iff_eq] at hx
    subst hx; exact inseg
  · refine (tail i (by omega) hi).mono (Memory.hide_anti (fun x hx => ?_) m)
    simp only [only, beq_iff_eq] at hx
    subst hx
    simp [inseg]

/-- **Negative control.** `AppendProvenance` fails, under the contract,
as soon as any step before the append read the first cell it stores. -/
theorem AppendProvenance.not_of_read {R : Relocation} {base : Nat} {ws : List Int}
    {sites : List AllocSite} {makers : List Nat} {allocs : List Allocation}
    (hc : AllocatorContract R base ws sites makers m tr n allocs) {k₀ e len : Nat} (pos : 0 < len)
    {k : Nat} (lt : k < k₀) (acc : Accesses m (tr k) e) :
    ¬AppendProvenance allocs m tr k₀ e len := by
  rintro ⟨a, mem, _, room, tail⟩
  have inseg := room 0 pos
  rw [Nat.add_zero] at inseg
  by_cases early : k < a.step
  · exact hc.no_early mem inseg early acc
  · have := (tail k (by omega) lt).avoids acc
    simp [inseg] at this

end HairyCairoSpec.Refine.Ownership
