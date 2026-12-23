import HairyCairoSpec.Refine.OwnershipShape

/-! # `array_new` and `array_append` move tokens

The two operations that create and advance an append right, proved from the
code the registry emits for them.

* `refWords`: the words a reference expression denotes in a state. A word
  read from a cell, or from a cell plus an immediate, has the provenance of
  that cell.
* `NewSite.owned`: a step at an `AllocSegment` hint whose instruction is
  `array_new`'s `ap += 1` leaves, in the output reference `[ap-1], [ap-1]`, an
  empty array carrying a new token.
* `AppendSite`: a step at the code of `arrayAppendImpl`, with the array and
  the element in its argument references.
* `AppendSite.provenance`: if the array's token is owned at that step, the
  stores the run executes satisfy `AppendProvenance`;
  `AppendSite.fresh` draws the conclusion of `append_fresh`, that each store
  is the first access of its cell.
* `AppendSite.owned`: after the block, the output reference is the array
  with one more element, carrying the token moved to the new end and the
  element's tokens. The stored cells hold the element's words with their
  provenance, so arrays inside the element keep their rights.
-/

namespace HairyCairoSpec.Refine.Ownership.Composed

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

/-! ## The words of a reference -/

/-- The allocations the value of `e` is derived from, as shown by the cell it
is read from. -/
def exprOwner (H : Heap) (s : Registers) : CellExpr → Nat → Prop
  | .deref c, i | .binOp .add c (.imm _), i => ∃ p, c.addr s = some p ∧ H.Derives i p
  | .doubleDeref c k, i => ∃ y p, c.read H.mem s = some y ∧ addr y.val k = some p ∧ H.Derives i p
  | _, _ => False

/-- The word `e` denotes at `s`. -/
def exprWord (H : Heap) (s : Registers) (e : CellExpr) : Word :=
  ⟨(e.eval H.mem s).getD 0, exprOwner H s e⟩

/-- The words of a reference. -/
def refWords (H : Heap) (s : Registers) (r : RefExpr) : List Word := r.map (exprWord H s)

variable {H : Heap} {k : Nat} {s : Registers}

theorem asBuffer_word {e : CellExpr} {c : CellRef} {b : Nat} (h : RefExpr.asBuffer [e] = some (c, b))
    {y : Felt} (hy : c.read H.mem s = some y) :
    (exprWord H s e).val = y + Felt.ofInt b ∧
      ∀ i, exprOwner H s e i → ∃ p, c.addr s = some p ∧ H.Derives i p := by
  unfold RefExpr.asBuffer at h
  split at h
  · rename_i c' heq
    cases heq; cases h
    have z : Felt.ofInt (0 : Int) = 0 := by decide
    exact ⟨by simp [exprWord, CellExpr.eval, hy, z], fun i o => o⟩
  · rename_i c' k' heq
    cases heq
    split at h
    · rename_i pos
      cases h
      exact ⟨by simp [exprWord, CellExpr.eval, DerefOrImm.eval, hy, Int.toNat_of_nonneg pos],
        fun i o => o⟩
    · cases h
  · cases h

theorem bufExpr_word {c : CellRef} {b : Nat} {y : Felt} (hy : c.read H.mem s = some y) :
    (exprWord H s (bufExpr c b)).val = y + Felt.ofInt b ∧
      ∀ i p, c.addr s = some p → H.Derives i p → exprOwner H s (bufExpr c b) i := by
  refine ⟨by simp [exprWord, bufExpr_eval hy], fun i p hp d => ?_⟩
  unfold bufExpr
  split <;> exact ⟨p, hp, d⟩

theorem Felt.val_add_ofInt {y : Felt} {b : Nat} (h : y.val + b < PRIME) :
    (y + Felt.ofInt b).val = y.val + b := by
  rw [Felt.ofInt_natCast, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## `array_new` -/

/-- Step `k` executes `array_new`'s `ap += 1` at an `AllocSegment { dst: [ap + 0] }`
hint. -/
structure NewSite (H : Heap) (k : Nat) : Prop where
  /-- In the run. -/
  lt : k < H.n
  /-- The hint. -/
  hint : ∃ site ∈ H.sites, site.size = none ∧ site.dst = ⟨.ap, 0⟩ ∧ (H.tr k).pc = H.base + site.pc
  /-- The code. -/
  loaded : Loaded H.mem (H.tr k).pc (wordsOf [arrayNewInstr])
  /-- `ap` is a real address. -/
  apBound : (H.tr k).ap < 2 ^ 64

/-- The output reference of `array_new`. -/
def newOut : RefExpr := [.deref ⟨.ap, -1⟩, .deref ⟨.ap, -1⟩]

/-- **`array_new` establishes ownership.** -/
theorem NewSite.owned (v : H.Valid) (new : NewSite H k) {ts : List Token} (h : Owned H k ts) (t : Shape) :
    ∃ tok, Has H (k + 1) (.array t) true (refWords H (H.tr (k + 1)) newOut) [tok] ∧
      Owned H (k + 1) (tok :: ts) := by
  obtain ⟨site, mem, opens, dst, pc⟩ := new.hint
  have load := (loaded_cons.mp new.loaded).1
  have valid : arrayNewInstr.valid = true := by decide
  have stack : ∀ c, Accesses H.mem (H.tr k) c → c < H.floor := by
    intro c acc
    rcases Accesses.of_instr load valid acc with d | e
    · exact v.contract.seg.ordered.below (v.contract.seg.direct_runner new.lt d)
    · rw [Instr.throughCell_none (by decide)] at e; contradiction
  obtain ⟨i, d, P, hd, hP, der, own⟩ := h.mint v new.lt mem opens pc stack
  obtain ⟨x, hx, _, hap, _⟩ := Instr.sem_of_step valid load (v.trace k new.lt)
  simp only [ResOperand.eval, Option.some.injEq] at hx
  subst hx
  rw [apAdd_small (by have := new.apBound; omega) (by omega) (by omega)] at hap
  have ed : d = (H.tr k).ap := by
    rw [dst] at hd
    simp only [CellRef.addr, Registers.base] at hd
    rw [addr_eq (by omega)] at hd
    simp at hd; omega
  subst ed
  have ha : CellRef.addr (H.tr (k + 1)) ⟨.ap, -1⟩ = some (H.tr k).ap := by
    simp only [CellRef.addr, Registers.base]
    rw [addr_eq (by omega)]
    simp at hap ⊢; omega
  have w : exprWord H (H.tr (k + 1)) (.deref ⟨.ap, -1⟩) =
      ⟨P, exprOwner H (H.tr (k + 1)) (.deref ⟨.ap, -1⟩)⟩ := by
    simp [exprWord, CellExpr.eval, CellRef.read, ha, hP]
  refine ⟨⟨i, P.val⟩, ⟨_, _, 0, fun _ => [], rfl, by simp, fun c a b => ?_,
    fun _ hj => absurd hj (Nat.not_lt_zero _), i, ⟨_, ha, der⟩, ?_⟩, own⟩
  · exact absurd b (Nat.not_lt.mpr a)
  · rw [w]; rfl

/-! ## `array_append` -/

/-- Step `k` is at the code `c` of `array_append`, whose argument references
hold the array `arr` and the element `elem`. The end pointer is `[ce] + ke`,
and `[ce]` holds `pe`. -/
structure AppendSite (H : Heap) (k : Nat) (arr elem : List Word) (es ee : CellExpr) (er : RefExpr)
    (c : Compiled) (ce : CellRef) (ke : Nat) (pe : Felt) : Prop where
  /-- The registry built the code. -/
  built : arrayAppendImpl [[es, ee], er] = some c
  /-- The end pointer's cell and offset. -/
  buffer : RefExpr.asBuffer [ee] = some (ce, ke)
  /-- The code is at `pc`. -/
  loaded : Loaded H.mem (H.tr k).pc (wordsOf c.code)
  /-- The end pointer's cell. -/
  pointer : ce.read H.mem (H.tr k) = some pe
  /-- The array argument. -/
  array : Les arr (refWords H (H.tr k) [es, ee])
  /-- The element argument. -/
  element : Les elem (refWords H (H.tr k) er)

namespace AppendSite

variable {arr elem : List Word} {es ee : CellExpr} {er : RefExpr} {c : Compiled} {ce : CellRef}
  {ke : Nat} {pe : Felt} {t : Shape} {ta te R : List Token}

/-- The array's token, and the stores through its end pointer. -/
theorem stores (a : AppendSite H k arr elem es ee er c ce ke pe)
    (h : Has H k (.array t) true arr ta) : ∃ s e i T, arr = [s, e] ∧ ta = ⟨i, e.val.val⟩ :: T ∧
      e.val = pe + Felt.ofInt ke ∧ Stores H k i (pe.val + ke) c.code := by
  obtain ⟨s, e, cnt, of, rfl, _, _, _, i, own, rfl⟩ := h
  have ha := a.array
  cases ha with
  | cons _ g => cases g with
    | cons le g =>
      obtain ⟨val, owner⟩ := asBuffer_word a.buffer a.pointer
      obtain ⟨p, hp, d⟩ := owner i (le.2 i own)
      obtain ⟨hv, ha, ap0, thr⟩ := arrayAppendImpl_cells a.built a.buffer
      have same : ∀ j, ((H.tr k).afterAsserts (c.code.take j)).ap = (H.tr k).ap ∧
          ((H.tr k).afterAsserts (c.code.take j)).fp = (H.tr k).fp := fun j =>
        ⟨by rw [Registers.afterAsserts_ap,
            apIncs_eq_zero (fun x hx => ap0 x (List.mem_of_mem_take hx)), Nat.add_zero],
          Registers.afterAsserts_fp _ _⟩
      refine ⟨s, e, i, _, rfl, rfl, le.1.symm.trans val, a.loaded, hv, ha, fun j hj => ?_,
        fun j hj => ⟨ce, _, p, thr j hj, ?_, d⟩⟩
      · have hr : ce.read H.mem ((H.tr k).afterAsserts (c.code.take j)) = some pe := by
          rw [CellRef.read_congr (same j).1 (same j).2, a.pointer]
        rw [Instr.throughCell_some (thr j hj) hr, addr_nat, Nat.add_assoc]
      · rw [← hp]
        simp only [CellRef.addr, Registers.base]
        cases ce.register <;> simp [(same j).1, (same j).2]

/-- A cell of an allocation is a valid pointer, so the end pointer of an
executed store does not wrap. -/
theorem no_wrap (v : H.Valid) {i : Nat} (hi : i < H.allocs.length)
    (s : Stores H k i (pe.val + ke) c.code) {j : Nat} (hj : j < c.code.length) (hn : k + j < H.n) :
    pe.val + ke + j < 2 ^ 64 := by
  have := s.room v hj hn hi
  simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at this
  have := v.contract.below _ (List.getElem_mem hi)
  omega

/-- **Ownership discharges append provenance.** If the token of the array at
an `array_append` is owned, the first `len` stores, when the run executes
them, write cells of the array's own allocation that no step since it was made
has read. -/
theorem provenance (v : H.Valid) (a : AppendSite H k arr elem es ee er c ce ke pe)
    (h : Has H k (.array t) true arr ta) (own : Owned H k (ta ++ R)) {len : Nat} (pos : 0 < len)
    (hlen : len ≤ c.code.length) (hn : k + len ≤ H.n) :
    AppendProvenance H.allocs H.mem H.tr k (pe.val + ke) len := by
  obtain ⟨s, e, i, T, rfl, rfl, val, st⟩ := a.stores h
  obtain ⟨hi, _⟩ := own.live _ List.mem_cons_self
  have nw := no_wrap v hi st (j := 0) (by omega) (by omega)
  have ev : e.val.val = pe.val + ke := by
    rw [val]; exact Felt.val_add_ofInt (by simp only [PRIME]; omega)
  rw [List.cons_append, ev] at own
  exact own.provenance v st hlen hn

/-- **Every store of an owned array's append is the first access of its cell.** -/
theorem fresh (v : H.Valid) (a : AppendSite H k arr elem es ee er c ce ke pe)
    (h : Has H k (.array t) true arr ta) (own : Owned H k (ta ++ R)) {j : Nat}
    (hj : j < c.code.length) (hn : k + j < H.n) :
    HeapFirst H.mem H.tr H.n H.layout (pe.val + (ke + j)) (k + j) :=
  v.contract.append_fresh v.trace a.built a.buffer a.loaded a.pointer
    (a.provenance v h own (len := j + 1) (by omega) hj (by omega)) (Nat.lt_succ_self j) hj hn

/-- The code and the output reference. -/
theorem shape (a : AppendSite H k arr elem es ee er c ce ke pe) :
    ∃ cs ks cells, RefExpr.asBuffer [es] = some (cs, ks) ∧ er.derefCells = some cells ∧
      c.code = arrayAppendCode ce ke cells ∧
      c.branches = [⟨.fallthrough, 0, cells.length, [[bufExpr cs ks, bufExpr ce (ke + cells.length)]]⟩] := by
  have h := a.built
  simp only [arrayAppendImpl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cs, ks⟩, hs, ⟨ce', ke'⟩, he', cells, hc, h⟩ := h
  rw [a.buffer] at he'
  cases he'
  split at h
  · cases h; exact ⟨cs, ks, cells, hs, hc, rfl, rfl⟩
  · cases h

theorem derefCells_eq : ∀ {r : RefExpr} {cells : List CellRef}, r.derefCells = some cells →
    r = cells.map CellExpr.deref
  | [], cells, h => by simp [RefExpr.derefCells] at h; subst h; rfl
  | e :: r, cells, h => by
    simp only [RefExpr.derefCells, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    split at hc
    · cases hc
      rw [List.map_cons, ← derefCells_eq (r := r) hcs]
    · cases hc

/-- The stored cells hold the element, with its provenance. -/
theorem stored (v : H.Valid) (a : AppendSite H k arr elem es ee er c ce ke pe) {i : Nat}
    (s : Stores H k i (pe.val + ke) c.code) (hn : k + c.code.length ≤ H.n) :
    Les elem (heapWords H (pe.val + ke) c.code.length) := by
  obtain ⟨cs, ks, cells, _, hc, code, _⟩ := a.shape
  have er_eq := derefCells_eq hc
  obtain ⟨_, _, ap0, _⟩ := arrayAppendImpl_cells a.built a.buffer
  have len : c.code.length = cells.length := by rw [code, arrayAppendCode_length]
  have el := a.element
  rw [er_eq] at el
  have trans : ∀ {x y z : List Word}, Les x y → Les y z → Les x z := by
    intro x y z h g
    induction h generalizing z with
    | nil => exact g
    | cons w _ ih => cases g with
      | cons w' g => exact .cons ⟨w'.1.trans w.1, fun i o => w'.2 i (w.2 i o)⟩ (ih g)
  refine trans el (.of_getElem (by simp [heapWords_length, refWords, len]) fun j hj hj' => ?_)
  have hj : j < c.code.length := by simpa [heapWords_length] using hj'
  have hjc : j < cells.length := by omega
  obtain ⟨ex, st, cell⟩ := s.step v hj (by omega)
  have ins : c.code[j] = ⟨.assertEq cells[j] (.doubleDeref ce ((ke + j : Nat) : Int)), false⟩ := by
    simp [code, arrayAppendCode]
  have hap : (H.tr (k + j)).ap = (H.tr k).ap := by
    rw [st, Registers.afterAsserts_ap, apIncs_eq_zero (fun x hx => ap0 x (List.mem_of_mem_take hx)),
      Nat.add_zero]
  have hfp : (H.tr (k + j)).fp = (H.tr k).fp := by rw [st, Registers.afterAsserts_fp]
  have same : cells[j].addr (H.tr (k + j)) = cells[j].addr (H.tr k) := by
    simp only [CellRef.addr, Registers.base]
    cases cells[j].register <;> simp [hap, hfp]
  have sem := Instr.sem_of_step ex.2.2 ex.2.1 (v.trace _ (by omega))
  have cp : c.code[j].copies H.mem (H.tr (k + j)) =
      (cells[j].addr (H.tr (k + j))).bind fun x => some (x, pe.val + ke + j) := by
    have cell' := cell
    rw [ins] at cell' ⊢
    simp only [Instr.copies, cell']
    rfl
  rw [ins] at sem cell
  obtain ⟨⟨x, hx, hv⟩, _⟩ := sem
  have hr : ce.read H.mem (H.tr (k + j)) = some pe := by rw [CellRef.read_congr hap hfp, a.pointer]
  have hm : H.mem (pe.val + ke + j) = some x := by
    simp only [ResOperand.eval, hr, Option.bind_some, addr_nat, ← Nat.add_assoc] at hv
    exact hv
  simp only [refWords, heapWords, List.getElem_map, List.getElem_range', Nat.one_mul]
  refine ⟨?_, fun i' o => ?_⟩
  · have : cells[j].read H.mem (H.tr k) = some x := by rw [← CellRef.read_congr hap hfp, hx]
    simp [heapWord, exprWord, CellExpr.eval, hm, this]
  · obtain ⟨p, hp, d⟩ := o
    rw [same, hp] at cp
    exact .store ex cp d

theorem tokensOf_snoc (cnt : Nat) (of : Nat → List Token) (te : List Token) :
    tokensOf (cnt + 1) (fun j => if j < cnt then of j else te) = tokensOf cnt of ++ te := by
  simp only [tokensOf, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.lt_irrefl, ite_false]
  congr 1
  simp only [List.flatMap_def]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  simp [List.mem_range.mp hj]

/-- **`array_append` advances ownership.** After the block, the output
reference holds the array with the element at its end. It carries the array's
token moved past the new element, and the element's own tokens. -/
theorem owned (v : H.Valid) (a : AppendSite H k arr elem es ee er c ce ke pe)
    (h : Has H k (.array t) true arr ta) (g : Has H k t true elem te) (own : Owned H k (ta ++ te ++ R))
    (hn : k + c.code.length ≤ H.n) {br : BranchImpl} (hb : br ∈ c.branches) {out : RefExpr}
    (ho : out ∈ br.outs) : ∃ ts, Has H (k + c.code.length) (.array t) true
        (refWords H (H.tr (k + c.code.length)) out) ts ∧ Owned H (k + c.code.length) (ts ++ R) := by
  obtain ⟨s, e, i, T, rfl, rfl, val, st⟩ := a.stores h
  obtain ⟨cs, ks, cells, hs, hc, code, brs⟩ := a.shape
  rw [brs, List.mem_singleton] at hb
  subst hb
  rw [List.mem_singleton] at ho
  subst ho
  obtain ⟨_, _, ap0, _⟩ := arrayAppendImpl_cells a.built a.buffer
  have len : c.code.length = cells.length := by rw [code, arrayAppendCode_length]
  have size : c.code.length = t.size := by
    rw [← g.length, len, ← a.element.length, derefCells_eq hc]
    simp [refWords]
  obtain ⟨hi, _⟩ := own.live _ List.mem_cons_self
  have fin := block_states v.trace st.loaded st.valid st.asserts rfl c.code.length (Nat.le_refl _) hn
  rw [List.take_length] at fin
  have hap : (H.tr (k + c.code.length)).ap = (H.tr k).ap := by
    rw [fin, Registers.afterAsserts_ap, apIncs_eq_zero ap0, Nat.add_zero]
  have hfp : (H.tr (k + c.code.length)).fp = (H.tr k).fp := by rw [fin, Registers.afterAsserts_fp]
  -- The new end pointer.
  have pr : ce.read H.mem (H.tr (k + c.code.length)) = some pe := by
    rw [CellRef.read_congr hap hfp, a.pointer]
  have ends : e.val.val + c.code.length = (pe + Felt.ofInt ((ke + cells.length : Nat) : Int)).val ∧
      (0 < c.code.length → e.val.val = pe.val + ke) := by
    by_cases z : c.code.length = 0
    · rw [← len, z, val]; exact ⟨rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
    · have nw := no_wrap v hi st (j := c.code.length - 1) (by omega) (by omega)
      have ev : e.val.val = pe.val + ke := by
        rw [val]; exact Felt.val_add_ofInt (by simp only [PRIME]; omega)
      refine ⟨?_, fun _ => ev⟩
      rw [ev, ← len, Felt.val_add_ofInt (by simp only [PRIME]; omega)]
      omega
  obtain ⟨endv, endo⟩ := bufExpr_word (b := ke + cells.length) pr
  -- The start pointer is unchanged.
  obtain ⟨s₀, e₀, cnt, of, eq, e2, read, el, i₀, own₀, teq⟩ := h
  cases eq
  cases teq
  have ha := a.array
  cases ha with
  | cons ls g' => cases g' with
    | cons le _ =>
      have startv : (exprWord H (H.tr (k + c.code.length)) (bufExpr cs ks)).val = s.val := by
        rw [← ls.1]
        have : CellExpr.eval H.mem (H.tr (k + c.code.length)) (bufExpr cs ks) =
            CellExpr.eval H.mem (H.tr k) es := by
          rw [CellExpr.eval_congr hap hfp]
          unfold RefExpr.asBuffer at hs
          split at hs
          · rename_i heq; cases heq; cases hs; rfl
          · rename_i k' heq
            cases heq
            split at hs
            · rename_i pos
              cases hs
              unfold bufExpr
              split
              · rename_i z
                have : k' = 0 := by omega
                subst this
                have z : Felt.ofInt (0 : Int) = 0 := by decide
                simp only [CellExpr.eval, DerefOrImm.eval, z]
                cases cs.read H.mem (H.tr k) <;> simp
              · rw [Int.toNat_of_nonneg pos]
            · cases hs
          · cases hs
        simp only [exprWord, this]
      obtain ⟨p, hp, d⟩ := (asBuffer_word a.buffer a.pointer).2 i (le.2 i own₀)
      have hp' : ce.addr (H.tr (k + c.code.length)) = some p := by
        rw [← hp]
        simp only [CellRef.addr, Registers.base]
        cases ce.register <;> simp [hap, hfp]
      have elem_at : Has H (k + c.code.length) t true
          (heapWords H (s.val.val + cnt * t.size) t.size) te := by
        by_cases z : c.code.length = 0
        · have h0 := g.length
          rw [← size, z] at h0 ⊢
          rw [List.length_eq_zero_iff.mp h0] at g
          exact g.mono (Nat.le_add_right _ _)
        · have := (g.le (a.stored v st hn)).mono (Nat.le_add_right k c.code.length)
          rw [← ends.2 (by omega), e2] at this
          rw [← size] at this ⊢
          exact this
      refine ⟨⟨i, e.val.val + c.code.length⟩ :: (tokensOf cnt of ++ te),
        ⟨_, _, cnt + 1, fun j => if j < cnt then of j else te, rfl, ?_, ?_, ?_, i, endo i p hp' d, ?_⟩, ?_⟩
      · rw [endv, ← ends.1, startv, e2, size, Nat.succ_mul]; omega
      · rw [startv, endv, ← ends.1]
        intro x lo hi'
        by_cases old : x < e.val.val
        · exact (read x lo old).mono (Nat.le_add_right _ _)
        · have ev := ends.2 (by omega)
          obtain ⟨j, rfl⟩ : ∃ j, x = pe.val + ke + j := ⟨x - (pe.val + ke), by omega⟩
          exact .inr (st.touched v (j := j) (by omega) (by omega) (by omega))
      · intro j hj
        rw [startv]
        by_cases old : j < cnt
        · simp only [old, ite_true]
          exact (el j old).mono (Nat.le_add_right _ _)
        · have : j = cnt := by omega
          subst this
          simp only [Nat.lt_irrefl, ite_false]
          exact elem_at
      · rw [endv, ← ends.1, tokensOf_snoc]
      · have own' : Owned H k (⟨i, e.val.val⟩ :: (tokensOf cnt of ++ te ++ R)) := by
          simpa using own
        by_cases z : c.code.length = 0
        · rw [z]; simpa using own'
        · rw [ends.2 (by omega)] at own' ⊢
          simpa using own'.grow v st hn

end AppendSite

end HairyCairoSpec.Refine.Ownership.Composed
