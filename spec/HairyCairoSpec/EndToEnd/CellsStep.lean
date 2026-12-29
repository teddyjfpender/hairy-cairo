import HairyCairoSpec.EndToEnd.CellsStore

/-!
# The operands of a checked instruction

What `Cert.source`, `Cert.result` and `Cert.after` say about an assertion is true of every flat step, and the typed
machine finds the same operands.
-/

namespace HairyCairoSpec.EndToEnd.Cells

open HairyCairoSpec.Casm HairyCairoSpec.Casm.Segmented

/-- What the loader provides. `first` bounds the addresses at the start, `last` those at the end. -/
structure World (c : Cert) (ws : List Int) (base halt first last : Nat) (mem : Memory) : Prop where
  /-- The code. -/
  load : Loaded mem base ws
  /-- Every cell has a value. -/
  total : ∀ a, (mem a).isSome
  /-- The code starts above address 0. -/
  base0 : 0 < base
  /-- The return address is an address, and not 0. -/
  halt0 : 0 < halt ∧ halt < 2 ^ 63
  /-- The code ends below the bound. -/
  code : base + ws.length ≤ first
  /-- The addresses stay small. -/
  last63 : last < 2 ^ 63
  /-- The bound grows. -/
  le : first ≤ last
  /-- A cell behind the code holds an address. -/
  tail : ∀ t k, c.tail = some (t, k) → ws.length ≤ t ∧ ∀ x, mem (base + t) = some x → k.fits base halt c.low first x

/-- The later kinds. -/
def Later (K K' : Settled) : Prop := ∀ a k, K a = some k → K' a = some k

/-- The typed state at an offset of the code. -/
def named (o ap fp : Nat) : State := ⟨⟨0, o⟩, ap - 1, fp - 1⟩

section

variable {c : Cert} {ws : List Int} {base halt first last top : Nat} {mem : Memory} {K K' : Settled} {e : Env}
  {o ap fp : Nat} {i : Instruction}

theorem World.word (W : World c ws base halt first last mem) (lt : o < ws.length) :
    store base halt c K mem ⟨0, o⟩ = some (.number (Felt.ofInt ws[o])) := by
  have := W.code
  have := W.last63
  have := W.le
  rw [code_cell (by omega) (W.load o lt)]
  have : c.codeKind o = .number := by
    unfold Cert.codeKind
    split
    · rename_i t k h
      have := (W.tail t k h).1
      rw [ite_eq_right (by omega)]
    · rfl
  rw [this]
  rfl

theorem kind_of (W : World c ws base halt first last mem) (G : Good base halt c.low last mem K) {A : Nat} {k : Kind} {x : Felt}
    (h : K A = some k) (val : mem A = some x) : (stackCell base halt K A x).kind = k.typed := by
  obtain ⟨-, y, hy, fits⟩ := G A k h
  cases hy.symm.trans val
  unfold stackCell
  rw [h]
  have := W.code; have := W.last63; have := W.le
  exact view_kind W.last63 ⟨W.base0, by omega⟩ W.halt0 fits

/-- An operand that the environment knows. -/
theorem held_cell (wf : e.wf = true) (F : Facts base mem K e ap fp) {s : Registers} (sa : s.ap = ap) (sf : s.fp = fp) {r : Register}
    {off : Offset} {A : Nat} (at_ : addr (s.base r) off.val = some A) {k : Kind} {v : Option Val} (h : e.held (key r off) = some (k, v)) :
    K A = some k ∧ ∀ v', v = some v' → ∃ x, mem A = some x ∧ v'.is base x := by
  subst sa sf
  have := held_sound wf F h
  rw [key_addr at_] at this
  exact this.2

/-- The value of an operand that the environment knows. -/
theorem held_value (wf : e.wf = true) (F : Facts base mem K e ap fp) (G : Good base halt c.low top mem K) {s : Registers}
    (sa : s.ap = ap) (sf : s.fp = fp) {r : Register} {off : Offset} {A : Nat} (at_ : addr (s.base r) off.val = some A)
    {k : Kind} {v : Option Val} (h : e.held (key r off) = some (k, v)) {x : Felt} (value : mem A = some x) :
    K A = some k ∧ 1 ≤ A ∧ k.fits base halt c.low top x ∧ ∀ v', v = some v' → v'.is base x := by
  obtain ⟨kind, val⟩ := held_cell wf F sa sf at_ h
  obtain ⟨pos, y, hy, fits⟩ := G _ _ kind
  cases hy.symm.trans value
  refine ⟨kind, pos, fits, fun v' eq => ?_⟩
  obtain ⟨y, hy, is⟩ := val v' eq
  cases hy.symm.trans value
  exact is

/-- What the check finds is true of the value `x`, and the typed machine finds the same kind. -/
structure Finds (c : Cert) (base halt top last : Nat) (mem : Memory) (K : Settled) (f : Found) (x : Felt)
    (typed : Settled → Prop) : Prop where
  /-- The known value. -/
  val : ∀ v, f.val = some v → v.is base x
  /-- A sure address fits. -/
  fits : f.sure = true → f.kind.fits base halt c.low top x
  /-- The typed operands. -/
  cell : ∀ K', Later K K' → Good base halt c.low last mem K' → f.kind.fits base halt c.low last x → typed K'

/-- The operands of a flat step. -/
structure Reads (mem : Memory) (i : Instruction) (s : Registers) (a x : Felt) (aA bA : Nat) : Prop where
  /-- The first address. -/
  at0 : addr (s.base i.op0Register) i.off1.val = some aA
  /-- The first value. -/
  val0 : mem aA = some a
  /-- The second address. -/
  at1 : op1Address i s a = some bA
  /-- The second value. -/
  val1 : mem bA = some x

theorem source_sound (W : World c ws base halt first last mem) (wf : e.wf = true) (F : Facts base mem K e ap fp)
    (G : Good base halt c.low top mem K) (t0 : first ≤ top) (t1 : top ≤ last) (three : 3 ≤ fp) (ap63 : ap ≤ last)
    (imm1 : i.op1Addr = .imm → i.off2.val = 1) {a x : Felt} {aA bA : Nat}
    (R : Reads mem i ⟨base + o, ap, fp⟩ a x aA bA) {f : Found} (h : c.source ws o e i = some f) :
    Finds c base halt top last mem K f x fun K' => ∃ p b, (named o ap fp).source (stackCell base halt K' aA a) i.op1Addr = some p ∧
      (store base halt c K' mem).at p i.off2.val = some b ∧ b.kind = f.kind.typed := by
  have le := F.le
  have c0 := W.code; have c1 := W.last63; have c2 := W.base0
  have offs : i.off2.val < 32768 := by have := i.off2.biased.isLt; unfold Offset.val; omega
  have bAt := R.at1
  unfold op1Address op1AddressOf at bAt
  unfold Cert.source at h
  -- A cell of the stack.
  have cell : ∀ r : Register, i.op1Addr = (match r with | .ap => .ap | .fp => .fp) →
      ((e.held (key r i.off2)).map fun x => (⟨x.1, x.2, true⟩ : Found)) = some f →
      Finds c base halt top last mem K f x fun K' => ∃ p b, (named o ap fp).source (stackCell base halt K' aA a) i.op1Addr = some p ∧
        (store base halt c K' mem).at p i.off2.val = some b ∧ b.kind = f.kind.typed := by
    intro r src h
    obtain ⟨⟨k, v⟩, held, rfl⟩ := Option.map_eq_some_iff.mp h
    have at_ : addr ((⟨base + o, ap, fp⟩ : Registers).base r) i.off2.val = some bA := by
      cases r <;> simp only [src] at bAt <;> exact bAt
    obtain ⟨kind, pos, fits, val⟩ := held_value wf F G rfl rfl at_ held R.val1
    refine ⟨val, fun _ => fits, fun K' later G' _ => ⟨⟨1, (⟨base + o, ap, fp⟩ : Registers).base r - 1⟩, _, ?_,
      stack_cell (by cases r <;> simp only [Registers.base] <;> omega) (by cases r <;> simp only [Registers.base] <;> omega) at_ R.val1 pos,
      kind_of W G' (later _ _ kind) R.val1⟩⟩
    rw [src]; cases r <;> rfl
  split at h <;> rename_i src
  · -- An immediate.
    have one := imm1 src
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt, hw⟩ := List.getElem?_eq_some_iff.mp hw
    simp only [src, one] at bAt
    rw [addr_eq (by omega)] at bAt
    cases bAt
    have val := R.val1
    rw [show ((base + o : Nat) + (1 : Int)).toNat = base + (o + 1) by omega, W.load _ lt, hw] at val
    cases val
    refine ⟨fun v eq => by cases eq; rfl, fun _ => trivial, fun K' _ _ _ => ⟨⟨0, o⟩, .number (Felt.ofInt w), by rw [src]; rfl, ?_, rfl⟩⟩
    rw [one, ← hw, ← W.word (K := K') lt]
    simp [Store.at, Pointer.move, show (0 : Int) ≤ (o : Int) + 1 by omega]
  · exact cell .ap src h
  · exact cell .fp src h
  · -- A cell behind an address.
    simp only [src] at bAt
    -- The typed address of the operand.
    have deref : ∀ {k : Kind} {v s}, e.held (key i.op0Register i.off1) = some (k, v) → k.segment = some s →
        k.fits base halt c.low top a ∧ (∀ v', v = some v' → v'.is base a) ∧ ∀ K', Later K K' → Good base halt c.low last mem K' →
          (named o ap fp).source (stackCell base halt K' aA a) i.op1Addr = some ⟨s, a.val - bases base halt s⟩ := by
      intro k v s held seg
      obtain ⟨kind, -, fits, val⟩ := held_value wf F G rfl rfl R.at0 held R.val0
      refine ⟨fits, val, fun K' later _ => ?_⟩
      unfold stackCell
      rw [later _ _ kind, Option.getD_some, (view_pointer W.last63 ⟨c2, by omega⟩ W.halt0 (Kind.fits_mono t1 fits) seg).1, src]
      rfl
    split at h
    · rename_i r v held
      obtain ⟨fits, -, go⟩ := deref held (s := 4 + r) rfl
      split at h
      case isFalse => cases h
      rename_i low
      obtain ⟨k, listed, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨⟨lo, hi⟩, rs⟩ := fits
      rw [addr_eq (by omega)] at bAt
      cases bAt
      refine ⟨nofun, fun sure => ?_, fun K' later G' fits => ?_⟩
      · rw [beq_iff_eq.mp sure]; trivial
      · refine ⟨_, k.view (bases base halt) x, go K' later G', ?_, view_kind W.last63 ⟨c2, by omega⟩ W.halt0 fits⟩
        have b1 : bases base halt ((4 + r : Nat) : Int) = 1 := by
          unfold bases; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have move : (⟨((4 + r : Nat) : Int), a.val - 1⟩ : Pointer).move i.off2.val =
            some ⟨((4 + r : Nat) : Int), ((a.val : Int) + i.off2.val).toNat - 1⟩ := by
          unfold Pointer.move
          simp only
          rw [ite_eq_left (by omega)]
          congr 2
          omega
        rw [b1]
        simp only [Store.at, move, Option.bind_some]
        refine region_cell listed rs (by omega) ?_
        rw [← R.val1]
        congr 1
        omega
    · rename_i v held
      obtain ⟨fits, known, go⟩ := deref held (s := 0) rfl
      split at h
      case isFalse => cases h
      rename_i low
      obtain ⟨lo, hi⟩ := fits
      rw [addr_eq (by omega)] at bAt
      cases bAt
      have here : ∀ K', (store base halt c K' mem).at ⟨0, a.val - base⟩ i.off2.val =
          some ((c.codeKind (a.val - base + i.off2.val.toNat)).view (bases base halt) x) := by
        intro K'
        have move : (⟨0, a.val - base⟩ : Pointer).move i.off2.val = some ⟨0, a.val - base + i.off2.val.toNat⟩ := by
          unfold Pointer.move
          simp only
          rw [ite_eq_left (by omega)]
          congr 2
          omega
        simp only [Store.at, move, Option.bind_some]
        refine code_cell (by omega) ?_
        rw [← R.val1]
        congr 1
        omega
      have done : ∀ (k : Kind) (sure : Bool), (sure = true → k = .number) → c.codeKind (a.val - base + i.off2.val.toNat) = k →
          Finds c base halt top last mem K ⟨k, none, sure⟩ x fun K' => ∃ p b,
            (named o ap fp).source (stackCell base halt K' aA a) i.op1Addr = some p ∧
            (store base halt c K' mem).at p i.off2.val = some b ∧ b.kind = k.typed := by
        intro k sure num eq
        refine ⟨nofun, fun h => by rw [show k = .number from num h]; trivial, fun K' later G' fits => ?_⟩
        have b0 : bases base halt ((0 : Nat) : Int) = base := rfl
        exact ⟨_, _, go K' later G', by rw [b0]; exact here K', by rw [eq]; exact view_kind W.last63 ⟨c2, by omega⟩ W.halt0 fits⟩
      split at h
      · rename_i none
        cases h
        exact done .number true (fun _ => rfl) (by simp [Cert.codeKind, none])
      · rename_i t k p tail
        have is : a.val = base + p := known _ rfl
        split at h <;> rename_i eq <;> cases h
        · exact done k _ (fun h => beq_iff_eq.mp h) (by simp only [Cert.codeKind, tail]; rw [ite_eq_left (by omega)])
        · exact done .number true (fun _ => rfl) (by simp only [Cert.codeKind, tail]; rw [ite_eq_right (by omega)])
      · cases h
    · cases h

/-- Outside a double dereference the check finds only sure operands. -/
theorem source_sure (src : i.op1Addr ≠ .op0) {f : Found} (h : c.source ws o e i = some f) : f.sure = true := by
  unfold Cert.source at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · exact absurd (by assumption) src

theorem result_sound (W : World c ws base halt first last mem) (wf : e.wf = true) (F : Facts base mem K e ap fp)
    (G : Good base halt c.low top mem K) (t0 : first ≤ top) (t1 : top + c.step ≤ last) (three : 3 ≤ fp) (ap63 : ap ≤ last)
    (imm1 : i.op1Addr = .imm → i.off2.val = 1) (far : i.res ≠ .op1 → i.op1Addr ≠ .op0) {a x d : Felt} {aA bA : Nat}
    (R : Reads mem i ⟨base + o, ap, fp⟩ a x aA bA) (value : computeRes i.res a x = some d) {f : Found}
    (h : c.result ws o e i = some f) :
    Finds c base halt (top + c.step) last mem K f d fun K' => ∃ p b,
      (named o ap fp).source (stackCell base halt K' aA a) i.op1Addr = some p ∧
      (store base halt c K' mem).at p i.off2.val = some b ∧
      resultKind i.res (stackCell base halt K' aA a).kind b.kind = some f.kind.typed := by
  have source := fun f => source_sound (f := f) W wf F G t0 (by omega) three ap63 imm1 R
  have big := PRIME_eq
  have c1 := W.last63
  -- The first operand.
  have first : ∀ {k v}, e.held (key i.op0Register i.off1) = some (k, v) → k.fits base halt c.low top a ∧
      (∀ v', v = some v' → v'.is base a) ∧ ∀ K', Later K K' → Good base halt c.low last mem K' →
        (stackCell base halt K' aA a).kind = k.typed := by
    intro k v held
    obtain ⟨kind, -, fits, val⟩ := held_value wf F G rfl rfl R.at0 held R.val0
    exact ⟨fits, val, fun K' later G' => kind_of W G' (later _ _ kind) R.val0⟩
  -- Both operands, when the second one is sure.
  have both : ∀ {k v g}, i.res ≠ .op1 → e.held (key i.op0Register i.off1) = some (k, v) → c.source ws o e i = some g → ∀ K',
      Later K K' → Good base halt c.low last mem K' → ∃ p b,
        (named o ap fp).source (stackCell base halt K' aA a) i.op1Addr = some p ∧
        (store base halt c K' mem).at p i.off2.val = some b ∧
        (stackCell base halt K' aA a).kind = k.typed ∧ b.kind = g.kind.typed := by
    intro k v g more held found K' later G'
    have S := source g found
    obtain ⟨p, b, h1, h2, h3⟩ := S.cell K' later G' (Kind.fits_mono (by omega) (S.fits (source_sure (far more) found)))
    exact ⟨p, b, h1, h2, (first held).2.2 K' later G', h3⟩
  have data : ∀ {k : Kind}, k.data = true → ∃ s, k.typed = some s := by
    intro k h
    cases k with
    | code => exact ⟨0, rfl⟩
    | region r => exact ⟨_, rfl⟩
    | _ => cases h
  unfold Cert.result at h
  split at h <;> rename_i res
  · -- A copy.
    rw [res] at value
    cases value
    have S := source f h
    refine ⟨S.val, fun s => Kind.fits_mono (by omega) (S.fits s), fun K' later G' fits => ?_⟩
    obtain ⟨p, b, h1, h2, h3⟩ := S.cell K' later G' fits
    exact ⟨p, b, h1, h2, by rw [res, ← h3]; rfl⟩
  · split at h
    · rename_i held found
      cases h
      refine ⟨nofun, fun _ => trivial, fun K' later G' _ => ?_⟩
      obtain ⟨p, b, h1, h2, h3, h4⟩ := both (by simp [res]) held found K' later G'
      exact ⟨p, b, h1, h2, by rw [res, h3, h4]; rfl⟩
    · cases h
  · split at h
    · rename_i held found
      cases h
      refine ⟨nofun, fun _ => trivial, fun K' later G' _ => ?_⟩
      obtain ⟨p, b, h1, h2, h3, h4⟩ := both (by simp [res]) held found K' later G'
      exact ⟨p, b, h1, h2, by rw [res, h3, h4]; rfl⟩
    · rename_i k v n sure _ held found
      split at h
      case isFalse => cases h
      rename_i addr_
      have cells : ∀ K', Later K K' → Good base halt c.low last mem K' → ∃ p b,
          (named o ap fp).source (stackCell base halt K' aA a) i.op1Addr = some p ∧
          (store base halt c K' mem).at p i.off2.val = some b ∧
          resultKind i.res (stackCell base halt K' aA a).kind b.kind = some k.typed := by
        intro K' later G'
        obtain ⟨p, b, h1, h2, h3, h4⟩ := both (by simp [res]) held found K' later G'
        obtain ⟨s, hs⟩ := data addr_
        exact ⟨p, b, h1, h2, by rw [res, h3, h4, hs]; rfl⟩
      split at h <;> cases h
      · rename_i small
        obtain ⟨fits, known, -⟩ := first held
        have n_ : x.val = n := (source _ found).val _ rfl
        rw [res] at value
        cases value
        have a_ : a.val ≤ top := by
          cases k with
          | code => exact fits.2
          | region r => exact fits.1.2
          | _ => cases addr_
        have sum : (a + x).val = a.val + n := by rw [Felt.val_add_of_lt (by omega), n_]
        refine ⟨fun v' eq => ?_, fun _ => ?_, fun K' later G' _ => cells K' later G'⟩
        · unfold Val.move at eq
          split at eq
          · cases eq
            have : a.val = base + _ := known _ rfl
            change (a + x).val = _
            omega
          · cases eq
        · cases k with
          | code =>
            change base ≤ (a + x).val ∧ (a + x).val ≤ _
            have := fits.1
            omega
          | region r =>
            change (c.low < (a + x).val ∧ (a + x).val ≤ _) ∧ _
            have := fits.1; have := fits.2
            omega
          | _ => cases addr_
      · exact ⟨nofun, nofun, fun K' later G' _ => cells K' later G'⟩
    · have held := ‹e.held (key i.op0Register i.off1) = some _›
      have found := ‹c.source ws o e i = some _›
      split at h
      case isFalse => cases h
      rename_i addr_
      cases h
      refine ⟨nofun, nofun, fun K' later G' _ => ?_⟩
      obtain ⟨p, b, h1, h2, h3, h4⟩ := both (by simp [res]) held found K' later G'
      obtain ⟨s, hs⟩ := data addr_
      exact ⟨p, b, h1, h2, by rw [res, h3, h4, hs]; rfl⟩
    · have held := ‹e.held (key i.op0Register i.off1) = some _›
      have found := ‹c.source ws o e i = some _›
      split at h
      case isFalse => cases h
      cases h
      refine ⟨nofun, nofun, fun K' later G' _ => ?_⟩
      obtain ⟨p, b, h1, h2, h3, h4⟩ := both (by simp [res]) held found K' later G'
      exact ⟨p, b, h1, h2, by rw [res, h3, h4]; rfl⟩
    · cases h
  · cases h

end

end HairyCairoSpec.EndToEnd.Cells
