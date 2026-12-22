import HairyCairoSpec.Trust.Model
import HairyCairoSpec.Sierra.Libfuncs.System

/-! # Model validity implies the AIR contracts (issue #44)

`contracts_of_valid` is the reduction `model.builtin_segments ⇒ air.*`: if
the relocated memory of a run satisfies the restated cairo-vm-lean builtin
rules (`ModelValid`, `Trust/Model.lean`), then every instance below the
returned pointers satisfies the per-pointer contract `Kind.Instance` that
the provenance theorem needs. One proof per rule family, parameterised over
the segment base and row count; no per-program or per-site proof term:

* fixed-function rows (`fixed_of_valid`): a CASM record at a pointer of the
  chain reads the row the model validated;
* RangeCheck96 (`range96_of_valid`): model `Accepts → Contract96`;
* AddMod / MulMod (`batch_of_valid`): the seven-word header at the pointer
  is the model's header of that row; the model's `ValidFinal` chain carries
  the modulus, values pointer, advancing offsets and decreasing `n` to the
  row of every gate in the batch, whose `ValidInstance` is the equation.

The reduction does not remove the assumption: it replaces the seven AIR
contracts by one premise about the actual run, `ModelValid`, which the
checker can evaluate on a witnessed memory (`HairyCairoChecker.V1.Qualify.
segmentValidB_sound`). Whether the model itself is what the AIR enforces is
recorded per contract in `docs/spec/02-trust-base.md` (AIR derivation).
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit

/-! ## Addresses -/

theorem lift_val {base : Felt} {k : Nat} (small : base.val + k < PRIME) :
    (base + Felt.ofInt k).val = base.val + k := by
  rw [Felt.ofInt_natCast, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.mod_eq_of_lt small]

theorem chain_val {w b j : Nat} (h : b + j * w < PRIME) :
    (Chain w (Felt.ofNat' b) j).val = b + j * w := by
  simp only [Chain]
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (a := j * w) (by omega), Nat.mod_eq_of_lt h]

/-- In a bounded heap a CASM pointer with a present cell is its natural address. -/
theorem Bounded.addr {H : Heap} (hb : Bounded H) {ptr base : Felt} {k : Nat} {x : Felt}
    (hp : ptr = base + Felt.ofInt k) (hx : H (base.val + k) = some x) : ptr.val = base.val + k := by
  have := hb.lt hx
  have := two_pow_64_lt_PRIME
  rw [hp, lift_val (by omega)]

theorem Bounded.add_val {H : Heap} (hb : Bounded H) {u v x : Felt} (hx : H (u.val + v.val) = some x) :
    (u + v).val = u.val + v.val := by
  have := hb.lt hx
  have := two_pow_64_lt_PRIME
  exact Felt.val_add_of_lt (by omega)

/-- The `j`-th row of a fitting segment is at its natural address. -/
theorem row_val {w b n j : Nat} (fit : b + n * w ≤ 2 ^ 64) (hj : j < n) :
    (Chain w (Felt.ofNat' b) j).val = b + j * w := by
  have := Nat.mul_le_mul_right w (Nat.le_of_lt hj)
  have := two_pow_64_lt_PRIME
  exact chain_val (by omega)

theorem Heap.cells_append {H : Heap} {a : Nat} {xs ys : Value} :
    H.Cells a (xs ++ ys) ↔ H.Cells a xs ∧ H.Cells (a + xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [Heap.Cells]
  | cons x xs ih =>
    simp only [List.cons_append, Heap.Cells, ih, List.length_cons, and_assoc]
    rw [show a + 1 + xs.length = a + (xs.length + 1) by omega]

/-! ## Fixed-function rows -/

theorem Builtin.inputs_pos (op : Builtin) : 0 < op.inputs := by cases op <;> decide

/-- A record's cells are at the natural address of its pointer. -/
theorem record_cells {H : Heap} (hb : Bounded H) {op : Builtin} {ptr : Felt} {xs ys : Value}
    (r : op.Record H ptr xs ys) : H.Cells ptr.val xs ∧ H.Cells (ptr.val + op.inputs) ys := by
  obtain ⟨lx, _, base, k, _, hp, cx, cy⟩ := r
  match xs, lx, cx with
  | x :: rest, lx, cx =>
    rw [hb.addr hp cx.1]
    exact ⟨cx, cy⟩
  | [], lx, _ =>
    have := Builtin.inputs_pos op
    simp at lx
    omega

/-- **Fixed-function family.** Model validity of the segment gives the record
contract at every row pointer. -/
theorem fixed_of_valid {op : Builtin} {f : Value → Value} {H : Heap} {b n j : Nat}
    (hb : Bounded H) (fit : b + n * op.width ≤ 2 ^ 64) (seg : SegmentValid (fixedRule op f) H b n)
    (hj : j < n) : op.Contract H (Chain op.width (Felt.ofNat' b) j) f := by
  intro xs ys r
  have row : FixedValid op.inputs op.outputs f H (b + j * op.width) := seg.1 j hj
  obtain ⟨cx, cy⟩ := record_cells hb r
  rw [row_val fit hj] at cx cy
  exact row xs ys r.1 r.2.1 cx cy

/-! ## RangeCheck96 -/

/-- **RangeCheck96.** Model `Accepts .rc96` gives `Contract96` at every row. -/
theorem range96_of_valid {H : Heap} {b n j : Nat} (hb : Bounded H) (fit : b + n * 1 ≤ 2 ^ 64)
    (seg : SegmentValid (rangeRule 96) H b n) (hj : j < n) :
    Contract96 H (Chain 1 (Felt.ofNat' b) j) := by
  intro x ⟨p, k, _, hp, hx⟩
  have row : RangeValid 96 H (b + j * 1) := seg.1 j hj
  have e : p.val + k = b + j * 1 := by rw [← hb.addr hp hx, row_val fit hj]
  rw [e] at hx
  exact row x hx

/-! ## AddMod and MulMod -/

theorem ModHeader.unique {H : Heap} {a : Nat} {p p' : Value} {v v' o o' n n' : Felt}
    (h : ModHeader H a p v o n) (h' : ModHeader H a p' v' o' n') :
    p = p' ∧ v = v' ∧ o = o' ∧ n = n' := by
  have e := (readHeader_iff.mpr h).symm.trans (readHeader_iff.mpr h')
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e

/-- The three offsets of gate `i` in a contiguous table of rows. -/
theorem rows_at {H : Heap} {s : Nat} {rows : List Row} (h : H.Cells s (rows.flatMap Row.cells))
    {i : Nat} (hi : i < rows.length) :
    H (s + 3 * i) = some rows[i].left ∧ H (s + 3 * i + 1) = some rows[i].right ∧
      H (s + 3 * i + 2) = some rows[i].out := by
  induction rows generalizing s i with
  | nil => cases hi
  | cons r rs ih =>
    simp only [List.flatMap_cons, Row.cells, List.cons_append, List.nil_append, Heap.Cells] at h
    obtain ⟨h0, h1, h2, rest⟩ := h
    cases i with
    | zero => exact ⟨h0, h1, h2⟩
    | succ i =>
      have := ih rest (i := i) (by simpa using hi)
      simp only [List.getElem_cons_succ]
      rw [show s + 3 * (i + 1) = s + 1 + 1 + 1 + 3 * i by omega]
      exact this

/-- Along the model's final chain, gate `i` of a batch starting at row `j`
is row `j + i`, with the same modulus and values pointer, offsets advanced
by `3 i` and `n` decreased by `i`. -/
theorem batch_rows {op : Nat → Nat → Nat} {H : Heap} {b n j : Nat}
    (seg : SegmentValid (modRule op) H b n) {m : Value} {vb start nn : Felt} {L : Nat}
    (hj : j < n) (h0 : ModHeader H (b + j * 7) m vb start nn) (hn : nn.val = L) :
    ∀ i, i < L → j + i < n ∧ ∃ o k, ModHeader H (b + (j + i) * 7) m vb o k ∧
      o.val = start.val + 3 * i ∧ k.val + i = L := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hj, start, nn, h0, rfl, hn⟩
  | succ i ih =>
    intro lt
    obtain ⟨hi, o, k, hh, ho, hk⟩ := ih (by omega)
    obtain ⟨p, v, o', k', hh', next⟩ := seg.2 (j + i) hi
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh'.unique hh
    by_cases more : j + i + 1 < n
    · simp only [more, ↓reduceIte] at next
      obtain ⟨p₂, v₂, o₂, k₂, hh₂, cont⟩ := next
      obtain ⟨rfl, rfl, ho₂, hk₂⟩ := cont (by omega)
      refine ⟨by omega, o₂, k₂, ?_, by omega, by omega⟩
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact hh₂
    · simp only [more, ↓reduceIte] at next
      omega

/-- **Modular family.** Model validity of the segment gives `BatchContract`
at every row pointer: every gate of a batch whose header and offsets table
the libfunc wrote satisfies its modular equation. -/
theorem batch_of_valid {op : Nat → Nat → Nat} {H : Heap} {b n j : Nat} (hb : Bounded H)
    (fit : b + n * 7 ≤ 2 ^ 64) (seg : SegmentValid (modRule op) H b n) (hj : j < n) :
    BatchContract op H (Chain 7 (Felt.ofNat' b) j) := by
  intro vb start m rows lm _ _ lr region cells r mem
  obtain ⟨base, k, _, hp, hcells⟩ := region
  have nonempty : H (base.val + k) = some m[0]! := by
    match m, lm, hcells with
    | x :: _, _, hc => exact hc.1
  rw [← hb.addr hp nonempty, row_val fit hj] at hcells
  obtain ⟨cm, rest⟩ := Heap.cells_append.mp hcells
  simp only [lm, Heap.Cells] at rest
  obtain ⟨hv, hs, hN, -⟩ := rest
  -- Row `j`'s own header is the one the libfunc wrote.
  obtain ⟨p, v, o, nn, x, y, z, hh, -⟩ : ModValid op H (b + j * 7) := seg.1 j hj
  have hp' : p = m := hh.2.1.unique cm (by rw [hh.1, lm])
  have hvb : v = vb := Option.some.inj (hh.2.2.2.1.symm.trans hv)
  have ho : o = start := Option.some.inj (hh.2.2.2.2.1.symm.trans hs)
  have hnn : nn = Felt.ofNat' rows.length := Option.some.inj (hh.2.2.2.2.2.1.symm.trans hN)
  subst hp' hvb ho hnn
  have hL : (Felt.ofNat' rows.length).val = rows.length := by
    rw [Felt.val_ofNat']
    have := two_pow_251_lt_PRIME
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨hji, o, k', hrow, hov, -⟩ := batch_rows seg hj hh hL i hi
  obtain ⟨p₁, v₁, o₁, n₁, x, y, z, hh₁, ax, ay, az, eq⟩ : ModValid op H (b + (j + i) * 7) :=
    seg.1 (j + i) hji
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hh₁.unique hrow
  obtain ⟨r0, r1, r2⟩ := rows_at cells hi
  obtain ⟨ox, hox, -, lx, cx, sx⟩ := ax
  obtain ⟨oy, hoy, -, ly, cy, sy⟩ := ay
  obtain ⟨oz, hoz, -, lz, cz, -⟩ := az
  rw [hov, Nat.add_zero] at hox
  rw [hov] at hoy hoz
  obtain rfl := Option.some.inj (hox.symm.trans r0)
  obtain rfl := Option.some.inj (hoy.symm.trans r1)
  obtain rfl := Option.some.inj (hoz.symm.trans r2)
  have val : ∀ (u off : Felt) (w : Value), w.length = 4 → H.Cells (u.val + off.val) w →
      (u + off).val = u.val + off.val := by
    intro u off w lw cw
    match w, lw, cw with
    | _ :: _, _, cw => exact hb.add_val cw.1
  refine ⟨x, y, z, ⟨lx, ?_, sx⟩, ⟨ly, ?_, sy⟩, ⟨lz, ?_⟩, eq⟩
  · rw [val _ _ x lx cx]; exact cx
  · rw [val _ _ y ly cy]; exact cy
  · rw [val _ _ z lz cz]; exact cz

/-! ## Every kind -/

/-- **One segment.** Model validity of a kind's segment gives its per-pointer
contract at every row below the row count. -/
theorem instance_of_valid {F : AirFns} {K : Kind} {H : Heap} {b n j : Nat} (hb : Bounded H)
    (fit : b + n * K.width ≤ 2 ^ 64) (seg : SegmentValid (K.rule F) H b n) (hj : j < n) :
    K.Instance F H (Chain K.width (Felt.ofNat' b) j) := by
  cases K with
  | pedersen => exact fixed_of_valid hb fit seg hj
  | poseidon => exact fixed_of_valid hb fit seg hj
  | bitwise => exact fixed_of_valid hb fit seg hj
  | ecOp => exact fixed_of_valid hb fit seg hj
  | rc96 => exact range96_of_valid hb fit seg hj
  | addMod => exact batch_of_valid hb fit seg hj
  | mulMod => exact batch_of_valid hb fit seg hj

/-- Each kind's AIR contract for all of its validated rows. -/
theorem air_of_valid {F : AirFns} {H : Heap} {b n : Kind → Nat} (model : ModelValid F H b n)
    (K : Kind) : AirContract F K H (Felt.ofNat' (b K)) (n K) :=
  fun _ hj => instance_of_valid model.1 (model.2 K).1 (model.2 K).2 hj

/-- **`contracts_of_valid`** (`model.builtin_segments ⇒ air.*`). If the run's
memory is model-valid with `n K` rows per kind, every instance below
returned indices `c K ≤ n K` satisfies its contract. -/
theorem contracts_of_valid {F : AirFns} {H : Heap} {b n c : Kind → Nat}
    (model : ModelValid F H b n) (le : ∀ K, c K ≤ n K) :
    Contracts F H (fun K => Felt.ofNat' (b K)) (fun _ => 0) c :=
  fun K _ _ hj => air_of_valid model K _ (Nat.lt_of_lt_of_le hj (le K))

end HairyCairoSpec.Trust
