import HairyCairoChecker.Starknet.Builtins
import HairyCairoChecker.Trust.Qualify

/-! # Modular builtin segments in a contract execution

A batch may continue into a later call. Check *all* its headers, offsets, limbs
and congruences on the bounded witness, then restrict the result to each call.
The execution uses field-addressed memory. Only readings actually present
in the witness may justify the modular equations, even where the execution
would see a default zero.

The result is about the given memory and pointers. Binding them to a deployed
OS execution is a separate obligation.
-/

namespace HairyCairoChecker.V1.Starknet.Modular

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit

/-- Every cell supplied as evidence has this very value in the execution. -/
def Agrees (H m : Heap) : Prop := ∀ a v, H a = some v → m a = some v

private theorem copyCells {H m : Heap} (same : Agrees H m) {a : Nat} {xs : Sierra.Value}
    (h : H.Cells a xs) : m.Cells a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨same a x h.1, ih h.2⟩

private theorem moveCells {m : Heap} (field : FieldMemory m) {a b : Nat}
    (at_ : a % PRIME = b % PRIME) {xs : Sierra.Value} (h : m.Cells a xs) : m.Cells b xs := by
  induction xs generalizing a b with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rw [field b, ← at_, ← field a]
      exact h.1
    · rw [Nat.add_mod, at_, ← Nat.add_mod]

/-- Transfer a batch to an execution that fills holes or wraps field addresses.
A header can be presented at a different base plus offset. Its words still
have to agree with the checked row, as do all three offsets of every gate. -/
theorem batch {op : Nat → Nat → Nat} {H m : Heap} {b n j : Nat} (hb : Bounded H)
    (same : Agrees H m) (field : FieldMemory m) (fit : b + n * 7 ≤ 2 ^ 64)
    (seg : SegmentValid (modRule op) H b n) (hj : j < n) :
    BatchContract op m (Chain 7 (Felt.ofNat' b) j) := by
  intro vb start mod rows lm _ _ lr region cells r mem
  obtain ⟨base, k, _, hp, hcells⟩ := region
  have eq : (base.val + k) % PRIME = (b + j * 7) % PRIME := by
    have addr := row_val fit hj
    rw [hp, Felt.ofInt_natCast, Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod] at addr
    rw [addr, ← addr, Nat.mod_mod]
  obtain ⟨cm, rest⟩ := Heap.cells_append.mp (moveCells field eq hcells)
  simp only [lm, Heap.Cells] at rest
  obtain ⟨hv, hs, hN, -⟩ := rest
  obtain ⟨p, v, o, nn, _, _, _, hh, -⟩ : ModValid op H (b + j * 7) := seg.1 j hj
  have hp' : p = mod := (copyCells same hh.2.1).unique cm (by rw [hh.1, lm])
  have hvb : v = vb := Option.some.inj ((same _ _ hh.2.2.2.1).symm.trans hv)
  have ho : o = start := Option.some.inj ((same _ _ hh.2.2.2.2.1).symm.trans hs)
  have hnn : nn = Felt.ofNat' rows.length := Option.some.inj ((same _ _ hh.2.2.2.2.2.1).symm.trans hN)
  subst hp' hvb ho hnn
  have hL : (Felt.ofNat' rows.length).val = rows.length := by
    rw [Felt.val_ofNat']
    have := two_pow_251_lt_PRIME
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨hji, o, k', hrow, hov, -⟩ := batch_rows seg hj hh hL i hi
  obtain ⟨p₁, v₁, o₁, n₁, x, y, z, hh₁, ax, ay, az, good⟩ : ModValid op H (b + (j + i) * 7) :=
    seg.1 (j + i) hji
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hh₁.unique hrow
  obtain ⟨r0, r1, r2⟩ := rows_at cells hi
  obtain ⟨ox, hox, -, lx, cx, sx⟩ := ax
  obtain ⟨oy, hoy, -, ly, cy, sy⟩ := ay
  obtain ⟨oz, hoz, -, lz, cz, -⟩ := az
  rw [hov, Nat.add_zero] at hox
  rw [hov] at hoy hoz
  obtain rfl := Option.some.inj ((same _ _ hox).symm.trans r0)
  obtain rfl := Option.some.inj ((same _ _ hoy).symm.trans r1)
  obtain rfl := Option.some.inj ((same _ _ hoz).symm.trans r2)
  have present : ∀ (u off : Felt) (w : Sierra.Value), w.length = 4 → H.Cells (u.val + off.val) w →
      m.Cells (u + off).val w := by
    intro u off w lw cw
    match w, lw, cw with
    | _ :: _, _, cw =>
      rw [hb.add_val cw.1]
      exact copyCells same cw
  exact ⟨x, y, z, ⟨lx, present _ _ x lx cx, sx⟩, ⟨ly, present _ _ y ly cy, sy⟩,
    ⟨lz, present _ _ z lz cz⟩, good⟩

/-- The operation is selected by the builtin in the checked signature. -/
inductive Family where
  /-- AddMod. -/
  | add
  /-- MulMod. -/
  | mul

/-- Operation on the reconstructed four-limb integers. -/
def Family.op : Family → Nat → Nat → Nat
  | .add => (· + ·)
  | .mul => (· * ·)

/-- Position in the entry signature. -/
def Family.kind : Family → Kind
  | .add => .addMod
  | .mul => .mulMod

theorem Family.width (k : Family) : k.kind.width = 7 := by cases k <;> rfl

/-- A checked bounded segment. No field reduction is used to obtain its extent. -/
structure Segment (k : Family) (H : Heap) (b n : Nat) : Prop where
  /-- The end is at most the permitted address limit. -/
  fit : b + n * 7 ≤ 2 ^ 64
  /-- Includes the last gate of each batch and all referenced words. -/
  rows : SegmentValid (modRule k.op) H b n

/-- Check a bounded image before enumerating rows, including for malformed stops.
Every header has seven cells. Each row also needs three offsets and twelve limbs. -/
def check (k : Family) (H : Heap) (limit b z : Nat) : Bool :=
  decide (b ≤ z ∧ z ≤ limit ∧ limit ≤ 2 ^ 64 ∧ (z - b) % 7 = 0) &&
    Qualify.rowsOk (modRule k.op) H b ((z - b) / 7)

/-- No truncation, overshoot or fractional last row. -/
theorem check_iff {k : Family} {H : Heap} {limit b z : Nat} :
    check k H limit b z = true ↔ z ≤ limit ∧ limit ≤ 2 ^ 64 ∧
      ∃ n, z = b + n * 7 ∧ Segment k H b n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Qualify.rowsOk_iff]
  constructor
  · rintro ⟨⟨_, h, lim, _⟩, valid⟩
    exact ⟨h, lim, (z - b) / 7, by omega, ⟨by omega, valid⟩⟩
  · rintro ⟨h, lim, n, hz, valid⟩
    exact ⟨by omega, by rw [show (z - b) / 7 = n by omega]; exact valid.rows⟩

/-- Whole-segment validity gives an instance at *every* header, including an
interior header whose remaining batch crosses the end of a call. -/
theorem Segment.instanceAt {k : Family} {H m : Heap} {b n j : Nat} (valid : Segment k H b n)
    (hb : Bounded H) (same : Agrees H m) (field : FieldMemory m) (hj : j < n) (F : AirFns) :
    k.kind.Instance F m (Chain 7 (Felt.ofNat' b) j) := by
  have := batch hb same field valid.fit valid.rows hj
  cases k <;> exact this

/-- A subrange in natural coordinates is served in the execution's field.
This includes zero-length calls and batches continuing into the next call. -/
theorem Segment.served {k : Family} {H m : Heap} {b n : Nat} (valid : Segment k H b n)
    (hb : Bounded H) (same : Agrees H m) (field : FieldMemory m) (F : AirFns)
    {a z : Felt} {i len : Nat} (first : a.val = b + i * 7) (last : z.val = a.val + len * 7)
    (within : i + len ≤ n) : Served F k.kind m a z := by
  intro c small end_
  rw [Family.width] at small end_
  have span := z.isLt
  have apart : z - a = Felt.ofNat' (c * 7) := by rw [end_, Chain]; grind
  have trueSpan : z = a + Felt.ofNat' (len * 7) := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (a := len * 7) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    exact last
  have eq : Felt.ofNat' (c * 7) = Felt.ofNat' (len * 7) := by
    rw [← apart, trueSpan]; grind
  have eq := congrArg Fin.val eq
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)] at eq
  have start : a = Chain 7 (Felt.ofNat' b) i := by
    apply Fin.ext
    rw [chain_val (by have := a.isLt; omega)]
    exact first
  intro j hj
  rw [Family.width, start, show Chain 7 (Chain 7 (Felt.ofNat' b) i) j =
    Chain 7 (Felt.ofNat' b) (i + j) by
      simp only [Chain, ← Felt.ofNat'_add, Nat.add_mul, Nat.add_assoc]]
  exact valid.instanceAt hb same field (by omega) F

/-- Each pair is the actual input and return pointer of a call. The next call
starts where this one stopped. No gap, overlap or unaligned step is admitted. -/
def tiles (stop : Nat) : Nat → List (Felt × Felt) → Bool
  | cursor, [] => cursor == stop
  | cursor, (a, z) :: calls =>
    decide (a.val = cursor ∧ cursor ≤ z.val ∧ (z.val - cursor) % 7 = 0) && tiles stop z.val calls

/-- An accepted list consumes the given interval, including its tail. -/
theorem tiles_bounds {stop cursor : Nat} {calls : List (Felt × Felt)}
    (ok : tiles stop cursor calls = true) :
    cursor ≤ stop ∧ ∀ a z, (a, z) ∈ calls →
      cursor ≤ a.val ∧ (a.val - cursor) % 7 = 0 ∧ a.val ≤ z.val ∧ (z.val - a.val) % 7 = 0 ∧ z.val ≤ stop := by
  induction calls generalizing cursor with
  | nil => simp [tiles] at ok; simp [ok]
  | cons pair calls ih =>
    obtain ⟨first, last⟩ := pair
    simp only [tiles, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨_, _, _⟩, rest⟩ := ok
    obtain ⟨end_, later⟩ := ih rest
    refine ⟨by omega, ?_⟩
    intro a z belongs
    rcases List.mem_cons.mp belongs with h | h
    · cases h; omega
    · have := later a z h
      omega

/-- Check the rows once for all calls, without stopping in the middle of a batch. -/
def checkCalls (k : Family) (H : Heap) (limit b z : Nat) (calls : List (Felt × Felt)) : Bool :=
  tiles z b calls && check k H limit b z

/-- A batch may span any number of adjacent calls. The execution still obtains
the exact `Served` premise for every input/return pair. -/
theorem checkCalls_sound {k : Family} {H m : Heap} {limit b z : Nat} {calls : List (Felt × Felt)}
    (hb : Bounded H) (same : Agrees H m) (field : FieldMemory m)
    (ok : checkCalls k H limit b z calls = true) (F : AirFns) :
    ∀ a t, (a, t) ∈ calls → Served F k.kind m a t := by
  simp only [checkCalls, Bool.and_eq_true] at ok
  obtain ⟨covered, rows⟩ := ok
  obtain ⟨_, _, n, _, seg⟩ := check_iff.mp rows
  intro a t use
  obtain ⟨_, _, _, _, _⟩ := (tiles_bounds covered).2 a t use
  exact seg.served hb same field F (i := (a.val - b) / 7) (len := (t.val - a.val) / 7)
    (by omega) (by omega) (by omega)

/-- A call presenting a complete, self-contained segment is the singleton case. -/
theorem check_sound {k : Family} {H m : Heap} {limit : Nat} {a z : Felt}
    (hb : Bounded H) (same : Agrees H m) (field : FieldMemory m)
    (ok : check k H limit a.val z.val = true) (F : AirFns) : Served F k.kind m a z := by
  obtain ⟨_, _, n, end_, seg⟩ := check_iff.mp ok
  exact seg.served hb same field F (i := 0) (len := n) (by simp) end_ (by simp)

end HairyCairoChecker.V1.Starknet.Modular
