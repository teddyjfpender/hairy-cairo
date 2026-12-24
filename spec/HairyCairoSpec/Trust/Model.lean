import HairyCairoSpec.Trust.Contracts

/-! # Builtin-segment validity, restated from cairo-vm-lean (issue #44)

This module restates, over the flat relocated heap of this repository, the
builtin validity rules of the independent cairo-vm-lean model at revision
`3872c12d1f53dc989317445f3b208240f1d177c3`. It is a **definition only**:
nothing is postulated. `Trust/Qualify.lean` proves that a run whose memory
satisfies these rules satisfies the opt-in AIR contracts of
`Trust/Contracts.lean` (`contracts_of_valid`), and the checker evaluates
the rules on a witnessed memory (`HairyCairoChecker.V1.Qualify`).

The model is Lean 4.23 with Mathlib; this package is Lean 4.37 without it,
so the model cannot be imported. The restatement is pinned instead: the
sha256 of every cited model file is recorded in `tools/trust-policy.json`
(`models."model.builtin_segments".evidence`), and a pin that no longer
matches leaves every dependent id unqualified.

## Correspondence (model file → definition here)

* `Builtins/Contract.lean`: a builtin owns one segment of `count` rows of
  `width` cells from its base, and `Binding.Valid` requires every row's
  `ValidInstance` plus `ValidFinal`. Here: `Rule`, `SegmentValid`.
  `Binding.Fits` keeps the relocated segment below `2^64`; here:
  the `ModelValid` bound `base + count * width ≤ 2^64` and `Bounded`.
* `Builtins/RangeCheck.lean`, `Accepts .rc96`: every cell is a felt below
  `2^96`. Here: `rangeRule 96`.
* `Builtins/Bitwise.lean`, `ValidInstance`: two felt inputs below `2^251`,
  every *assigned* output equals AND/XOR/OR. Here: `fixedRule .bitwise
  bitwiseOutputs`. For inputs below `2^251` the model's canonical `embed`
  equals `Felt.ofNat'` (`bitwise_canonical`).
* `Builtins/Pedersen.lean`, `Poseidon.lean`, `EcOp.lean`: typed inputs and
  every assigned output equal to the fixed function of the inputs (the
  model's `hash`, `permute`, `compute`). Here: `fixedRule` over an
  *uninterpreted* function. The identity of the hash is not restated: the
  consequence proved is functional consistency, as in `AirFns`.
* `Builtins/Modulo/Validation.lean`: a seven-cell header (four 96-bit
  modulus words, values pointer, offsets pointer, `n`), three offsets into
  the values table, the congruence (`congruent_iff`: `0 < p ∧ op x y % p =
  z % p`), and `ValidFinal`: consecutive headers continue the batch
  (`Continues`) until `n = 1`. Here: `modRule`.

## What is weaker than the model

Each rule here is implied by the model's rule after relocation, and is
only as strong as the contracts need:

* Fixed-function rows and range-check cells are stated for the cells that
  are *present* ("every present cell is valid"). The model additionally
  requires the inputs to be present; a hole is therefore valid here.
* Input type checks (felt versus relocatable) disappear: relocation maps
  both to field words.
* The bitwise input bound `< 2^251` and the model's `Valid64` conditions on
  the modulo pointers are not restated; no contract consequence uses them.

Nothing here is stronger than the model, which `tools/check_contracts.py`
(issue #44, stage 3) guards by a differential check against the model's own
`validate` on the same memory.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit

instance (xs : Value) : Decidable (Small xs) :=
  decidable_of_iff ((xs.all fun x => decide (x.val < 2 ^ 96)) = true)
    (by simp only [List.all_eq_true, decide_eq_true_eq, Small])

/-! ## Reading cells -/

/-- The `n` cells from the natural address `a`, if all are present. -/
def readN (H : Heap) : Nat → Nat → Option Value
  | _, 0 => some []
  | a, n + 1 => match H a, readN H (a + 1) n with
    | some x, some xs => some (x :: xs)
    | _, _ => none

theorem readN_iff {H : Heap} {a n : Nat} {xs : Value} :
    readN H a n = some xs ↔ xs.length = n ∧ H.Cells a xs := by
  induction n generalizing a xs with
  | zero =>
    cases xs <;> simp [readN, Heap.Cells]
  | succ n ih =>
    simp only [readN]
    cases hx : H a with
    | none =>
      cases xs with
      | nil => simp
      | cons y ys => simp [Heap.Cells, hx]
    | some x =>
      cases hr : readN H (a + 1) n with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨len, cells⟩
        cases xs with
        | nil => cases len
        | cons y ys =>
          have := (ih (xs := ys)).mpr ⟨Nat.succ.inj len, cells.2⟩
          rw [hr] at this
          cases this
      | some ys =>
        obtain ⟨ly, cy⟩ := (ih (xs := ys)).mp hr
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨by simp [ly], hx, cy⟩
        · rintro ⟨len, cells⟩
          cases xs with
          | nil => cases len
          | cons z zs =>
            have hz : x = z := Option.some.inj (hx.symm.trans cells.1)
            have e := (ih (xs := zs)).mpr ⟨Nat.succ.inj len, cells.2⟩
            rw [hr] at e
            rw [hz, Option.some.inj e]

/-- A relocated heap has no cell at or above `2^64` (model: `Valid64`). -/
def Bounded (H : Heap) : Prop := ∀ a, 2 ^ 64 ≤ a → H a = none

theorem two_pow_64_lt_PRIME : 2 ^ 64 < PRIME := by rw [PRIME_eq]; decide

theorem Bounded.lt {H : Heap} (hb : Bounded H) {a : Nat} {x : Felt} (h : H a = some x) :
    a < 2 ^ 64 :=
  Nat.lt_of_not_le fun hc => by rw [hb a hc] at h; cases h

/-! ## Rules -/

/-- One builtin's validity rule (model: `Builtin.Contract`), over the flat
heap: a per-row rule at a natural address and a final rule over the
segment, each with a decision procedure that is proved equivalent. -/
structure Rule where
  /-- Cells per row. -/
  width : Nat
  /-- The row starting at this address is valid (model: `ValidInstance`). -/
  Valid : Heap → Nat → Prop
  /-- Decides `Valid`. -/
  check : Heap → Nat → Bool
  /-- `check` decides `Valid` (model: `checkInstance_iff`). -/
  check_iff : ∀ H a, check H a = true ↔ Valid H a
  /-- The segment of `count` rows from `base` is valid as a whole (model: `ValidFinal`). -/
  Final : Heap → Nat → Nat → Prop
  /-- Decides `Final`. -/
  checkFinal : Heap → Nat → Nat → Bool
  /-- `checkFinal` decides `Final` (model: `checkFinal_iff`). -/
  checkFinal_iff : ∀ H base count, checkFinal H base count = true ↔ Final H base count

/-- Every row of the segment and the segment as a whole are valid (model:
`Binding.Valid`, without its extent and stop-pointer checks, which the
provenance theorem supplies from the execution itself). -/
def SegmentValid (R : Rule) (H : Heap) (base count : Nat) : Prop :=
  (∀ j, j < count → R.Valid H (base + j * R.width)) ∧ R.Final H base count

/-! ## Fixed-function rows: Pedersen, Poseidon, EC-op, Bitwise -/

/-- Every present row computes `f`: if the `I` inputs and the `O` outputs are
present, the outputs are `f` of the inputs. -/
def FixedValid (I O : Nat) (f : Value → Value) (H : Heap) (a : Nat) : Prop :=
  ∀ xs ys, xs.length = I → ys.length = O → H.Cells a xs → H.Cells (a + I) ys → ys = f xs

/-- Decides `FixedValid`. -/
def fixedCheck (I O : Nat) (f : Value → Value) (H : Heap) (a : Nat) : Bool :=
  match readN H a I, readN H (a + I) O with
  | some xs, some ys => decide (ys = f xs)
  | _, _ => true

theorem fixedCheck_iff (I O : Nat) (f : Value → Value) (H : Heap) (a : Nat) :
    fixedCheck I O f H a = true ↔ FixedValid I O f H a := by
  unfold fixedCheck
  constructor
  · intro h xs ys lx ly cx cy
    rw [readN_iff.mpr ⟨lx, cx⟩, readN_iff.mpr ⟨ly, cy⟩] at h
    exact of_decide_eq_true h
  · intro h
    split
    · rename_i xs ys hx hy
      obtain ⟨lx, cx⟩ := readN_iff.mp hx
      obtain ⟨ly, cy⟩ := readN_iff.mp hy
      exact decide_eq_true (h xs ys lx ly cx cy)
    · rfl

/-- The rule of a simple builtin record computing `f`. -/
def fixedRule (op : Builtin) (f : Value → Value) : Rule where
  width := op.width
  Valid := FixedValid op.inputs op.outputs f
  check := fixedCheck op.inputs op.outputs f
  check_iff := fixedCheck_iff _ _ f
  Final := fun _ _ _ => True
  checkFinal := fun _ _ _ => true
  checkFinal_iff := fun _ _ _ => by simp

/-- For inputs below `2^251` (the model's `Word`), every bitwise result is
below `2^251` and the model's canonical `embed` agrees with `Felt.ofNat'`:
no field reduction happens. -/
theorem bitwise_canonical {x y : Felt} (hx : x.val < 2 ^ 251) (hy : y.val < 2 ^ 251) :
    (bitwiseOutputs [x, y]).map Fin.val = [x.val &&& y.val, x.val ^^^ y.val, x.val ||| y.val] := by
  have p := two_pow_251_lt_PRIME
  have a := Nat.and_lt_two_pow x.val hy
  have b := Nat.xor_lt_two_pow hx hy
  have c := Nat.or_lt_two_pow hx hy
  simp only [bitwiseOutputs, List.map_cons, List.map_nil, Felt.val_ofNat']
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## Range-check cells -/

/-- Every present cell is below `2^bits` (model: `RangeCheck.Accepts`). -/
def RangeValid (bits : Nat) (H : Heap) (a : Nat) : Prop := ∀ x, H a = some x → x.val < 2 ^ bits

/-- Decides `RangeValid`. -/
def rangeCheck (bits : Nat) (H : Heap) (a : Nat) : Bool :=
  match H a with
  | some x => decide (x.val < 2 ^ bits)
  | none => true

theorem rangeCheck_iff (bits : Nat) (H : Heap) (a : Nat) :
    rangeCheck bits H a = true ↔ RangeValid bits H a := by
  unfold rangeCheck RangeValid
  cases h : H a <;> simp

/-- The rule of a range-check builtin of `bits` bits, one cell per row. -/
def rangeRule (bits : Nat) : Rule where
  width := 1
  Valid := RangeValid bits
  check := rangeCheck bits
  check_iff := rangeCheck_iff bits
  Final := fun _ _ _ => True
  checkFinal := fun _ _ _ => true
  checkFinal_iff := fun _ _ _ => by simp

/-! ## Modular builtins: AddMod and MulMod -/

/-- Model `HeaderAt` after relocation: four 96-bit modulus words, the values
and offsets pointers, and `0 < n < 2^64` with a positive modulus. -/
def ModHeader (H : Heap) (a : Nat) (p : Value) (values offsets n : Felt) : Prop :=
  p.length = 4 ∧ H.Cells a p ∧ Small p ∧ H (a + 4) = some values ∧ H (a + 5) = some offsets ∧
    H (a + 6) = some n ∧ 0 < n.val ∧ n.val < 2 ^ 64 ∧ 0 < word p

/-- Model `ArgAt`: entry `idx` of the offsets table, below `2^64`, locates a
four-word 96-bit value in the values table. -/
def ModArg (H : Heap) (values offsets : Felt) (idx : Nat) (w : Value) : Prop :=
  ∃ off : Felt, H (offsets.val + idx) = some off ∧ off.val < 2 ^ 64 ∧ w.length = 4 ∧
    H.Cells (values.val + off.val) w ∧ Small w

/-- Model `Modulo.ValidInstance`, with `Congruent` in its `congruent_iff` form. -/
def ModValid (op : Nat → Nat → Nat) (H : Heap) (a : Nat) : Prop :=
  ∃ p values offsets n x y z, ModHeader H a p values offsets n ∧ ModArg H values offsets 0 x ∧
    ModArg H values offsets 1 y ∧ ModArg H values offsets 2 z ∧
    op (word x) (word y) % word p = word z % word p

/-- Model `Continues`: while the batch has more than one gate, the next header
keeps the modulus and values pointer, advances the offsets by three and
decrements `n`. -/
def Continues (p : Value) (v o n : Felt) (p' : Value) (v' o' n' : Felt) : Prop :=
  1 < n.val → p' = p ∧ v' = v ∧ o'.val = o.val + 3 ∧ n'.val + 1 = n.val

instance (p : Value) (v o n : Felt) (p' : Value) (v' o' n' : Felt) :
    Decidable (Continues p v o n p' v' o' n') :=
  inferInstanceAs (Decidable (_ → _))

/-- Model `RowChain`. -/
def ModChain (H : Heap) (base count i : Nat) : Prop :=
  ∃ p v o n, ModHeader H (base + i * 7) p v o n ∧
    if i + 1 < count then
      ∃ p' v' o' n', ModHeader H (base + (i + 1) * 7) p' v' o' n' ∧ Continues p v o n p' v' o' n'
    else n.val = 1

/-- Model `ValidFinal`. -/
def ModFinal (H : Heap) (base count : Nat) : Prop := ∀ i, i < count → ModChain H base count i

/-- Reads a header. -/
def readHeader (H : Heap) (a : Nat) : Option (Value × Felt × Felt × Felt) :=
  match readN H a 4, H (a + 4), H (a + 5), H (a + 6) with
  | some p, some v, some o, some n =>
    if Small p ∧ 0 < n.val ∧ n.val < 2 ^ 64 ∧ 0 < word p then some (p, v, o, n) else none
  | _, _, _, _ => none

theorem readHeader_iff {H : Heap} {a : Nat} {p : Value} {v o n : Felt} :
    readHeader H a = some (p, v, o, n) ↔ ModHeader H a p v o n := by
  unfold readHeader ModHeader
  constructor
  · intro h
    split at h
    · rename_i p' v' o' n' hp hv ho hn
      split at h
      · rename_i c
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨l, cells⟩ := readN_iff.mp hp
        exact ⟨l, cells, c.1, hv, ho, hn, c.2.1, c.2.2.1, c.2.2.2⟩
      · cases h
    · cases h
  · rintro ⟨l, cells, s, hv, ho, hn, n0, n64, p0⟩
    rw [readN_iff.mpr ⟨l, cells⟩, hv, ho, hn]
    simp [s, n0, n64, p0]

/-- Reads a value through the offsets table. -/
def readArg (H : Heap) (values offsets : Felt) (idx : Nat) : Option Value :=
  match H (offsets.val + idx) with
  | some off =>
    if off.val < 2 ^ 64 then
      match readN H (values.val + off.val) 4 with
      | some w => if Small w then some w else none
      | none => none
    else none
  | none => none

theorem readArg_iff {H : Heap} {values offsets : Felt} {idx : Nat} {w : Value} :
    readArg H values offsets idx = some w ↔ ModArg H values offsets idx w := by
  unfold readArg ModArg
  cases ho : H (offsets.val + idx) with
  | none => simp
  | some off =>
    by_cases lt : off.val < 2 ^ 64
    · simp only [lt, ↓reduceIte]
      cases hr : readN H (values.val + off.val) 4 with
      | none =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro off' e _ len cells _
        have e' : off = off' := by simpa using e
        subst e'
        have := readN_iff.mpr ⟨len, cells⟩
        rw [hr] at this
        cases this
      | some w' =>
        obtain ⟨l, cells⟩ := readN_iff.mp hr
        by_cases s : Small w'
        · simp only [s, ↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨off, rfl, lt, l, cells, s⟩
          · rintro ⟨off', e, _, len, cells', _⟩
            have e' : off = off' := by simpa using e
            subst e'
            have := readN_iff.mpr ⟨len, cells'⟩
            rw [hr] at this
            exact Option.some.inj this
        · simp only [s, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
          intro off' e _ len cells' sw
          have e' : off = off' := by simpa using e
          subst e'
          have := readN_iff.mpr ⟨len, cells'⟩
          rw [hr] at this
          obtain rfl := Option.some.inj this
          exact s sw
    · simp only [lt, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro off' e lt'
      have e' : off = off' := by simpa using e
      subst e'
      exact absurd lt' lt

/-- Decides `ModValid`. -/
def modCheck (op : Nat → Nat → Nat) (H : Heap) (a : Nat) : Bool :=
  match readHeader H a with
  | some (p, v, o, _) =>
    match readArg H v o 0, readArg H v o 1, readArg H v o 2 with
    | some x, some y, some z => decide (op (word x) (word y) % word p = word z % word p)
    | _, _, _ => false
  | none => false

theorem modCheck_iff (op : Nat → Nat → Nat) (H : Heap) (a : Nat) :
    modCheck op H a = true ↔ ModValid op H a := by
  unfold modCheck ModValid
  constructor
  · intro h
    split at h
    · rename_i p v o n hh
      split at h
      · rename_i x y z hx hy hz
        exact ⟨p, v, o, n, x, y, z, readHeader_iff.mp hh, readArg_iff.mp hx, readArg_iff.mp hy,
          readArg_iff.mp hz, of_decide_eq_true h⟩
      · cases h
    · cases h
  · rintro ⟨p, v, o, n, x, y, z, hh, hx, hy, hz, eq⟩
    rw [readHeader_iff.mpr hh]
    simp only
    rw [readArg_iff.mpr hx, readArg_iff.mpr hy, readArg_iff.mpr hz]
    exact decide_eq_true eq

/-- Decides `ModChain` at one row. -/
def chainCheck (H : Heap) (base count i : Nat) : Bool :=
  match readHeader H (base + i * 7) with
  | some (p, v, o, n) =>
    if i + 1 < count then
      match readHeader H (base + (i + 1) * 7) with
      | some (p', v', o', n') => decide (Continues p v o n p' v' o' n')
      | none => false
    else decide (n.val = 1)
  | none => false

theorem chainCheck_iff (H : Heap) (base count i : Nat) :
    chainCheck H base count i = true ↔ ModChain H base count i := by
  unfold chainCheck ModChain
  constructor
  · intro h
    split at h
    · rename_i p v o n hh
      refine ⟨p, v, o, n, readHeader_iff.mp hh, ?_⟩
      split
      · rename_i lt
        simp only [lt, ↓reduceIte] at h
        split at h
        · rename_i p' v' o' n' hh'
          exact ⟨p', v', o', n', readHeader_iff.mp hh', of_decide_eq_true h⟩
        · cases h
      · rename_i ge
        simp only [ge, ↓reduceIte] at h
        exact of_decide_eq_true h
    · cases h
  · rintro ⟨p, v, o, n, hh, rest⟩
    rw [readHeader_iff.mpr hh]
    simp only
    split
    · rename_i lt
      simp only [lt, ↓reduceIte] at rest
      obtain ⟨p', v', o', n', hh', c⟩ := rest
      rw [readHeader_iff.mpr hh']
      exact decide_eq_true c
    · rename_i ge
      simp only [ge, ↓reduceIte] at rest
      exact decide_eq_true rest

/-- Decides `ModFinal`. -/
def finalCheck (H : Heap) (base count : Nat) : Bool :=
  (List.range count).all fun i => chainCheck H base count i

theorem finalCheck_iff (H : Heap) (base count : Nat) :
    finalCheck H base count = true ↔ ModFinal H base count := by
  simp only [finalCheck, ModFinal, List.all_eq_true, List.mem_range, chainCheck_iff]

/-- The rule of a modular builtin computing `op`: seven-cell headers. -/
def modRule (op : Nat → Nat → Nat) : Rule where
  width := 7
  Valid := ModValid op
  check := modCheck op
  check_iff := modCheck_iff op
  Final := ModFinal
  checkFinal := finalCheck
  checkFinal_iff := finalCheck_iff

/-! ## Every kind -/

/-- The rule of each contract kind, with the uninterpreted functions `F`. -/
def Kind.rule (F : AirFns) : Kind → Rule
  | .pedersen => fixedRule .pedersen F.pedersen
  | .poseidon => fixedRule .poseidon F.poseidon
  | .bitwise => fixedRule .bitwise bitwiseOutputs
  | .ecOp => fixedRule .ecOp F.ecOp
  | .rc96 => rangeRule 96
  | .addMod => modRule (· + ·)
  | .mulMod => modRule (· * ·)

theorem Kind.rule_width (F : AirFns) (K : Kind) : (K.rule F).width = K.width := by
  cases K <;> rfl

/-- **Model validity of one run** (`model.builtin_segments`). The relocated
heap is bounded, and the segment of each kind, of `n K` rows from the
natural base `b K`, ends below `2^64` and is valid under its rule. -/
def ModelValid (F : AirFns) (H : Heap) (b n : Kind → Nat) : Prop :=
  Bounded H ∧ ∀ K, b K + n K * K.width ≤ 2 ^ 64 ∧ SegmentValid (K.rule F) H (b K) (n K)

end HairyCairoSpec.Trust
