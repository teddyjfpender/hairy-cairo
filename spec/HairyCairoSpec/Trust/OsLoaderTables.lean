import HairyCairoSpec.Trust.OsNames

/-! # The eleven rows in the outer loader

The loader has output at index zero and Keccak at six. Its width table begins
at FP + 23, immediately after the eleven names at FP + 12. The ordinary OS
has a different table. We derive both loader vectors from their asserting
instructions. Passing the corresponding pointers to the validator and identifying
a direct task still require the execution frames. -/

namespace HairyCairoSpec.Trust.OsLoaderTables

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsTaskRange

/-- Words 679–722 before relocation in the 1,182-word outer image. -/
def words : List Int :=
  [0x400780017fff800c, 0x6f7574707574,
   0x400780017fff800d, 0x706564657273656e,
   0x400780017fff800e, 0x72616e67655f636865636b,
   0x400780017fff800f, 0x6563647361,
   0x400780017fff8010, 0x62697477697365,
   0x400780017fff8011, 0x65635f6f70,
   0x400780017fff8012, 0x6b656363616b,
   0x400780017fff8013, 0x706f736569646f6e,
   0x400780017fff8014, 0x72616e67655f636865636b3936,
   0x400780017fff8015, 0x6164645f6d6f64,
   0x400780017fff8016, 0x6d756c5f6d6f64,
   0x400780017fff8017, 1,
   0x400780017fff8018, 3,
   0x400780017fff8019, 1,
   0x400780017fff801a, 2,
   0x400780017fff801b, 5,
   0x400780017fff801c, 7,
   0x400780017fff801d, 16,
   0x400780017fff801e, 6,
   0x400780017fff801f, 1,
   0x400780017fff8020, 7,
   0x400780017fff8021, 7]

private def values : List Nat :=
  [0x6f7574707574, 0x706564657273656e, 0x72616e67655f636865636b, 0x6563647361,
   0x62697477697365, 0x65635f6f70, 0x6b656363616b, 0x706f736569646f6e,
   0x72616e67655f636865636b3936, 0x6164645f6d6f64, 0x6d756c5f6d6f64,
   1, 3, 1, 2, 5, 7, 16, 6, 1, 7, 7]

private def init (off : Nat) : List Nat → List Instr
  | [] => []
  | v :: vs => ⟨.assertEq ⟨.fp, off⟩ (.imm v), false⟩ :: init (off+1) vs

/-- The ASCII name at a loader index below eleven. -/
def nameAt (i : Nat) : Felt := Felt.ofNat' (values.getD i 0)

/-- The cell count per instance, or the header size for AddMod and MulMod. -/
def widthAt (i : Nat) : Nat := values.getD (11+i) 0

/-- The two vectors populated in one simple bootloader frame. -/
structure Tables (m : Memory) (names sizes : Felt) : Prop where
  /-- Each builtin name occupies its fixed slot. -/
  name : ∀ i, i < 11 → m (names + Felt.ofNat' i).val = some (nameAt i)
  /-- Widths are in the same order as the names. -/
  width : ∀ i, i < 11 → m (sizes + Felt.ofNat' i).val = some (Felt.ofNat' (widthAt i))

variable {m : Memory} {b a f k : Nat} {u : Registers}

private theorem cells {s : Registers} {off : Nat} {vs : List Nat}
    (h : AssertsHold m (init off vs) s) :
    ∀ i, i < vs.length → m (s.fp + off + i) = some (Felt.ofNat' (vs.getD i 0)) := by
  induction vs generalizing off s with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨⟨x, dst, rhs⟩, rest⟩ := h
    intro i hi
    cases i with
    | zero =>
      change some (Felt.ofInt (v : Int)) = some x at rhs
      rw [Felt.ofInt_natCast] at rhs
      cases rhs
      simp only [CellRef.read, CellRef.addr, Registers.base] at dst
      rw [addr_eq (by omega)] at dst
      rw [show ((s.fp : Int) + off).toNat = s.fp + off by omega] at dst
      exact dst
    | succ i =>
      have h := ih rest i (by simpa using hi)
      change m (s.fp + (off+1) + i) = some (Felt.ofNat' (vs.getD i 0)) at h
      rw [show s.fp + off + i.succ = s.fp + (off+1) + i by omega]
      exact h

/-- An execution through the table assertions determines both vectors.
No subsequent behavior or validity of a hint is required. -/
theorem tables (code : Loaded m (b+679) words) (room : f+33 < PRIME)
    (run : RunIn m (InRange b 1182) k ⟨b+679,a,f⟩ u) (out : ¬InRange b 1182 u.pc) :
    Tables m (Felt.ofNat' (f+12)) (Felt.ofNat' (f+23)) := by
  rw [show words = wordsOf (init 12 values) by decide +kernel] at code
  obtain ⟨holds, -⟩ := run.asserts (code := init 12 values) (by decide) (by decide) code
    (fun i hi => by have : i < 44 := hi; exact ⟨by simp; omega, by simp; omega⟩) out
  have h := cells holds
  have len : values.length = 22 := rfl
  constructor
  · intro i hi
    rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact h i (by omega)
  · intro i hi
    rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [show f+23+i = f+12+(11+i) by omega]
    exact h (11+i) (by omega)

/-- A selected name uniquely identifies a loader row. -/
theorem unique (i j : Fin 11) (eq : nameAt i.val = nameAt j.val) : i.val = j.val := by
  have h : ∀ x y : Fin 11, nameAt x.val = nameAt y.val → x.val = y.val := by decide +kernel
  exact h i j eq

/-- The common rows have equal names and widths despite their different indices. -/
theorem common (K : Kind) :
    nameAt (index K) = OsNames.nameAt (OsValidate.index K) ∧
    widthAt (index K) = OsValidate.widthAt (OsValidate.index K) := by
  cases K <;> decide

/-- Supply the width in the row premise of `OsTaskRange.task_builtin` from the
actual table. Modular rows only establish a seven-cell header width. -/
theorem slot {names : Felt} {v : Vectors} {x y : Felt} {K : Kind}
    (h : Tables m names v.sizes)
    (before : m (v.before + Felt.ofNat' (index K)).val = some x)
    (after : m (v.after + Felt.ofNat' (index K)).val = some y) :
    Slot m K v x y := by
  have width := h.width (index K) (by cases K <;> decide)
  rw [show widthAt (index K) = K.width by cases K <;> decide] at width
  exact ⟨before, after, width⟩

/-- Identify a candidate loader row by the name read from an initialized OS
table. Caller and callee must still agree on the two pointer cells. -/
theorem slot_of_name {names osNames : Felt} {v : Vectors} {x y : Felt} {K : Kind} {j : Nat}
    (h : Tables m names v.sizes) (os : OsNames.Names m osNames) (lt : j < 11)
    (eq : m (names + Felt.ofNat' j).val = m (osNames + Felt.ofNat' (OsValidate.index K)).val)
    (before : m (v.before + Felt.ofNat' j).val = some x)
    (after : m (v.after + Felt.ofNat' j).val = some y) :
    Slot m K v x y := by
  rw [h.name j lt, os _ (by cases K <;> decide), ← (common K).1] at eq
  have row : j = index K := unique ⟨j, lt⟩ ⟨index K, by cases K <;> decide⟩ (Option.some.inj eq)
  subst j
  exact slot h before after

/-- The range-check width from the same table, for `OsTaskRange.Check`. -/
theorem range_width {names sizes : Felt} (h : Tables m names sizes) :
    m (sizes + Felt.ofNat' 2).val = some 1 :=
  h.width 2 (by decide)

end HairyCairoSpec.Trust.OsLoaderTables
