import HairyCairoSpec.Trust.OsSelect
import HairyCairoSpec.Trust.OsComposition

/-! # Binding selected pointers by builtin name

The compiled names are distinct. Matching a selected name in the class
therefore identifies a unique full row on both sides of the call. This
does not identify the class itself or prove the class uses a specific ABI.
-/

namespace HairyCairoSpec.Trust.OsNames

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsSelect OsComposition

/-- Immediate name assertions at offsets 1454 through 1473. -/
def nameWords : List Int :=
  [0x400780017fff8001, 0x706564657273656e,
   0x400780017fff8002, 0x72616e67655f636865636b,
   0x400780017fff8003, 0x6563647361,
   0x400780017fff8004, 0x62697477697365,
   0x400780017fff8005, 0x65635f6f70,
   0x400780017fff8006, 0x706f736569646f6e,
   0x400780017fff8007, 0x7365676d656e745f6172656e61,
   0x400780017fff8008, 0x72616e67655f636865636b3936,
   0x400780017fff8009, 0x6164645f6d6f64,
   0x400780017fff800a, 0x6d756c5f6d6f64]

private abbrev fp (i : Int) : CellRef := ⟨.fp, i⟩

private def initializer : List Instr :=
  [⟨.assertEq (fp 1) (.imm 0x706564657273656e), false⟩,
   ⟨.assertEq (fp 2) (.imm 0x72616e67655f636865636b), false⟩,
   ⟨.assertEq (fp 3) (.imm 0x6563647361), false⟩,
   ⟨.assertEq (fp 4) (.imm 0x62697477697365), false⟩,
   ⟨.assertEq (fp 5) (.imm 0x65635f6f70), false⟩,
   ⟨.assertEq (fp 6) (.imm 0x706f736569646f6e), false⟩,
   ⟨.assertEq (fp 7) (.imm 0x7365676d656e745f6172656e61), false⟩,
   ⟨.assertEq (fp 8) (.imm 0x72616e67655f636865636b3936), false⟩,
   ⟨.assertEq (fp 9) (.imm 0x6164645f6d6f64), false⟩,
   ⟨.assertEq (fp 10) (.imm 0x6d756c5f6d6f64), false⟩]

/-- ASCII short strings in the order of SelectableBuiltins. -/
def nameAt (i : Nat) : Felt := Felt.ofNat'
  ([0x706564657273656e, 0x72616e67655f636865636b, 0x6563647361, 0x62697477697365, 0x65635f6f70,
    0x706f736569646f6e, 0x7365676d656e745f6172656e61, 0x72616e67655f636865636b3936, 0x6164645f6d6f64, 0x6d756c5f6d6f64].getD i 0)

/-- All ten names in the common parameter vector. -/
def Names (m : Memory) (e : Felt) : Prop :=
  ∀ i, i < 10 → m (e + Felt.ofNat' i).val = some (nameAt i)

variable {m : Memory} {b a f k : Nat} {u : Registers}

private theorem rdFp (pc a f : Nat) (o : Int) (n : Nat) (h : (f : Int) + o = n) :
    CellRef.read m ⟨pc, a, f⟩ ⟨.fp, o⟩ = m n := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]; congr 1; simp only [Option.bind_some]; congr 1; omega

/-- Both tables come from a single run, with the same FP and code base. -/
theorem tables (code : Loaded m (b+1454) nameWords) (widths : Loaded m (b+1474) OsValidate.widthWords)
    (room : f + 20 < PRIME) (run : RunIn m (InRange b 16376) k ⟨b+1454,a,f⟩ u)
    (out : ¬InRange b 16376 u.pc) :
    Names m (Felt.ofNat' (f+1)) ∧ Initialized m b (Felt.ofNat' (f+11)) := by
  rw [show nameWords = wordsOf initializer by decide +kernel] at code
  obtain ⟨holds,l,_,rest⟩ := run.asserts (code := initializer) (by decide) (by decide) code
    (fun i hi => by have : i < 20 := hi; exact ⟨by simp; omega,by simp; omega⟩) out
  refine ⟨?_,a,f,l,u,widths,room,rest,out,rfl⟩
  obtain ⟨⟨x0,d0,r0⟩, ⟨x1,d1,r1⟩, ⟨x2,d2,r2⟩, ⟨x3,d3,r3⟩, ⟨x4,d4,r4⟩, ⟨x5,d5,r5⟩, ⟨x6,d6,r6⟩, ⟨x7,d7,r7⟩, ⟨x8,d8,r8⟩, ⟨x9,d9,r9⟩, -⟩ := holds
  intro i hi
  rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change some (Felt.ofInt 0x706564657273656e) = some x0 at r0
    cases r0
    rw [rdFp _ _ _ _ (f+1) (by omega)] at d0
    exact d0
  · change some (Felt.ofInt 0x72616e67655f636865636b) = some x1 at r1
    cases r1
    rw [rdFp _ _ _ _ (f+2) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d1
    exact d1
  · change some (Felt.ofInt 0x6563647361) = some x2 at r2
    cases r2
    rw [rdFp _ _ _ _ (f+3) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d2
    exact d2
  · change some (Felt.ofInt 0x62697477697365) = some x3 at r3
    cases r3
    rw [rdFp _ _ _ _ (f+4) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d3
    exact d3
  · change some (Felt.ofInt 0x65635f6f70) = some x4 at r4
    cases r4
    rw [rdFp _ _ _ _ (f+5) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d4
    exact d4
  · change some (Felt.ofInt 0x706f736569646f6e) = some x5 at r5
    cases r5
    rw [rdFp _ _ _ _ (f+6) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d5
    exact d5
  · change some (Felt.ofInt 0x7365676d656e745f6172656e61) = some x6 at r6
    cases r6
    rw [rdFp _ _ _ _ (f+7) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d6
    exact d6
  · change some (Felt.ofInt 0x72616e67655f636865636b3936) = some x7 at r7
    cases r7
    rw [rdFp _ _ _ _ (f+8) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d7
    exact d7
  · change some (Felt.ofInt 0x6164645f6d6f64) = some x8 at r8
    cases r8
    rw [rdFp _ _ _ _ (f+9) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d8
    exact d8
  · change some (Felt.ofInt 0x6d756c5f6d6f64) = some x9 at r9
    cases r9
    rw [rdFp _ _ _ _ (f+10) (by simp [Registers.afterAssert, incApBy] <;> omega)] at d9
    exact d9

/-- Distinct words identify distinct builtin indices. -/
theorem unique (i j : Fin 10) (eq : nameAt i.val = nameAt j.val) : i.val = j.val := by
  have h : ∀ x y : Fin 10, nameAt x.val = nameAt y.val → x.val = y.val := by decide +kernel
  exact h i j eq

variable {e p d q a₁ a₂ : Felt} {s i j : Nat}

/-- A selected class name fixes which full pointer agrees with the subset. -/
theorem selected (names : Names m e) (sel : Selection m e p d q 10 s)
    (row : i < 10) (slot : j < s) (label : m (d + Felt.ofNat' j).val = some (nameAt i)) :
    m (q + Felt.ofNat' j).val = m (p + Felt.ofNat' i).val := by
  obtain ⟨_,idx,h⟩ := sel
  obtain ⟨lt,⟨x,full,sub⟩,⟨y,v,w⟩,_⟩ := h j slot
  rw [names _ lt] at full
  rw [label] at sub
  have eq : idx j = i := unique ⟨_,lt⟩ ⟨_,row⟩
    ((Option.some.inj full).trans (Option.some.inj sub).symm)
  rw [eq] at v
  exact w.trans v.symm

/-- Binding the class slot and the two frame locations suffices for the
port premise of both chain constructors. No pointer values are assumed. -/
theorem ports_agree {c : OsCall} {ports : Option Ports}
    (names : Names m e) (enter : Selection m e p d a₁ 10 s) (exit : Selection m e q d a₂ 10 s)
    (row : i < 10)
    (slots : ∀ t, ports = some t → ∃ j, j < s ∧ m (d + Felt.ofNat' j).val = some (nameAt i) ∧
      t.given.read m c.start = m (a₁ + Felt.ofNat' j).val ∧
      t.back.read m c.stop = m (a₂ + Felt.ofNat' j).val) :
    PortsAgree m c ports (p + Felt.ofNat' i) (q + Felt.ofNat' i) := by
  intro t present
  obtain ⟨j,lt,label,x,y⟩ := slots t present
  exact ⟨x.trans (selected names enter row lt label),y.trans (selected names exit row lt label)⟩

end HairyCairoSpec.Trust.OsNames
