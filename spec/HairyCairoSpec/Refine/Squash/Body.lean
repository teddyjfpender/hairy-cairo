import HairyCairoSpec.Refine.Squash.Control

/-! # The dictionary squash subroutine

The first four instructions push the actual input references, so they
belong to the specialization. The remainder is fixed. Each row below
starts at its given word offset in the full invocation. The kernel
checks the offset, instruction validity and size of every row.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm

/-- Assertions starting at word 8. -/
def part8 : List Eqn := [
  ⟨.f 8, .before (.f 2) 3, true⟩,
  ⟨.f 9, .before (.f 2) 2, true⟩,
  ⟨.f 10, .before (.f 2) 1, true⟩,
  ⟨.f 6, .atPtr (.f 0) 0, true⟩,
  ⟨.f 9, .addK (.a 11) 1, true⟩,
  ⟨.a 11, .add (.a 12) (.f 6), true⟩,
  ⟨.a 12, .atPtr (.f 0) 1, true⟩,
  ⟨.a 13, .mulK (.f 6) 3, true⟩,
  ⟨.a 14, .add (.f 8) (.a 13), true⟩,
  ⟨.f 10, .atPtr (.a 14) 2, false⟩,
  ⟨.f 3, .atPtr (.a 14) 1, false⟩,
  ⟨.f 8, .atPtr (.f 2) 0, false⟩,
  ⟨.f 9, .atPtr (.f 2) 1, false⟩,
  ⟨.a 15, .addK (.f 10) 1, true⟩,
  ⟨.a 15, .atPtr (.f 2) 2, false⟩,
  ⟨.a 16, .addK (.f 0) 2, true⟩,
  ⟨.a 17, .atPtr (.a 14) 0, true⟩,
  ⟨.a 18, .copy (.f 3), true⟩,
  ⟨.f 3, .add (.f 7) (.a 17), false⟩]

/-- Assertions starting at word 33. -/
def part33 : List Eqn := [
  ⟨.a 1, .add (.a 3) (.a 2), true⟩,
  ⟨.f 7, .add (.a 4) (.a 3), true⟩,
  ⟨.a 4, .mulK (.a 5) 3, true⟩,
  ⟨.a 6, .mulK (.a 5) 4050, true⟩,
  ⟨.a 7, .copy (.a 0), true⟩,
  ⟨.a 8, .add (.f 1) (.a 6), true⟩,
  ⟨.a 9, .addK (.f 2) 3, true⟩,
  ⟨.a 10, .copy (.a 2), true⟩,
  ⟨.a 11, .copy (.a 1), true⟩]

/-- Assertions starting at word 46. -/
def part46 : List Eqn := [
  ⟨.f 2, .add (.f 5) (.f 1), true⟩]

/-- Assertions starting at word 51. -/
def part51 : List Eqn := [
  ⟨.a 9, .copy (.f 0), true⟩,
  ⟨.a 10, .copy (.f 8), true⟩,
  ⟨.a 11, .copy (.f 8), true⟩]

/-- Assertions starting at word 55. -/
def part55 : List Eqn := [
  ⟨.f 5, .mulK (.a 9) 3, true⟩]

/-- Assertions starting at word 59. -/
def part59 : List Eqn := [
  ⟨.f 6, .atPtr (.f 0) 0, false⟩,
  ⟨.a 10, .addK (.f 0) 1, false⟩]

/-- Assertions starting at word 64. -/
def part64 : List Eqn := [
  ⟨.a 10, .copy (.f 0), false⟩]

/-- Assertions starting at word 65. -/
def part65 : List Eqn := [
  ⟨.a 11, .copy (.f 1), true⟩,
  ⟨.f 2, .addK (.a 12) 1, true⟩,
  ⟨.a 13, .copy (.f 6), true⟩,
  ⟨.a 14, .copy (.a 9), true⟩,
  ⟨.a 15, .copy (.f 8), true⟩,
  ⟨.a 16, .copy (.f 7), true⟩]

/-- Assertions starting at word 74. -/
def part74 : List Eqn := [
  ⟨.a 2, .copy (.f 8), true⟩]

/-- Assertions starting at word 76. -/
def part76 : List Eqn := [
  ⟨.a 11, .atPtr (.f 0) 0, true⟩,
  ⟨.a 12, .mulK (.a 11) 3, true⟩,
  ⟨.a 15, .add (.f 1) (.a 12), true⟩,
  ⟨.a 16, .atPtr (.a 15) 2, true⟩,
  ⟨.a 17, .addK (.f 0) 1, true⟩,
  ⟨.f 3, .atPtr (.a 15) 0, true⟩,
  ⟨.f 3, .atPtr (.f 5) 0, true⟩,
  ⟨.a 13, .atPtr (.a 15) 1, true⟩,
  ⟨.a 13, .atPtr (.f 5) 1, true⟩,
  ⟨.a 13, .imm 0, false⟩]

/-- Assertions starting at word 91. -/
def part91 : List Eqn := [
  ⟨.a 3, .atPtr (.a 2) 0, true⟩,
  ⟨.a 4, .addK (.a 3) 1, true⟩,
  ⟨.a 5, .mulK (.a 4) 3, true⟩,
  ⟨.a 7, .add (.a 0) (.a 5), true⟩,
  ⟨.a 1, .atPtr (.a 7) 1, true⟩,
  ⟨.a 8, .atPtr (.a 7) 2, true⟩,
  ⟨.f 3, .atPtr (.a 7) 0, true⟩,
  ⟨.a 9, .addK (.a 2) 1, false⟩]

/-- Assertions starting at word 104. -/
def part104 : List Eqn := [
  ⟨.f 2, .add (.a 3) (.a 0), true⟩,
  ⟨.a 3, .atPtr (.a 2) 0, false⟩,
  ⟨.a 2, .add (.a 4) (.f 0), true⟩,
  ⟨.a 1, .atPtr (.f 5) 2, false⟩,
  ⟨.f 4, .add (.f 10) (.a 4), false⟩]

/-- Assertions starting at word 111. -/
def part111 : List Eqn := [
  ⟨.a 5, .addK (.a 2) 1, true⟩,
  ⟨.a 6, .addK (.f 5) 3, true⟩]

/-- Assertions starting at word 118. -/
def part118 : List Eqn := [
  ⟨.a 5, .addK (.f 3) 1, true⟩,
  ⟨.f 9, .add (.a 6) (.a 5), true⟩,
  ⟨.a 6, .atPtr (.a 2) 1, false⟩,
  ⟨.a 7, .addK (.a 2) 2, true⟩,
  ⟨.a 8, .copy (.f 1), true⟩,
  ⟨.a 9, .copy (.f 2), true⟩,
  ⟨.a 10, .copy (.f 9), true⟩,
  ⟨.a 11, .copy (.f 10), true⟩]

/-- Assertions starting at word 130. -/
def part130 : List Eqn := [
  ⟨.f 3, .add (.a 5) (.f 9), true⟩]

/-- Assertions starting at word 133. -/
def part133 : List Eqn := [
  ⟨.f 8, .addK (.f 8) 1, false⟩]

/-- Assertions starting at word 135. -/
def part135 : List Eqn := [
  ⟨.a 6, .atPtr (.a 2) 1, true⟩,
  ⟨.a 7, .atPtr (.a 2) 2, true⟩,
  ⟨.a 8, .mulK (.a 7) 3544607988759775765608368578435044694, true⟩,
  ⟨.a 9, .add (.a 6) (.a 8), true⟩,
  ⟨.a 10, .atPtr (.a 2) 3, true⟩,
  ⟨.a 11, .atPtr (.a 2) 4, true⟩,
  ⟨.a 12, .mulK (.a 11) 5316911983139663648412552867652567041, true⟩,
  ⟨.a 13, .add (.a 10) (.a 12), true⟩,
  ⟨.a 14, .add (.a 9) (.a 13), true⟩,
  ⟨.a 15, .mul (.a 9) (.a 13), true⟩]

/-- Assertions starting at word 149. -/
def part149 : List Eqn := [
  ⟨.a 17, .mulK (.f 3) (-1), true⟩,
  ⟨.a 14, .addK (.a 17) (-1), false⟩,
  ⟨.f 3, .add (.a 18) (.f 9), true⟩,
  ⟨.a 19, .addK (.f 9) 1, true⟩,
  ⟨.a 15, .mul (.a 18) (.a 19), false⟩]

/-- Assertions starting at word 161. -/
def part161 : List Eqn := [
  ⟨.a 18, .mulK (.f 9) (-1), true⟩,
  ⟨.a 19, .addK (.a 18) (-1), true⟩,
  ⟨.a 14, .add (.f 3) (.a 19), false⟩,
  ⟨.a 15, .mul (.f 3) (.a 19), false⟩]

/-- Assertions starting at word 169. -/
def part169 : List Eqn := [
  ⟨.a 14, .copy (.f 9), true⟩,
  ⟨.f 9, .add (.a 19) (.f 3), true⟩,
  ⟨.a 15, .mul (.f 3) (.a 19), false⟩]

/-- Assertions starting at word 172. -/
def part172 : List Eqn := [
  ⟨.a 20, .addK (.a 2) 5, true⟩,
  ⟨.a 21, .copy (.f 1), true⟩,
  ⟨.a 22, .copy (.f 2), true⟩,
  ⟨.a 23, .copy (.f 9), true⟩,
  ⟨.a 24, .copy (.f 10), true⟩]

/-- Assertions starting at word 178. -/
def part178 : List Eqn := [
  ⟨.a 5, .addK (.f 5) 3, true⟩,
  ⟨.a 6, .copy (.f 6), true⟩]

/-- The block schedule following the four input pushes. -/
def schedule : List (Nat × List Instr) := [
  (4, [call 4 8]),
  (6, [jump 6 184]),
  (8, emit 6 6 part8),
  (31, [call 31 46]),
  (33, emit 6 3 part33),
  (45, [retInstr]),
  (46, emit 5 5 part46),
  (47, [locals 3]),
  (49, [branch 49 55 ((Slot.f 5).ref 9 5) false]),
  (51, emit 5 9 part51),
  (54, [retInstr]),
  (55, emit 5 9 part55),
  (57, [branch 57 64 ((Slot.f 7).ref 10 5) true]),
  (59, emit 5 11 part59),
  (62, [jump 62 65]),
  (64, emit 5 11 part64),
  (65, emit 5 11 part65),
  (72, [call 72 76]),
  (74, emit 5 2 part74),
  (75, [retInstr]),
  (76, emit 9 9 part76),
  (89, [branch 89 104 ((Slot.a 14).ref 18 9) false]),
  (91, emit 9 3 part91),
  (102, [branch 102 91 ((Slot.a 6).ref 10 9) false]),
  (104, emit 9 3 part104),
  (109, [branch 109 116 ((Slot.f 10).ref 5 9) false]),
  (111, emit 9 5 part111),
  (115, [retInstr]),
  (116, [branch 116 130 ((Slot.f 6).ref 5 9) false]),
  (118, emit 9 5 part118),
  (128, [jump 128 178]),
  (130, emit 9 5 part130),
  (131, [branch 131 135 ((Slot.a 5).ref 6 9) false]),
  (133, emit 9 6 part133),
  (135, emit 9 6 part135),
  (147, [branch 147 159 ((Slot.a 16).ref 16 9) true]),
  (149, emit 9 17 part149),
  (157, [jump 157 172]),
  (159, [branch 159 169 ((Slot.a 17).ref 17 9) true]),
  (161, emit 9 18 part161),
  (167, [jump 167 172]),
  (169, emit 9 18 part169),
  (172, emit 9 20 part172),
  (178, emit 9 5 part178),
  (181, [call 181 76]),
  (183, [retInstr])]

/-- The checked instruction stream of the body. -/
def body : List Instr := schedule.flatMap Prod.snd

private def check : Nat → List (Nat × List Instr) → Bool
  | p, [] => p == 184
  | p, (q, block) :: rest =>
    p == q && block.all Instr.valid && check (p + codeSize block) rest

private theorem check_size {p : Nat} {xs : List (Nat × List Instr)}
    (ok : check p xs = true) : p + codeSize (xs.flatMap Prod.snd) = 184 := by
  induction xs generalizing p with
  | nil => simpa [check, codeSize_nil] using ok
  | cons x xs ih =>
    simp only [check, Bool.and_eq_true] at ok
    simpa [codeSize, Nat.add_assoc] using ih ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked : check 4 schedule = true := by decide

set_option maxRecDepth 4096 in
theorem body_size : codeSize body = 180 := by
  have h : 4 + codeSize body = 184 := check_size checked
  omega

/-- Each block of the checked body is available at its actual location. -/
structure Layout (w : Walk) : Prop where
  /-- Size of the entire invocation. -/
  size : w.size = 184
  /-- The program, broken into short fragments for local proofs. -/
  has : ∀ r ∈ schedule, w.Has r.1 r.2

private theorem loaded_rows {w : Walk} (sz : w.size = 184) {p : Nat}
    {xs : List (Nat × List Instr)} (ok : check p xs = true)
    (loaded : Loaded w.mem (w.base+p) (wordsOf (xs.flatMap Prod.snd))) :
    ∀ r ∈ xs, w.Has r.1 r.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, valid⟩, next⟩ := ok
    have len := check_size next
    obtain ⟨first, tail⟩ := loaded_appendCode.mp loaded
    rw [Nat.add_assoc] at tail
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact ⟨by omega, valid, first⟩
    exact ih next tail _ h

set_option maxRecDepth 4096 in
theorem Layout.of_loaded {w : Walk} (sz : w.size = 184)
    (loaded : Loaded w.mem (w.base+4) (wordsOf body)) : Layout w :=
  ⟨sz, loaded_rows sz checked loaded⟩

namespace Layout

variable {w : Walk}

theorem at4 (h : Layout w) : w.Has 4 [call 4 8] :=
  h.has _ (List.mem_of_getElem? (i := 0) rfl)

theorem at6 (h : Layout w) : w.Has 6 [jump 6 184] :=
  h.has _ (List.mem_of_getElem? (i := 1) rfl)

theorem at8 (h : Layout w) : w.Has 8 (emit 6 6 part8) :=
  h.has _ (List.mem_of_getElem? (i := 2) rfl)

theorem at31 (h : Layout w) : w.Has 31 [call 31 46] :=
  h.has _ (List.mem_of_getElem? (i := 3) rfl)

theorem at33 (h : Layout w) : w.Has 33 (emit 6 3 part33) :=
  h.has _ (List.mem_of_getElem? (i := 4) rfl)

theorem at45 (h : Layout w) : w.Has 45 [retInstr] :=
  h.has _ (List.mem_of_getElem? (i := 5) rfl)

theorem at46 (h : Layout w) : w.Has 46 (emit 5 5 part46) :=
  h.has _ (List.mem_of_getElem? (i := 6) rfl)

theorem at47 (h : Layout w) : w.Has 47 [locals 3] :=
  h.has _ (List.mem_of_getElem? (i := 7) rfl)

theorem at49 (h : Layout w) : w.Has 49 [branch 49 55 ((Slot.f 5).ref 9 5) false] :=
  h.has _ (List.mem_of_getElem? (i := 8) rfl)

theorem at51 (h : Layout w) : w.Has 51 (emit 5 9 part51) :=
  h.has _ (List.mem_of_getElem? (i := 9) rfl)

theorem at54 (h : Layout w) : w.Has 54 [retInstr] :=
  h.has _ (List.mem_of_getElem? (i := 10) rfl)

theorem at55 (h : Layout w) : w.Has 55 (emit 5 9 part55) :=
  h.has _ (List.mem_of_getElem? (i := 11) rfl)

theorem at57 (h : Layout w) : w.Has 57 [branch 57 64 ((Slot.f 7).ref 10 5) true] :=
  h.has _ (List.mem_of_getElem? (i := 12) rfl)

theorem at59 (h : Layout w) : w.Has 59 (emit 5 11 part59) :=
  h.has _ (List.mem_of_getElem? (i := 13) rfl)

theorem at62 (h : Layout w) : w.Has 62 [jump 62 65] :=
  h.has _ (List.mem_of_getElem? (i := 14) rfl)

theorem at64 (h : Layout w) : w.Has 64 (emit 5 11 part64) :=
  h.has _ (List.mem_of_getElem? (i := 15) rfl)

theorem at65 (h : Layout w) : w.Has 65 (emit 5 11 part65) :=
  h.has _ (List.mem_of_getElem? (i := 16) rfl)

theorem at72 (h : Layout w) : w.Has 72 [call 72 76] :=
  h.has _ (List.mem_of_getElem? (i := 17) rfl)

theorem at74 (h : Layout w) : w.Has 74 (emit 5 2 part74) :=
  h.has _ (List.mem_of_getElem? (i := 18) rfl)

theorem at75 (h : Layout w) : w.Has 75 [retInstr] :=
  h.has _ (List.mem_of_getElem? (i := 19) rfl)

theorem at76 (h : Layout w) : w.Has 76 (emit 9 9 part76) :=
  h.has _ (List.mem_of_getElem? (i := 20) rfl)

theorem at89 (h : Layout w) : w.Has 89 [branch 89 104 ((Slot.a 14).ref 18 9) false] :=
  h.has _ (List.mem_of_getElem? (i := 21) rfl)

theorem at91 (h : Layout w) : w.Has 91 (emit 9 3 part91) :=
  h.has _ (List.mem_of_getElem? (i := 22) rfl)

theorem at102 (h : Layout w) : w.Has 102 [branch 102 91 ((Slot.a 6).ref 10 9) false] :=
  h.has _ (List.mem_of_getElem? (i := 23) rfl)

theorem at104 (h : Layout w) : w.Has 104 (emit 9 3 part104) :=
  h.has _ (List.mem_of_getElem? (i := 24) rfl)

theorem at109 (h : Layout w) : w.Has 109 [branch 109 116 ((Slot.f 10).ref 5 9) false] :=
  h.has _ (List.mem_of_getElem? (i := 25) rfl)

theorem at111 (h : Layout w) : w.Has 111 (emit 9 5 part111) :=
  h.has _ (List.mem_of_getElem? (i := 26) rfl)

theorem at115 (h : Layout w) : w.Has 115 [retInstr] :=
  h.has _ (List.mem_of_getElem? (i := 27) rfl)

theorem at116 (h : Layout w) : w.Has 116 [branch 116 130 ((Slot.f 6).ref 5 9) false] :=
  h.has _ (List.mem_of_getElem? (i := 28) rfl)

theorem at118 (h : Layout w) : w.Has 118 (emit 9 5 part118) :=
  h.has _ (List.mem_of_getElem? (i := 29) rfl)

theorem at128 (h : Layout w) : w.Has 128 [jump 128 178] :=
  h.has _ (List.mem_of_getElem? (i := 30) rfl)

theorem at130 (h : Layout w) : w.Has 130 (emit 9 5 part130) :=
  h.has _ (List.mem_of_getElem? (i := 31) rfl)

theorem at131 (h : Layout w) : w.Has 131 [branch 131 135 ((Slot.a 5).ref 6 9) false] :=
  h.has _ (List.mem_of_getElem? (i := 32) rfl)

theorem at133 (h : Layout w) : w.Has 133 (emit 9 6 part133) :=
  h.has _ (List.mem_of_getElem? (i := 33) rfl)

theorem at135 (h : Layout w) : w.Has 135 (emit 9 6 part135) :=
  h.has _ (List.mem_of_getElem? (i := 34) rfl)

theorem at147 (h : Layout w) : w.Has 147 [branch 147 159 ((Slot.a 16).ref 16 9) true] :=
  h.has _ (List.mem_of_getElem? (i := 35) rfl)

theorem at149 (h : Layout w) : w.Has 149 (emit 9 17 part149) :=
  h.has _ (List.mem_of_getElem? (i := 36) rfl)

theorem at157 (h : Layout w) : w.Has 157 [jump 157 172] :=
  h.has _ (List.mem_of_getElem? (i := 37) rfl)

theorem at159 (h : Layout w) : w.Has 159 [branch 159 169 ((Slot.a 17).ref 17 9) true] :=
  h.has _ (List.mem_of_getElem? (i := 38) rfl)

theorem at161 (h : Layout w) : w.Has 161 (emit 9 18 part161) :=
  h.has _ (List.mem_of_getElem? (i := 39) rfl)

theorem at167 (h : Layout w) : w.Has 167 [jump 167 172] :=
  h.has _ (List.mem_of_getElem? (i := 40) rfl)

theorem at169 (h : Layout w) : w.Has 169 (emit 9 18 part169) :=
  h.has _ (List.mem_of_getElem? (i := 41) rfl)

theorem at172 (h : Layout w) : w.Has 172 (emit 9 20 part172) :=
  h.has _ (List.mem_of_getElem? (i := 42) rfl)

theorem at178 (h : Layout w) : w.Has 178 (emit 9 5 part178) :=
  h.has _ (List.mem_of_getElem? (i := 43) rfl)

theorem at181 (h : Layout w) : w.Has 181 [call 181 76] :=
  h.has _ (List.mem_of_getElem? (i := 44) rfl)

theorem at183 (h : Layout w) : w.Has 183 [retInstr] :=
  h.has _ (List.mem_of_getElem? (i := 45) rfl)

end Layout

end HairyCairoSpec.Refine.Squash
