import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # A complete execution of the split into four bounded words

The full 63-word image binds the calling convention and the code offsets.
Only the split at offset 7 executes here. Its four verifiers consume eight
explicitly stored range-check cells before the top-level RET.
-/

namespace HairyCairoChecker.Source.CompiledSplit

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1

/-- The signed program words shared by the two pinned profiles. -/
def words : List Int :=
  [146226256843603965, 5, 5189976364521848832, 1000, 2345108766317314046, 5191102247248822272,
   2345108766317314046,
   -- Split, four verifiers, store the updated pointer, return.
   290341444919459839, 3, 5207427813077975037, 4294967296, 5202079788520210429,
   5207427813077909500, 4294967296, 5201798309248466941, 5207427813078040571, 4294967296,
   5201798304953434108, 4612389708016418812, 5198420613822971904,
   340282366920938463463374607427473244160, 4612389712311386111, 4612389716606353404,
   5198420613822971904, 340282366920938463463374607427473244160, 4612389720901320703,
   4612389725196287996, 5198420613822971904, 340282366920938463463374607427473244160,
   4612389729491255295, 4612389733786222588, 5198420613822971904,
   340282366920938463463374607427473244160, 4612389738081189887, 5198983563776393216, 8,
   2345108766317314046,
   5191102247248822272, 5189976364521848832, 1512366075204170928972419503379277431,
   1226245742482522112, -33, 5189976364521848832, 0, 1226245742482522112, -37,
   5189976364521848832, 0, 1226245742482522112, -48, 5189976364521848832, -3,
   1226245742482522112, -52, 5189976364521848832, 4, 1226245742482522112, -56,
   5193354004112834560, 5193354016997736448, 5193354029882638336, 5193354042767540224,
   2345108766317314046]

/-- The range-check segment starts at 82, exactly at the final AP. -/
def inputs (x : Fin (2^128)) : List Sierra.Value := [[82], [Felt.ofNat' x.val]]

/-- The state immediately before RET restores the sentinels. -/
def final : Registers := ⟨37, 82, 68⟩

private def checks (j : Nat) (c : Compiled) : Bool :=
  decide (c.rcBase = some (⟨.fp, -4⟩, 2*j) ∧ c.rcUses = 2)

/-- Check the annotated verifier locations and all obligations, including
zero-length statements. RET markers are checked over the entire body. -/
def ready (A : Annot) : Bool :=
  A.pcOf A.n == 63 &&
  ((List.range 30).all fun k => Automatic.atReturn A (8+k) == (k == 29)) &&
  ((List.range 4).all fun j => decide (11+j < A.n) && A.pcOf (11+j) == 18+4*j &&
    (A.comp (11+j)).any (checks j)) &&
  (List.range A.n).all fun i => (A.comp i).all fun c =>
    decide (c.rcBase = none ∧ c.rcUses = 0) ||
    (decide (11 ≤ i ∧ i < 15) && checks (i-11) c)

/-- The only RET in the split. The PC includes the code base of one. -/
theorem return_iff {A : Annot} (h : ready A) {pc : Nat} (lo : 8 ≤ pc) (hi : pc ≤ 37) :
    A.RetPc 1 pc ↔ pc = 37 := by
  simp only [ready, Bool.and_eq_true] at h
  have t := List.all_eq_true.mp h.1.1.2 (pc-8) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo, beq_iff_eq] at t
  rw [← Automatic.atReturn_iff, t, beq_iff_eq]
  omega

/-- Every verifier has a concrete annotation at its actual location. -/
theorem verifier {A : Annot} (h : ready A) (j : Fin 4) :
    11 + j.val < A.n ∧ A.pcOf (11 + j.val) = 18 + 4 * j.val ∧
    ∃ c, A.comp (11 + j.val) = some c ∧ c.rcBase = some (⟨.fp, -4⟩, 2 * j.val) ∧ c.rcUses = 2 := by
  simp only [ready, Bool.and_eq_true] at h
  have t := List.all_eq_true.mp h.1.2 j.val (List.mem_range.mpr j.isLt)
  simpa only [Bool.and_eq_true, beq_iff_eq, checks, decide_eq_true_eq, Option.any_eq_true,
    and_assoc] using t

/-- Exact whole image, entry binding and the checked annotation layout. -/
def ValidLayout (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report)
    (f : SFunc) : Bool :=
  decide (c.bytecode.toList = words) &&
    (Automatic.entryOf p cert f).any (fun e => e.val == 7) &&
    ready (annotOf p c cert md r.envs)

private def radix := Felt.ofInt (2^32)
private def bias := Felt.ofInt (2^128 - 2^32)

/-- Lane zero is the least significant word. -/
def limb (x : Fin (2^128)) (j : Nat) : Felt :=
  ⟨x.val / 2^(32*j) % 2^32, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

private theorem small (x : Fin (2^128)) (j : Nat) : (limb x j).val < 2^32 :=
  Nat.mod_lt _ (by decide)

private structure Lanes where
  a : Felt
  b : Felt
  c : Felt
  d : Felt

private def lanes (x : Fin (2^128)) : Lanes :=
  ⟨limb x 0, limb x 1, limb x 2, limb x 3⟩

private def Lanes.q (z : Lanes) := z.d * radix + z.c
private def Lanes.r (z : Lanes) := z.q * radix + z.b
private def Lanes.packed (z : Lanes) := z.r * radix + z.a

private theorem packed_eq (x : Fin (2^128)) : (lanes x).packed = Felt.ofNat' x.val := by
  have h := word_equation (x := (lanes x).packed)
    (small x 0) (small x 1) (small x 2) (small x 3) rfl
  apply Fin.ext
  rw [h, Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  simp only [limb]
  omega

private def Lanes.ranges (z : Lanes) : List Felt :=
  [z.a, z.a + bias, z.b, z.b + bias, z.c, z.c + bias, z.d, z.d + bias]

-- Input cells and return sentinels start at 64, temporary cells at 68.
private def cell (ws : List Int) (z : Lanes) (a : Nat) : Felt :=
  if a ≤ 63 then Felt.ofInt ((0 :: ws)[a]?.getD 0)
  else if a < 82 then
    let frame := [82, z.packed, 82, 82, z.r * radix, z.q * radix, z.d * radix, z.r, z.q,
      z.a, z.b, z.c, z.d, z.a + bias, z.b + bias, z.c + bias, z.d + bias, 90]
    frame[a - 64]?.getD 0
  else z.ranges[a - 82]?.getD 0

/-- Immutable finite image with the initial frame and all eight range cells. -/
def image (c : V1.Casm) (x : Fin (2^128)) : Array Felt :=
  Array.ofFn fun a : Fin 90 => cell c.bytecode.toList (lanes x) a.val

private def mem (z : Lanes) : Memory :=
  fun a => some (if a < 90 then cell words z a else 0)

private theorem image_eq {c : V1.Casm} (x : Fin (2^128)) (h : c.bytecode.toList = words) :
    Automatic.memoryAt (image c x) = mem (lanes x) := by
  funext a
  simp only [Automatic.memoryAt, image, h, Array.getElem?_ofFn, mem]
  by_cases ha : a < 90 <;> simp only [ha, ↓reduceDIte, ↓reduceIte] <;> rfl

private def entry : Registers := ⟨8, 68, 68⟩

private def before (j : Nat) : Registers := ⟨19 + 4*j, 77 + j, 68⟩

private abbrev live (s : Registers) : Prop :=
  8 ≤ s.pc ∧ s.pc < 37 ∧ s.fp = 68 ∧ s.ap ≤ 82

-- Each invocation supplies the three addresses and their values. The original
-- bytecode must fetch and decode to this instruction at the specified PC.
local macro "vmStep " ins:term " at " dst:term ", " op0:term ", " op1:term
    " with " values:term " proving " assertion:term : term =>
  `(Step.mk (w := Felt.ofInt (encode (Instr.repr $ins).1)) (i := (Instr.repr $ins).1)
      (o := $values) (dstA := $dst) (op0A := $op0) (op1A := $op1)
      rfl rfl trivial (by rfl) (by rfl) rfl rfl (by rfl) rfl rfl $assertion rfl rfl rfl)

private def mul (dst op : Int) : Instr :=
  ⟨.assertEq ⟨.ap, dst⟩ (.binOp .mul ⟨.ap, op⟩ (.imm (2^32))), true⟩

private def add (dst : CellRef) (lhs rhs : Int) : Instr :=
  ⟨.assertEq dst (.binOp .add ⟨.ap, lhs⟩ (.deref ⟨.ap, rhs⟩)), true⟩

-- Reserve three product cells. Each pair of assertions reconstructs one
-- dividend from a high part and a 32-bit remainder.
private theorem unpack (z : Lanes) : RunS (mem z) live 7 entry (before 0) := by
  refine .step (t := ⟨10,71,68⟩) (by decide) ?_ ?_
  · exact vmStep reserveInstr 3 at 67, 67, 9 with ⟨82, 82, 3, some 3⟩ proving trivial
  refine .step (t := ⟨12,72,68⟩) (by decide) ?_ ?_
  · exact vmStep mul (-3) 0 at 68, 71, 11 with
      ⟨z.r * radix, z.r, radix, some (z.r * radix)⟩ proving rfl
  refine .step (t := ⟨13,73,68⟩) (by decide) ?_ ?_
  · exact vmStep add ⟨.fp,-3⟩ (-4) 1 at 65, 68, 73 with
      ⟨z.packed, z.r * radix, z.a, some z.packed⟩ proving rfl
  refine .step (t := ⟨15,74,68⟩) (by decide) ?_ ?_
  · exact vmStep mul (-4) (-1) at 69, 72, 14 with
      ⟨z.q * radix, z.q, radix, some (z.q * radix)⟩ proving rfl
  refine .step (t := ⟨16,75,68⟩) (by decide) ?_ ?_
  · exact vmStep add ⟨.ap,-3⟩ (-5) 0 at 71, 69, 74 with
      ⟨z.r, z.q * radix, z.b, some z.r⟩ proving rfl
  refine .step (t := ⟨18,76,68⟩) (by decide) ?_ ?_
  · exact vmStep mul (-5) 1 at 70, 76, 17 with
      ⟨z.d * radix, z.d, radix, some (z.d * radix)⟩ proving rfl
  refine .step (by decide) ?_ (.done _)
  exact vmStep add ⟨.ap,-4⟩ (-6) (-1) at 72, 70, 75 with
      ⟨z.q, z.d * radix, z.c, some z.q⟩ proving rfl

private def rangeRead (dst off : Int) : Instr :=
  ⟨.assertEq ⟨.ap, dst⟩ (.doubleDeref ⟨.fp, -4⟩ off), false⟩

private def addBias : Instr :=
  ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -4⟩ (.imm (2^128 - 2^32))), true⟩

-- The same three-instruction verifier is used for each successive lane.
-- Its raw word appears at offset 2*j in the RC segment, its biased word
-- at 2*j+1. The latter is written to a fresh AP cell as well.
local macro "verifyLane " j:num " value " y:term : term =>
  `(RunS.step (t := ⟨20+4*$j,77+$j,68⟩) (by decide)
     (vmStep rangeRead (-4) (2*$j) at 73+$j, 64, 82+2*$j with ⟨$y,82,$y,some $y⟩ proving rfl)
     (.step (t := ⟨22+4*$j,78+$j,68⟩) (by decide)
       (vmStep addBias at 77+$j, 73+$j, 21+4*$j with
         ⟨$y+bias, $y, bias, some ($y+bias)⟩ proving rfl)
       (.step (t := before ($j+1)) (by decide)
         (vmStep rangeRead (-1) (2*$j+1) at 77+$j, 64, 83+2*$j with
           ⟨$y+bias,82,$y+bias,some ($y+bias)⟩ proving rfl) (.done _))))

private theorem verify (z : Lanes) (j : Nat) (hj : j < 4) :
    RunS (mem z) live 3 (before j) (before (j+1)) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact verifyLane 0 value z.a
  · exact verifyLane 1 value z.b
  · exact verifyLane 2 value z.c
  · exact verifyLane 3 value z.d

private theorem trace (z : Lanes) : RunS (mem z) live 20 entry final := by
  have store : Step (mem z) (before 4) final :=
    vmStep ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -4⟩ (.imm 8)), true⟩ at
      81, 64, 36 with ⟨90, 82, 8, some 90⟩ proving rfl
  exact (unpack z).append ((verify z 0 (by decide)).append ((verify z 1 (by decide)).append
    ((verify z 2 (by decide)).append ((verify z 3 (by decide)).append
      (.step (by decide) store (.done _))))))

private theorem ret (z : Lanes) : Step (mem z) final (Automatic.exit final) :=
  vmStep retInstr at 66, 67, 67 with ⟨82, 82, 82, some 82⟩ proving trivial

/-- Each limb is followed by the same limb shifted to the top of the
128-bit interval. Both are observed at actual range-check addresses. -/
def rangeCell (x : Fin (2^128)) (j : Nat) : Felt :=
  (lanes x).ranges[j]?.getD 0

private theorem range_at (ws : List Int) (x : Fin (2^128)) (j : Nat) :
    cell ws (lanes x) (82+j) = rangeCell x j := by
  simp only [cell, ite_eq_right (show ¬ 82+j ≤ 63 by omega), ite_eq_right (show ¬ 82+j < 82 by omega),
    Nat.add_sub_cancel_left, rangeCell]

private theorem range_bound (x : Fin (2^128)) (j : Nat) : (rangeCell x j).val < 2^128 := by
  have low (k : Nat) : (limb x k).val < 2^128 :=
    Nat.lt_trans (small x k) (by decide)
  have high (k : Nat) : (limb x k + bias).val < 2^128 := by
    have h := small x k
    rw [Felt.val_add, show bias.val = 2^128 - 2^32 by decide]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have all : ∀ v ∈ (lanes x).ranges, v.val < 2^128 := by
    simp only [Lanes.ranges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨low 0, high 0, low 1, high 1, low 2, high 2, low 3, high 3⟩
  unfold rangeCell
  cases e : (lanes x).ranges[j]? with
  | none => decide
  | some v => exact all v (List.mem_of_getElem? e)

/-- All eight range cells are explicitly present in the finite image.
The bound is independent of any default for out-of-image reads. -/
theorem range_cells (c : V1.Casm) (x : Fin (2^128)) {j : Nat} (hj : j < 8) :
    (image c x)[82+j]? = some (rangeCell x j) ∧ (rangeCell x j).val < 2^128 := by
  refine ⟨?_, range_bound x j⟩
  simp only [image, Array.getElem?_ofFn, dite_eq_left (show 82+j < 90 by omega)]
  exact congrArg some (range_at _ _ j)

private theorem ranges (x : Fin (2^128)) : RcValid (mem (lanes x)) 82 8 := by
  intro j hj v hv
  change some (if 82+j < 90 then cell words (lanes x) (82+j) else 0) = some v at hv
  rw [ite_eq_left (by omega), range_at words x j] at hv
  cases hv
  exact range_bound x j

-- A prefix of the checked live run follows the same deterministic steps,
-- including when it stops at the final state, where no live step is possible.
private theorem prefixFrame {m : Memory} {P : Registers → Prop} {s t : Registers} {n : Nat}
    (path : RunS m live n s t) (last : t.fp = 68 ∧ t.ap ≤ 82) (stop : ¬ P t) :
    ∀ k u, RunS m P k s u → u.fp = 68 ∧ u.ap ≤ 82 := by
  induction path with
  | done =>
    intro k u r
    cases r with
    | done => exact last
    | step inside => exact (stop inside).elim
  | step inside hs _ ih =>
    intro k u r
    cases r with
    | done => exact inside.2.2
    | step _ next rest =>
      cases Automatic.uniqueStep hs next
      exact ih last stop _ _ rest


private theorem path {A : Annot} (ok : ready A) (x : Fin (2^128)) :
    Automatic.Path A (mem (lanes x)) 68 20 entry final := by
  have stopPc : A.RetPc 1 final.pc := (return_iff ok (pc := 37) (by decide) (by decide)).mpr rfl
  have layout := ok
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at layout
  obtain ⟨⟨⟨len, -⟩, -⟩, rc⟩ := layout
  refine ⟨RunS.mono ?_ (trace _), stopPc, rfl, ?_⟩
  · intro u hu
    obtain ⟨lo, hi, -⟩ := hu
    exact ⟨.inl ⟨by omega, by omega⟩,
      fun h => (Nat.ne_of_lt hi) ((return_iff ok lo (Nat.le_of_lt hi)).mp h.1)⟩
  intro n u run
  have stop : ¬ A.Live (mem (lanes x)) false 1 68 final := fun h => h.2 ⟨stopPc, rfl⟩
  have frame := prefixFrame (trace _) ⟨rfl, Nat.le_refl _⟩ stop n u run
  refine ⟨Nat.lt_of_le_of_lt frame.2 (by decide), ?_⟩
  intro i c _ hi hc ref k hb p hp j hj v hv
  have hit := List.all_eq_true.mp rc i (List.mem_range.mpr hi)
  simp only [hc, Option.all_some, checks, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hit
  rcases hit with ⟨base, -⟩ | ⟨⟨lo, hi'⟩, base, uses⟩
  · rw [base] at hb
    contradiction
  · rw [base] at hb
    cases hb
    have read : CellRef.read (mem (lanes x)) u ⟨.fp, -4⟩ = some 82 := by
      simp only [CellRef.read, CellRef.addr, Registers.base, frame.1]
      rfl
    rw [read] at hp
    cases hp
    exact ranges x j (by omega) v hv


private structure Frame (A : Annot) (m : Memory) (s : Registers) (ws : List Int)
    (args : List Felt) : Prop where
  path : Automatic.Path A m s.fp 20 s final
  loaded : Loaded m 1 ws
  params : (paramCells 2).eval m s = some args
  result : (stackRef 1).eval m final = some [90]
  ret : Loaded m final.pc retInstr.words
  savedFrame : m (final.fp - 2) = some (Felt.ofNat' final.ap)
  savedPc : m (final.fp - 1) = some (Felt.ofNat' final.ap)
  last : Step m final (Automatic.exit final)

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report} {f : SFunc}

private theorem completeFrame {A : Annot} (ok : ready A) (eq : c.bytecode.toList = words)
    (x : Fin (2^128)) :
    Frame A (Automatic.memoryAt (image c x)) (Automatic.start c 7 (inputs x))
      c.bytecode.toList (inputs x).flatten := by
  have len : c.bytecode.size = 63 := by rw [← Array.length_toList, eq]; rfl
  have start : Automatic.start c 7 (inputs x) = entry := by
    unfold Automatic.start
    rw [len]
    rfl
  rw [image_eq x eq, start, eq]
  refine ⟨path ok x, ?_, ?_, rfl, ?_, rfl, rfl, ret _⟩
  · intro i hi
    have bound : i < 63 := hi
    simp only [mem, cell, ite_eq_left (show 1 + i < 90 by omega),
      ite_eq_left (show 1 + i ≤ 63 by omega)]
    rw [Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_eq_getElem hi]
    rfl
  · change some [82, (lanes x).packed] = some [82, Felt.ofNat' x.val]
    rw [packed_eq x]
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    rfl

private theorem evidence (ok : ValidLayout p c cert md r f) (x : Fin (2^128)) :
    let m := Automatic.memoryAt (image c x)
    let s := Automatic.start c 7 (inputs x)
    (f, some 7) ∈ p.funcs.zip cert.entries ∧
      Automatic.Run p c cert md r f (inputs x) m 1 s final ∧
      Frame (annotOf p c cert md r.envs) m s c.bytecode.toList (inputs x).flatten := by
  simp only [ValidLayout, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨eq, found⟩, layout⟩ := ok
  obtain ⟨⟨e, he⟩, _, seven⟩ := (Option.any_eq_true _ _).mp found
  change (e == 7) = true at seven
  rw [beq_iff_eq] at seven
  subst e
  have bound : 1 + c.bytecode.size < 2^64 := by
    rw [← Array.length_toList, eq]
    decide
  have body := completeFrame layout eq x
  exact ⟨he, ⟨⟨7, he, rfl⟩, body.loaded, bound, fun _ => rfl, rfl, body.params,
    body.path.ret, body.path.frame, false, 20, body.path.steps,
    fun i u hr => (body.path.safe i u hr).1,
    fun i u j comp hr => (body.path.safe i u hr).2 j comp⟩, body⟩

/-- Construct the full machine run without assuming any Sierra evaluation.
The stack contains only the pointer advanced by eight cells. -/
theorem execute (ok : ValidLayout p c cert md r f) (x : Fin (2^128)) :
    let m := Automatic.memoryAt (image c x)
    let s := Automatic.start c 7 (inputs x)
    Automatic.Run p c cert md r f (inputs x) m 1 s final ∧
      Casm.Run m 21 s (Automatic.exit final) ∧
      (stackRef 1).eval m final = some [90] := by
  obtain ⟨_, machine, body⟩ := evidence ok x
  exact ⟨machine, Automatic.finish body.path.steps body.last, body.result⟩

/-- Tie this run to whole-program acceptance and the actual evaluator.
This package supports the generic progress theorem at every prefix. -/
theorem execution (ok : ValidLayout p c cert md r f) (x : Fin (2^128))
    (accepted : Automatic.check p c cert md = .ok r)
    (evaluated : Automatic.evaluate p md f (inputs x) = .ok [[90]]) :
    Automatic.Execution p c cert md f (inputs x) (image c x) 20 [[90]] r 7 final := by
  obtain ⟨he, machine, body⟩ := evidence ok x
  exact ⟨accepted, evaluated, he, machine, body.path.steps,
    (Automatic.check_evaluated_sound accepted evaluated machine).1, body.ret,
    body.savedFrame, body.savedPc, body.last⟩

end HairyCairoChecker.Source.CompiledSplit
