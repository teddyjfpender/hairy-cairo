import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoSpec.Source.Contract
import HairyCairoSpec.Source.FieldMix
import HairyCairoSpec.Refine.MathField

/-! # End-to-end execution of the two pinned felt_arith entry points

The arithmetic specification is an equality of natural-number residues.
The code has a single division constraint and no hints. The witness fixes
every temporary, both tag and padding, and the complete nested call frame.
-/

namespace HairyCairoChecker.Source.CompiledField

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1

/-- Mathematical rule for eliminating the zero test on a typed field literal. -/
def literal (raw : Int) : Option Felt :=
  let r := (raw % (PRIME : Int)).toNat
  if r = 0 then none else some (Felt.ofNat' r)

private theorem literal_normal (raw : Int) :
    literal raw = if (Felt.ofInt raw).val = 0 then none else some (Felt.ofInt raw) := by
  have rep (x : Felt) : Felt.ofNat' x.val = x :=
    Fin.ext ((Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt x.isLt))
  simp only [literal, ← Felt.val_ofInt, rep]

/-- Exactly the value carried by the nonzero arm can replace the pair of operations. -/
theorem literal_iff (raw : Int) (y : Felt) :
    literal raw = some y ↔ Sierra.felt252IsZero.rel 1 [[Felt.ofInt raw]] [[y]] := by
  rw [literal_normal, (MathUnsigned.zero_exact (x := Felt.ofInt raw)).iff]
  simp only [MathUnsigned.isZero, Math.Unsigned.equalNat_iff]
  split <;> simp [eq_comm]

/-- The zero arm stays reachable on every multiple of the field modulus. -/
theorem literal_none (raw : Int) :
    literal raw = none ↔ Sierra.felt252IsZero.rel 0 [[Felt.ofInt raw]] [] := by
  rw [literal_normal, (MathUnsigned.zero_exact (x := Felt.ofInt raw)).iff]
  simp only [MathUnsigned.isZero, Math.Unsigned.equalNat_iff]
  split <;> simp

theorem literal_division {raw : Int} {y : Felt} (x : Felt) (h : literal raw = some y) :
    MathUnsigned.Exact Sierra.felt252Div [[x],[y]] ⟨0, [[MathField.quotient x y]]⟩ := by
  rw [literal_normal] at h
  split at h
  · contradiction
  · rename_i nz
    cases h
    exact MathField.division_exact _ _ (fun eq => nz (congrArg Fin.val eq))

/-- Canonical quotient required by the multiplication equation.
Adding one modulus keeps subtraction in the naturals. -/
def Law (a b q : Nat) : Prop :=
  q < PRIME ∧ q * 7 % PRIME = (a * b + a + PRIME - b) % PRIME

private def seventh := Felt.ofNat' ((6 * PRIME + 1) / 7)

private theorem unit : seventh * 7 = 1 := by decide

/-- Compute the result independently of the Sierra division evaluator. -/
def quotient (a b : Felt) : Felt := (a * b + a - b) * seventh

theorem product (a b : Felt) : quotient a b * 7 = a * b + a - b := by
  rw [quotient, Fin.mul_assoc, unit, Fin.mul_one]

/-- The complete natural specification has exactly one solution. -/
theorem quotient_iff (a b : Felt) (q : Nat) : Law a.val b.val q ↔ q = (quotient a b).val := by
  have eq : (a * b + a - b).val = (a.val * b.val + a.val + PRIME - b.val) % PRIME := by
    rw [Felt.val_sub, Felt.val_add, Felt.val_mul, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.add_sub_assoc (Nat.le_of_lt b.isLt), Nat.add_comm]
  constructor
  · rintro ⟨bound, law⟩
    let v : Felt := ⟨q, bound⟩
    have h : v * 7 = a * b + a - b := Fin.ext (law.trans eq.symm)
    have : v = quotient a b := by
      rw [quotient, ← h, Fin.mul_assoc, Fin.mul_comm (7 : Felt), unit, Fin.mul_one]
    exact congrArg Fin.val this
  · rintro rfl
    refine ⟨(quotient a b).isLt, ?_⟩
    exact (congrArg Fin.val (product a b)).trans eq

/-- Open entry, or the zero-argument caller with the two fixed constants. -/
inductive Case where
  /-- The open mix function. -/
  | mix (a b : Felt)
  /-- The main function, including its call and inner return. -/
  | caller

/-- Program selects both operands when called through main. -/
def Case.pair : Case → Felt × Felt
  | .mix a b => (a, b)
  | .caller => (1234567, 89)

/-- Input cells of the selected entry. -/
def Case.args : Case → List Sierra.Value
  | .mix a b => [[a], [b]]
  | .caller => []

/-- Function PC relative to the program load address. -/
def Case.offset : Case → Nat
  | .mix .. => 0
  | .caller => 14

/-- Number of instructions before the top-level RET. -/
def Case.steps : Case → Nat
  | .mix .. => 9
  | .caller => 13

/-- Success discriminant, alignment padding and payload in a single Sierra result. -/
def answer (w : Case) : List Sierra.Value :=
  [[0, 0, quotient w.pair.1 w.pair.2]]

open HairyCairoSpec.Math.Field HairyCairoSpec.Source

/-- The complete source expression agrees with the reduced equation on every input. -/
theorem eval_eq (a b : Felt) : FieldMix.eval a.val b.val = some (quotient a b).val := by
  let c := residue .sub (residue .add (residue .mul a.val b.val) a.val) b.val
  let q := (quotient a b).val
  have legal : a.val < modulus ∧ b.val < modulus := ⟨a.isLt, b.isLt⟩
  have hb := Nat.le_of_lt legal.2
  have eq : c = (a.val * b.val + a.val + modulus - b.val) % modulus := by
    simp only [c, residue]
    rw [Nat.mod_add_mod, Nat.add_sub_assoc hb, Nat.mod_add_mod, ← Nat.add_sub_assoc hb]
  have law : Law a.val b.val q := (quotient_iff _ _ _).mpr rfl
  have back : q * 7 % modulus = c := law.2.trans eq.symm
  have div : divide c 7 = some q :=
    (MathField.divide_iff _ _ _).mpr ⟨⟨bounded _ _ _, by decide, by decide⟩, law.1, back⟩
  rw [FieldMix.eval, ite_eq_left legal]
  change (divide c 7).map _ = _
  rw [div, Option.map_some]
  change some (((q * 7 % modulus + modulus - c) % modulus + q) % modulus) = some q
  rw [back, Nat.add_comm c, Nat.add_sub_cancel, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show q < modulus from law.1)]

/-- Independent source interpretation of both entries, including the exact success ABI. -/
def meaning (w : Case) : Option (List Sierra.Value) :=
  let n := match w with
    | .mix a b => FieldMix.eval a.val b.val
    | .caller => FieldMix.main
  n.map fun q => [[0, 0, Felt.ofNat' q]]

theorem caller_inputs : FieldMix.arguments = ((1234567 : Felt).val, (89 : Felt).val) := by decide

theorem meaning_eq (w : Case) : meaning w = some (answer w) := by
  have inputs : (match w with
      | .mix a b => FieldMix.eval a.val b.val
      | .caller => FieldMix.main) = FieldMix.eval w.pair.1.val w.pair.2.val := by
    cases w with
    | mix => rfl
    | caller => simp only [FieldMix.main, caller_inputs, Case.pair]
  unfold meaning
  rw [inputs, eval_eq]
  have encode (f : Felt) : Felt.ofNat' f.val = f :=
    Fin.ext ((Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt f.isLt))
  simp only [Option.map_some, encode, answer]

/-- Admission fixes every source byte. No caller input is selected by a producer. -/
def model : Semantics ByteArray Case (List Sierra.Value) where
  admissible bytes := bytes = FieldMix.text
  possible _ w vs := meaning w = some vs
  honest _ w vs := meaning w = vs
  honest_possible h := h

theorem defined {bytes : ByteArray} (legal : bytes = FieldMix.text) : Defined model bytes :=
  ⟨⟨.caller⟩, legal, fun w => ⟨_, meaning_eq w⟩,
    fun w h => Option.some_ne_none _ ((meaning_eq w).symm.trans h)⟩

private def program : List Instr :=
  let a : CellRef := ⟨.fp, -4⟩
  let b : CellRef := ⟨.fp, -3⟩
  let last : CellRef := ⟨.ap, -1⟩
  let next : CellRef := ⟨.ap, 0⟩
  let push := fun v : Int => Instr.mk (.assertEq next (.imm v)) true
  [⟨.assertEq next (.binOp .mul a (.deref b)), true⟩,
   ⟨.assertEq next (.binOp .add last (.deref a)), true⟩,
   ⟨.assertEq last (.binOp .add next (.deref b)), true⟩,
   ⟨.assertEq last (.binOp .mul next (.imm 7)), true⟩,
   ⟨.assertEq next (.binOp .mul last (.imm 7)), true⟩,
   ⟨.assertEq last (.binOp .add next (.deref ⟨.ap, -3⟩)), true⟩,
   push 0, push 0,
   ⟨.assertEq next (.binOp .add ⟨.ap, -3⟩ (.deref ⟨.ap, -5⟩)), true⟩,
   retInstr, push 1234567, push 89, callInstr (-18), retInstr]

/-- Exact signed words including the negative relative call immediate. -/
def words : List Int := wordsOf program

private def op (i : Fin 14) : Instr := program[i.val]'i.isLt

private def base : Case → Nat
  | .mix .. => 26
  | .caller => 24

private def inner : Case → Nat
  | .mix .. => 26
  | .caller => 28

private def start (w : Case) : Registers := ⟨1 + w.offset, base w, base w⟩

/-- The state whose next instruction returns control to the external runner. -/
def Case.final (w : Case) : Registers :=
  ⟨if w.offset = 0 then 14 else 21, inner w + 9, base w⟩

private def frame (w : Case) : List Felt :=
  let a := w.pair.1
  let b := w.pair.2
  let sum := a * b + a
  let c := sum - b
  let q := quotient a b
  let input := match w with
    | .mix .. => [a, b, 35, 35]
    | .caller => [37, 37, a, b, 24, 21]
  input ++ [a * b, sum, c, q, c, 0, 0, 0, q]

private def cell (ws : List Int) (w : Case) (i : Nat) : Felt :=
  if i ≤ 21 then Felt.ofInt ((0 :: ws)[i]?.getD 0)
  else (frame w)[i - 22]?.getD 0

/-- The parsed bytecode starts at 1. The two saved external pointers
both name the first address after the result. -/
def image (c : V1.Casm) (w : Case) : Array Felt :=
  Array.ofFn fun i : Fin w.final.ap => cell c.bytecode.toList w i.val

private def mem (w : Case) : Memory := fun i =>
  some (if i < w.final.ap then cell words w i else 0)

private abbrev live (w : Case) (s : Registers) : Prop :=
  1 ≤ s.pc ∧ s.pc ≤ 21 ∧ s.ap ≤ w.final.ap ∧ ¬ ((s.pc = 14 ∨ s.pc = 21) ∧ s.fp = base w)

-- One ordinary VM instruction. Spell out the three addresses and values
-- at each step. Each use builds the full Step witness, including its fetch
-- and decode from this particular program image.
local macro "vmStep " ins:term " at " dst:term ", " op0:term ", " op1:term
    " with " values:term " proving " assertion:term : term =>
  `(Step.mk (w := Felt.ofInt (encode (Instr.repr $ins).1)) (i := (Instr.repr $ins).1)
      (o := $values) (dstA := $dst) (op0A := $op0) (op1A := $op1)
      rfl rfl trivial (by rfl) (by rfl) rfl rfl (by rfl) rfl rfl $assertion (by first | rfl | decide) rfl rfl)

-- All nine body instructions are shared by an open frame and the
-- nested callee. Their FP-relative inputs and saved PCs are distinct.
private theorem body (w : Case) :
    let k := inner w
    RunS (mem w) (live w) 9 ⟨1, k, k⟩ ⟨14, k + 9, k⟩ := by
  intro k
  let a := w.pair.1
  let b := w.pair.2
  let sum := a * b + a
  let c := sum - b
  let q := quotient a b
  let saved : Felt := if w.offset = 0 then 35 else 21
  refine .step (t := ⟨2, k + 1, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;> exact vmStep op 0 at k, k - 4, k - 3 with ⟨a * b, a, b, some (a * b)⟩ proving rfl
  refine .step (t := ⟨3, k + 2, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;> exact vmStep op 1 at k + 1, k, k - 4 with ⟨sum, a * b, a, some sum⟩ proving rfl
  refine .step (t := ⟨4, k + 3, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;>
      exact vmStep op 2 at k + 1, k + 2, k - 3 with ⟨sum, c, b, some (c + b)⟩
        proving (congrArg some (CairoPrime.sub_add sum b))
  refine .step (t := ⟨6, k + 4, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;>
      exact vmStep op 3 at k + 2, k + 3, 5 with ⟨c, q, 7, some (q * 7)⟩
        proving (congrArg some (product a b))
  refine .step (t := ⟨8, k + 5, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;>
      exact vmStep op 4 at k + 4, k + 3, 7 with ⟨c, q, 7, some (q * 7)⟩
        proving (congrArg some (product a b))
  refine .step (t := ⟨9, k + 6, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;>
      exact vmStep op 5 at k + 4, k + 5, k + 2 with ⟨c, 0, c, some (0 + c)⟩
        proving (congrArg some (Fin.zero_add c))
  refine .step (t := ⟨11, k + 7, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;> exact vmStep op 6 at k + 6, k - 1, 10 with ⟨0, saved, 0, some 0⟩ proving rfl
  refine .step (t := ⟨13, k + 8, k⟩) (by simp [live, k, Case.final]) ?_ ?_
  · cases w <;> exact vmStep op 7 at k + 7, k - 1, 12 with ⟨0, saved, 0, some 0⟩ proving rfl
  refine .step (by simp [live, k, Case.final]) ?_ (.done _)
  cases w <;> exact vmStep op 8 at k + 8, k + 5, k + 3 with ⟨q, 0, q, some (0 + q)⟩
    proving (congrArg some (Fin.zero_add q))

private theorem trace (w : Case) : RunS (mem w) (live w) w.steps (start w) w.final := by
  cases w with
  | mix a b => exact body (.mix a b)
  | caller =>
    refine .step (t := ⟨17, 25, 24⟩) (by decide) ?_ ?_
    · exact vmStep op 10 at 24, 23, 16 with ⟨1234567, 37, 1234567, some 1234567⟩ proving rfl
    refine .step (t := ⟨19, 26, 24⟩) (by decide) ?_ ?_
    · exact vmStep op 11 at 25, 23, 18 with ⟨89, 37, 89, some 89⟩ proving rfl
    refine .step (t := ⟨1, 28, 28⟩) (by decide) ?_ ?_
    · let rel := Felt.ofInt (-18)
      exact vmStep op 12 at 26, 27, 20 with ⟨24, 21, rel, some rel⟩ proving ⟨rfl, rfl⟩
    refine RunS.append (n := 9) (m := 1) (body .caller) (.step (by decide) ?_ (.done _))
    exact vmStep op 9 at 26, 27, 27 with ⟨24, 21, 21, some 21⟩ proving trivial

private theorem ret (w : Case) : Step (mem w) w.final (V1.Automatic.exit w.final) := by
  cases w with
  | mix a b => exact vmStep op 9 at 24, 25, 25 with ⟨35, 35, 35, some 35⟩ proving trivial
  | caller => exact vmStep op 13 at 22, 23, 23 with ⟨37, 37, 37, some 37⟩ proving trivial

/-- All return PCs in the loaded code segment, and no builtins in this program. -/
def ready (A : Annot) : Bool :=
  A.n == 28 && A.pcOf A.n == 21 &&
    ((List.range 22).all fun pc => V1.Automatic.atReturn A pc == (pc == 14 || pc == 21)) &&
    (List.range A.n).all fun i =>
      (A.comp i).all fun c => decide (c.rcBase = none ∧ c.rcUses = 0)

private theorem across {m : Memory} {P Q : Registers → Prop} {k : Nat} {s t : Registers}
    (h : RunS m P k s t) (stop : ¬ Q t) :
    ∀ i u, RunS m Q i s u → P u ∨ u = t := by
  induction h with
  | done =>
    intro i u r
    cases r with
    | done => exact .inr rfl
    | step inside => exact (stop inside).elim
  | step inside hs _ ih =>
    intro i u r
    cases r with
    | done => exact .inl inside
    | step _ next rest =>
      cases V1.Automatic.uniqueStep hs next
      exact ih stop _ _ rest

private theorem path {A : Annot} (ok : ready A) (w : Case) :
    V1.Automatic.Path A (mem w) (start w).fp w.steps (start w) w.final := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨-, len⟩, rets⟩, ranges⟩ := ok
  have retPc : ∀ pc, pc ≤ 21 → (A.RetPc 1 pc ↔ pc = 14 ∨ pc = 21) := by
    intro pc hp
    have hit := List.all_eq_true.mp rets pc (List.mem_range.mpr (Nat.lt_succ_of_le hp))
    rw [← V1.Automatic.atReturn_iff]
    simp [beq_iff_eq.mp hit]
  have last : A.RetPc 1 w.final.pc := by
    apply (retPc _ (by cases w <;> simp [Case.final, Case.offset])).mpr
    cases w <;> simp [Case.final, Case.offset]
  refine ⟨RunS.mono ?_ (trace w), last, rfl, ?_⟩
  · intro u hu
    exact ⟨.inl ⟨hu.1, by have := hu.2.1; omega⟩, fun h =>
      hu.2.2.2 ⟨(retPc _ hu.2.1).mp h.1, h.2⟩⟩
  intro i u hr
  have stop : ¬ A.Live (mem w) false 1 (start w).fp w.final := fun h => h.2 ⟨last, rfl⟩
  have bound : w.final.ap < 2^64 := by cases w <;> simp [Case.final, inner]
  constructor
  · rcases across (trace w) stop i u hr with hu | rfl
    · exact Nat.lt_of_le_of_lt hu.2.2.1 bound
    · exact bound
  intro j c _ hj hc ref off hb
  have g := List.all_eq_true.mp ranges j (List.mem_range.mpr hj)
  simp only [hc, Option.all_some, decide_eq_true_eq] at g
  rw [g.1] at hb
  contradiction

private structure Frame (A : Annot) (m : Memory) (ws : List Int) (s : Registers) (w : Case) : Prop where
  path : V1.Automatic.Path A m s.fp w.steps s w.final
  loaded : Loaded m 1 ws
  params : (paramCells w.args.flatten.length).eval m s = some w.args.flatten
  result : (stackRef 3).eval m w.final = some (answer w).flatten
  ret : Loaded m w.final.pc retInstr.words
  savedFrame : m (w.final.fp - 2) = some (Felt.ofNat' w.final.ap)
  savedPc : m (w.final.fp - 1) = some (Felt.ofNat' w.final.ap)
  last : Step m w.final (V1.Automatic.exit w.final)

private theorem completeFrame {A : Annot} (ok : ready A) (w : Case) :
    Frame A (mem w) words (start w) w := by
  refine ⟨path ok w, ?_, ?_, ?_, ?_, ?_, ?_, ret w⟩
  · intro i hi
    have count : words.length = 21 := rfl
    have fit : 21 < w.final.ap := by cases w <;> simp [Case.final, inner]
    simp only [mem, cell, ite_eq_left (show 1 + i < w.final.ap by omega),
      ite_eq_left (show 1 + i ≤ 21 by omega)]
    rw [Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_eq_getElem hi]
    rfl
  · cases w <;> rfl
  · cases w <;> rfl
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    cases w <;> rfl
  · cases w <;> rfl
  · cases w <;> rfl

/-- Artifact conditions used for the concrete machine witness. A valid
layout on its own does not confer semantic typing or source provenance. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report) where
  /-- The two-argument entry point. -/
  mix : SFunc
  /-- Its zero-argument caller. -/
  caller : SFunc
  /-- The parsed program has precisely these functions. -/
  funcs : p.funcs = [mix, caller]
  /-- Exact Sierra and CASM locations for both functions. -/
  locations : mix.entry = 0 ∧ caller.entry = 22 ∧ cert.entries = [some 0, some 14]
  /-- All machine words and the absence of any hint language. -/
  code : c.bytecode.toList = words ∧ c.hints = []
  /-- Checked return locations and builtin restrictions. -/
  annotations : ready (annotOf p c cert md r.envs)

/-- Bind both entries to this exact machine code and annotation. -/
def layout (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report) :
    Except String (Layout p c cert md r) := do
  match hs : p.funcs with
  | [f, g] =>
    if loc : f.entry = 0 ∧ g.entry = 22 ∧ cert.entries = [some 0, some 14] then
      if bytes : c.bytecode.toList = words ∧ c.hints = [] then
        if shape : ready (annotOf p c cert md r.envs) then return ⟨f, g, hs, loc, bytes, shape⟩
        else throw "return PCs or unexpected builtin"
      else throw "machine code or hints"
    else throw "entry points"
  | _ => throw "function count"

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- The requested function in the actual artifact. -/
def Layout.function (l : Layout p c cert md r) : Case → SFunc
  | .mix .. => l.mix
  | .caller => l.caller

private theorem Layout.entry (l : Layout p c cert md r) (w : Case) :
    (l.function w, some w.offset) ∈ p.funcs.zip cert.entries := by
  rw [l.funcs, l.locations.2.2]
  cases w <;> simp [Layout.function, Case.offset]

private theorem Layout.evidence (l : Layout p c cert md r) (w : Case) :
    let m := V1.Automatic.memoryAt (image c w)
    let s := V1.Automatic.start c w.offset w.args
    V1.Automatic.Run p c cert md r (l.function w) w.args m 1 s w.final ∧
      Frame (annotOf p c cert md r.envs) m c.bytecode.toList s w := by
  intro m s
  have len : c.bytecode.size = 21 := by rw [← Array.length_toList, l.code.1]; rfl
  have first : s = start w := by
    unfold s V1.Automatic.start
    rw [len]
    cases w <;> rfl
  have same : m = mem w := by
    funext i
    simp only [m, V1.Automatic.memoryAt, image, l.code.1, Array.getElem?_ofFn, mem]
    by_cases h : i < w.final.ap <;> simp only [h, ↓reduceDIte, ↓reduceIte] <;> rfl
  have f : Frame (annotOf p c cert md r.envs) m c.bytecode.toList s w := by
    rw [same, first, l.code.1]
    exact completeFrame l.annotations w
  exact ⟨⟨⟨w.offset, l.entry w, rfl⟩, f.loaded, by rw [len]; decide, fun _ => rfl,
    rfl, f.params, f.path.ret, f.path.frame, false, w.steps, f.path.steps,
    fun i u hr => (f.path.safe i u hr).1,
    fun i u j comp hr => (f.path.safe i u hr).2 j comp⟩, f⟩

/-- Actual machine run through RET and the exact three cells before it. -/
theorem Layout.execute (l : Layout p c cert md r) (w : Case) :
    let m := V1.Automatic.memoryAt (image c w)
    let s := V1.Automatic.start c w.offset w.args
    V1.Automatic.Run p c cert md r (l.function w) w.args m 1 s w.final ∧
      Casm.Run m (w.steps + 1) s (V1.Automatic.exit w.final) ∧
      (stackRef 3).eval m w.final = some (answer w).flatten := by
  obtain ⟨machine, f⟩ := l.evidence w
  exact ⟨machine, V1.Automatic.finish f.path.steps f.last, f.result⟩

/-- The checked layout and semantic typing of the same parsed function pair. -/
structure Verified (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) where
  /-- Actual automatic checker report for these inputs. -/
  r : Report
  /-- Whole-program semantic and backend acceptance. -/
  accepted : V1.Automatic.check p c cert md = .ok r
  /-- Exact frame, instruction and entry locations. -/
  layout : Layout p c cert md r
  /-- All ordered pairs of field inputs are admissible. -/
  openArgs : V1.Automatic.inputDomains p layout.mix = some [TypedFlow.scalar .field, TypedFlow.scalar .field]
  /-- The caller takes no implicit or explicit arguments. -/
  closedArgs : V1.Automatic.inputDomains p layout.caller = some []
  /-- The success tag, padding and payload form exactly one value. -/
  shape : ∀ w, (V1.Automatic.outputDomains p (layout.function w)).map (·.map (·.cells.length)) = some [3]

/-- Enforce both signatures before consuming any execution theorem. -/
def verify (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta := {}) : Except String (Verified p c cert md) := do
  let ⟨r, ok⟩ ← V1.Automatic.attach (V1.Automatic.check p c cert md)
  let l ← layout p c cert md r
  if ins : V1.Automatic.inputDomains p l.mix = some [TypedFlow.scalar .field, TypedFlow.scalar .field] ∧
      V1.Automatic.inputDomains p l.caller = some [] then
    if outs : (V1.Automatic.outputDomains p l.mix).map (·.map (·.cells.length)) = some [3] ∧
        (V1.Automatic.outputDomains p l.caller).map (·.map (·.cells.length)) = some [3] then
      return ⟨r, ok, l, ins.1, ins.2, by intro w; cases w; exact outs.1; exact outs.2⟩
    else throw "expected one three-cell result at both entries"
  else throw "expected a pair of fields and a closed caller"

/-- No precondition restricts either field operand. -/
theorem Verified.admits (v : Verified p c cert md) (w : Case) :
    V1.Automatic.Admissible p (v.layout.function w) w.args := by
  cases w with
  | mix a b => exact ⟨_, v.openArgs, .cons (.cons trivial .nil) (.cons (.cons trivial .nil) .nil)⟩
  | caller => exact ⟨_, v.closedArgs, .nil⟩

/-- Match the typed evaluation to the independent result via the constructed stack. -/
theorem Verified.value (v : Verified p c cert md) (w : Case) :
    V1.Automatic.evaluate p md (v.layout.function w) w.args = .ok (answer w) := by
  obtain ⟨machine, _, stack⟩ := v.layout.execute w
  exact (V1.Automatic.evaluate_iff_stack (vs := answer w) v.accepted (v.admits w)
    machine (v.shape w)).mpr stack

/-- The actual named frame is live until its final, enabled RET. This evidence
also supplies V1.Automatic.Execution.progress at every prefix, including the inner RET. -/
theorem Verified.execution (v : Verified p c cert md) (w : Case) :
    V1.Automatic.Execution p c cert md (v.layout.function w) w.args (image c w)
      w.steps (answer w) v.r w.offset w.final := by
  obtain ⟨machine, f⟩ := v.layout.evidence w
  exact ⟨v.accepted, v.value w, v.layout.entry w, machine, f.path.steps, f.result, f.ret,
    f.savedFrame, f.savedPc, f.last⟩

/-- Every returning run under the same backend premises has the identical
success marker, padding and payload and restores the same frame. -/
theorem Verified.all_runs (v : Verified p c cert md) (w : Case)
    {m : Memory} {addr : Nat} {s t : Registers}
    (run : V1.Automatic.Run p c cert md v.r (v.layout.function w) w.args m addr s t) :
    (stackRef 3).eval m t = some (answer w).flatten ∧ t.fp = s.fp :=
  V1.Automatic.check_evaluated_sound v.accepted (v.value w) run

/-- Construct the actual run, count the final RET, and recover a unique
canonical solution to the natural-number equation directly from the stack. -/
theorem Verified.total (v : Verified p c cert md) (w : Case) :
    let m := V1.Automatic.memoryAt (image c w)
    let s := V1.Automatic.start c w.offset w.args
    let a := w.pair.1.val
    let b := w.pair.2.val
    Casm.Run m (w.steps + 1) s (V1.Automatic.exit w.final) ∧
      ∃ q, ((stackRef 3).eval m w.final).map (·.map Fin.val) = some [0, 0, q] ∧
        Law a b q ∧ ∀ other, Law a b other → other = q := by
  intro m s a b
  have e := v.execution w
  refine ⟨V1.Automatic.finish e.stepsToReturn e.last, (quotient w.pair.1 w.pair.2).val,
    ?_, (quotient_iff _ _ _).mpr rfl, fun other => (quotient_iff _ _ other).mp⟩
  unfold m
  rw [(v.all_runs w e.machine).1]
  rfl

end HairyCairoChecker.Source.CompiledField
