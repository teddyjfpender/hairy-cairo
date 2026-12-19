import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # A complete unmetered unsigned-add run

The body uses the same two instruction builders as the standalone proofs.
Here they reference the incoming stack, jump to the real epilogue, and
run at address one in the entire parsed image, through the final RET.
-/

namespace HairyCairoChecker.Source.CompiledAdd

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1

/-- Explicit range pointer followed by the two summands. -/
def inputs (x y : Felt) : List Sierra.Value := [[128], [x], [y]]

/-- The incremented range pointer and the result tuple. -/
def answer (n : Nat) (x y : Felt) : List Sierra.Value :=
  [[129], [Felt.ofNat' ((x.val + y.val) % n), if x.val + y.val < n then 0 else 1]]

/-- Instructions before the top-level RET. -/
def steps (n : Nat) (x y : Felt) : Nat := if x.val + y.val < n then 7 else 8

private def tail (off bit : Int) : List Instr :=
  [⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -5⟩ (.imm 1)), true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, off⟩), true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.imm bit), true⟩, retInstr]

private def program (n : Nat) (wide : Bool) : List Instr :=
  let r : CellRef := ⟨.fp, -5⟩
  let a : CellRef := ⟨.fp, -4⟩
  let b : CellRef := ⟨.fp, -3⟩
  (if wide then u128AddCode r 0 a b 17 ++ [⟨.addAp (.imm 1), false⟩] ++ tail (-3) 0
    else smallAddCode n r 0 a b 18 ++ tail (-2) 0) ++ tail (-2) 1

/-- Machine words for the complete function, with both returns. -/
def words (n : Nat) (wide : Bool) : List Int := wordsOf (program n wide)

private def size (wide : Bool) : Nat := if wide then 23 else 24

private theorem size_eq (n : Nat) (wide : Bool) : (words n wide).length = size wide := by
  cases wide <;> rfl

private def returned (wide carry : Bool) : Registers :=
  ⟨if carry then size wide else size wide - 6, size wide + 12, size wide + 6⟩

/-- State immediately before the top-level RET. -/
def final (n : Nat) (wide : Bool) (x y : Felt) : Registers :=
  returned wide (decide (n ≤ x.val + y.val))

private def cell (ws : List Int) (wide carry : Bool) (x y z rc : Felt) (a : Nat) : Felt :=
  if a = 128 then rc
  else if a ≤ size wide then Felt.ofInt ((0 :: ws)[a]?.getD 0)
  else
    let saved := Felt.ofNat' (size wide + 12)
    let temp := if carry then [0, x + y, z] else if wide then [1, z, 0] else [1, rc, z]
    let frame := [128, x, y, saved, saved] ++ temp ++ [129, z, if carry then 1 else 0]
    frame[a - (size wide + 1)]?.getD 0

private def shifted (n : Nat) (z : Felt) := z + Felt.ofInt (2^128 - (n : Int))

/-- Immutable finite memory, including the explicit cell at address 128. -/
def image (c : V1.Casm) (n : Nat) (wide : Bool) (x y : Felt) : Array Felt :=
  let z := Felt.ofNat' ((x.val + y.val) % n)
  let carry := decide (n ≤ x.val + y.val)
  let rc := if carry || wide then z else shifted n z
  Array.ofFn fun a : Fin 129 => cell c.bytecode.toList wide carry x y z rc a.val

private def mem (n : Nat) (wide carry : Bool) (x y z rc : Felt) : Memory :=
  fun a => some (if a < 129 then cell (words n wide) wide carry x y z rc a else 0)

private abbrev live (wide : Bool) (s : Registers) : Prop :=
  1 ≤ s.pc ∧ s.pc < size wide ∧ s.pc ≠ size wide - 6 ∧
    s.fp = size wide + 6 ∧ s.ap ≤ size wide + 12

-- One ordinary VM instruction. Spell out the three addresses and values
-- at each step. Each use builds the full Step witness, including its fetch
-- and decode from this particular program image.
local macro "vmStep " ins:term " at " dst:term ", " op0:term ", " op1:term
    " with " values:term " proving " assertion:term : term =>
  `(Step.mk (w := Felt.ofInt (encode (Instr.repr $ins).1)) (i := (Instr.repr $ins).1)
      (o := $values) (dstA := $dst) (op0A := $op0) (op1A := $op1)
      rfl rfl trivial (by rfl) (by rfl) rfl rfl (by rfl) rfl rfl $assertion rfl rfl rfl)

-- Every small width has the same instruction headers. The header can
-- therefore come from the 8-bit instance, while each immediate must
-- independently match the current image through the named op1 address.
private def narrowOp (i : Fin 16) : Instr := (program 256 false)[i.val]'i.isLt
private def wideOp (i : Fin 15) : Instr := (program (2^128) true)[i.val]'i.isLt

-- At either exit, store the next pointer, result and carry bit.
private def store (wide carry : Bool) : Registers :=
  ⟨(returned wide carry).pc - 5, size wide + 9, size wide + 6⟩

private theorem epilogue (n : Nat) (wide carry : Bool) (x y z rc : Felt) :
    RunS (mem n wide carry x y z rc) (live wide) 3
      (store wide carry) (returned wide carry) := by
  let p := (store wide carry).pc
  let k := size wide
  let saved := Felt.ofNat' (k + 12)
  let v : Felt := if carry then 1 else 0
  refine .step (t := ⟨p + 2, k + 10, k + 6⟩) (by cases wide <;> cases carry <;> decide) ?_
    (.step (t := ⟨p + 3, k + 11, k + 6⟩) (by cases wide <;> cases carry <;> decide) ?_
      (.step (by cases wide <;> cases carry <;> decide) ?_ (.done _)))
  · cases wide <;> cases carry <;>
      exact vmStep narrowOp 8 at k + 9, k + 1, p + 1 with ⟨129, 128, 1, some 129⟩ proving rfl
  · cases wide <;> cases carry
    case true.false =>
      exact vmStep wideOp 8 at k + 10, k + 5, k + 7 with ⟨z, saved, z, some z⟩ proving rfl
    all_goals
      exact vmStep narrowOp 9 at k + 10, k + 5, k + 8 with ⟨z, saved, z, some z⟩ proving rfl
  · cases wide <;> cases carry <;>
      exact vmStep narrowOp 10 at k + 11, k + 5, p + 4 with ⟨v, saved, v, some v⟩ proving rfl

private theorem ret (n : Nat) (wide carry : Bool) (x y z rc : Felt) :
    Step (mem n wide carry x y z rc) (returned wide carry) (Automatic.exit (returned wide carry)) := by
  let k := size wide
  let a := Felt.ofNat' (k + 12)
  cases wide <;> cases carry <;>
    exact vmStep retInstr at k + 4, k + 5, k + 5 with ⟨a, a, a, some a⟩ proving trivial

private def entry (wide : Bool) : Registers := ⟨1, size wide + 6, size wide + 6⟩

private def middle (wide carry : Bool) : Registers :=
  ⟨if carry then 4 else if wide then 9 else 10, size wide + 8, size wide + 6⟩

-- The two layouts reverse the order of the conditional and the addition.
private theorem first (n : Nat) (wide carry : Bool) (x y z rc : Felt)
    (plain : carry = false → z = x + y) :
    RunS (mem n wide carry x y z rc) (live wide) 2 (entry wide) (middle wide carry) := by
  let flag : Felt := if carry then 0 else 1
  cases wide
  · refine .step (t := ⟨if carry then 3 else 9, 31, 30⟩) (by decide) ?_
      (.step (by cases carry <;> decide) ?_ (.done _))
    · cases carry <;>
        exact vmStep narrowOp 0 at 30, 29, 2 with ⟨flag, 36, 8, none⟩ proving trivial
    · cases carry
      · rw [plain rfl]
        exact vmStep narrowOp 5 at 32, 26, 27 with ⟨x + y, x, y, some (x + y)⟩ proving rfl
      · exact vmStep narrowOp 1 at 31, 26, 27 with ⟨x + y, x, y, some (x + y)⟩ proving rfl
  · refine .step (t := ⟨2, 30, 29⟩) (by decide) ?_ (.step (by decide) ?_ (.done _))
    · cases carry
      case' false => rw [plain rfl]
      all_goals exact vmStep wideOp 0 at 30, 25, 26 with ⟨x + y, x, y, some (x + y)⟩ proving rfl
    · cases carry <;>
        exact vmStep wideOp 1 at 29, 28, 3 with ⟨flag, 35, 7, none⟩ proving trivial

private theorem ordinary (n : Nat) (wide : Bool) (x y : Felt) :
    let z := x + y
    let rc := if wide then z else shifted n z
    RunS (mem n wide false x y z rc) (live wide) 7 (entry wide) (returned wide false) := by
  intro z rc
  have beginPath := first n wide false x y z rc (fun _ => rfl)
  refine RunS.append (n := 2) (m := 5) beginPath ?_
  refine RunS.append (n := 2) (m := 3) ?_ (epilogue n wide false x y z rc)
  cases wide
  · refine .step (t := ⟨12, 33, 30⟩) (by decide) ?_ (.step (by decide) ?_ (.done _))
    · exact vmStep narrowOp 6 at 31, 32, 11 with
        ⟨rc, z, Felt.ofInt (2^128 - (n : Int)), some rc⟩ proving rfl
    · exact vmStep narrowOp 7 at 31, 25, 128 with ⟨rc, 128, rc, some rc⟩ proving rfl
  · refine .step (t := ⟨10, 31, 29⟩) (by decide) ?_ (.step (by decide) ?_ (.done _))
    · exact vmStep wideOp 5 at 30, 24, 128 with ⟨z, 128, z, some z⟩ proving rfl
    · exact vmStep wideOp 6 at 28, 28, 11 with ⟨35, 35, 1, some 1⟩ proving trivial

private theorem overflow (n : Nat) (wide : Bool) (x y z : Felt)
    (limit : wide = true → n = 2^128) (wrap : z + Felt.ofInt n = x + y) :
    RunS (mem n wide true x y z z) (live wide) 8 (entry wide) (returned wide true) := by
  let k := size wide
  refine RunS.append (n := 2) (m := 6) (first n wide true x y z z (by simp)) ?_
  refine RunS.append (n := 3) (m := 3) ?_ (epilogue n wide true x y z z)
  refine .step (t := ⟨6, k + 9, k + 6⟩) (by cases wide <;> decide) ?_
    (.step (t := ⟨7, k + 9, k + 6⟩) (by cases wide <;> decide) ?_
      (.step (by cases wide <;> decide) ?_ (.done _)))
  · cases wide
    · exact vmStep narrowOp 2 at k + 7, k + 8, 5 with
        ⟨x + y, z, Felt.ofInt n, some (z + Felt.ofInt n)⟩ proving (congrArg some wrap)
    · have eq := limit rfl
      subst n
      exact vmStep wideOp 2 at k + 7, k + 8, 5 with
        ⟨x + y, z, Felt.ofInt (2^128), some (z + Felt.ofInt (2^128))⟩ proving (congrArg some wrap)
  · cases wide <;>
      exact vmStep narrowOp 3 at k + 8, k + 1, 128 with ⟨z, 128, z, some z⟩ proving rfl
  · let a := Felt.ofNat' (k + 12)
    let d := Felt.ofNat' (k - 12)
    cases wide <;>
      exact vmStep narrowOp 4 at k + 5, k + 5, 8 with ⟨a, a, d, some d⟩ proving trivial

-- The only range-check use in this fragment reads one cell via [fp-5].
-- Check all annotations, including zero-length statements at shared PCs.
private def builtin (c : Compiled) : Bool :=
  decide (c.rcBase = some (⟨.fp, -5⟩, 0) ∧ c.rcUses = 1)

/-- Check both RET locations and every annotated range-check obligation. -/
def ready (A : Annot) (wide : Bool) : Bool :=
  A.pcOf A.n == size wide && (A.comp 0).any builtin &&
    ((List.range (size wide + 1)).all fun pc =>
      Automatic.atReturn A pc == (pc == size wide || pc == size wide - 6)) &&
    (List.range A.n).all fun i => (A.comp i).all fun c =>
      builtin c || decide (c.rcBase = none ∧ c.rcUses = 0)

/-- Exact decoded bytecode, entry, return boundaries and range obligations.
Semantic acceptance and input types are checked separately. -/
def ValidLayout (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (r : Report)
    (f : SFunc) (n : Nat) (wide : Bool) : Bool :=
  decide (0 < n ∧ n ≤ 2^128 ∧ (wide = true → n = 2^128)) &&
    decide (c.bytecode.toList = words n wide) &&
    (Automatic.entryOf p cert f).any (fun e => e.val == 0) &&
    ready (annotOf p c cert {} r.envs) wide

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
      cases Automatic.uniqueStep hs next
      exact ih stop _ _ rest

private theorem path {A : Annot} {n k : Nat} {wide carry : Bool} {x y z rc : Felt}
    (ok : ready A wide) (bound : rc.val < 2^128)
    (run : RunS (mem n wide carry x y z rc) (live wide) k (entry wide) (returned wide carry)) :
    Automatic.Path A (mem n wide carry x y z rc) (entry wide).fp k
      (entry wide) (returned wide carry) := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨len, -⟩, rets⟩, ranges⟩ := ok
  have retPc : ∀ pc, pc ≤ size wide → (A.RetPc 1 pc ↔ pc = size wide ∨ pc = size wide - 6) := by
    intro pc hp
    have hit := List.all_eq_true.mp rets pc (List.mem_range.mpr (Nat.lt_succ_of_le hp))
    rw [← Automatic.atReturn_iff]
    simp [beq_iff_eq.mp hit]
  have last : A.RetPc 1 (returned wide carry).pc := by
    apply (retPc _ (by cases wide <;> cases carry <;> decide)).mpr
    cases wide <;> cases carry <;> decide
  refine ⟨RunS.mono ?_ run, last, rfl, ?_⟩
  · intro u hu
    obtain ⟨lo, hi, away, -⟩ := hu
    exact ⟨.inl ⟨lo, by omega⟩, fun h =>
      ((retPc _ (Nat.le_of_lt hi)).mp h.1).elim (Nat.ne_of_lt hi) away⟩
  intro i u hr
  have stop : ¬ A.Live (mem n wide carry x y z rc) false 1 (entry wide).fp (returned wide carry) :=
    fun hl => hl.2 ⟨last, rfl⟩
  have frame : u.fp = size wide + 6 ∧ u.ap ≤ size wide + 12 := by
    rcases across run stop i u hr with hu | rfl
    · exact hu.2.2.2
    · exact ⟨rfl, Nat.le_refl _⟩
  have sizeBound : size wide + 12 < 2^64 := by cases wide <;> decide
  refine ⟨Nat.lt_of_le_of_lt frame.2 sizeBound, ?_⟩
  intro j c _ hj hc ref off hb p hp l hl v hv
  have g := List.all_eq_true.mp ranges j (List.mem_range.mpr hj)
  simp only [hc, Option.all_some, builtin, Bool.or_eq_true, decide_eq_true_eq] at g
  rcases g with ⟨base, uses⟩ | ⟨base, _⟩
  · rw [base] at hb
    cases hb
    have read : CellRef.read (mem n wide carry x y z rc) u ⟨.fp,-5⟩ = some 128 := by
      simp only [CellRef.read, CellRef.addr, Registers.base, frame.1]
      cases wide <;> rfl
    rw [read] at hp
    cases hp
    have : l = 0 := by omega
    subst l
    change some rc = some v at hv
    cases hv
    exact bound
  · rw [base] at hb
    contradiction

-- Collect the facts that concern a single concrete frame before invoking
-- the generic typing and simulation theorems.
private structure Frame (A : Annot) (m : Memory) (ws : List Int) (k : Nat)
    (s t : Registers) (args vs : List Felt) : Prop where
  path : Automatic.Path A m s.fp k s t
  loaded : Loaded m 1 ws
  params : (paramCells 3).eval m s = some args
  result : (stackRef 3).eval m t = some vs
  ret : Loaded m t.pc retInstr.words
  savedFrame : m (t.fp - 2) = some (Felt.ofNat' t.ap)
  savedPc : m (t.fp - 1) = some (Felt.ofNat' t.ap)
  last : Step m t (Automatic.exit t)

private theorem frame {A : Annot} {n k : Nat} {wide carry : Bool} {x y z rc : Felt}
    (ok : ready A wide) (bound : rc.val < 2^128)
    (run : RunS (mem n wide carry x y z rc) (live wide) k (entry wide) (returned wide carry)) :
    Frame A (mem n wide carry x y z rc) (words n wide) k (entry wide) (returned wide carry)
      [128, x, y] [129, z, if carry then 1 else 0] := by
  refine ⟨path ok bound run, ?_, ?_, ?_, ?_, ?_, ?_, ret _ _ _ _ _ _ _⟩
  · intro i hi
    have h := size_eq n wide
    have bound : size wide < 128 := by cases wide <;> decide
    simp only [mem, cell, ite_eq_left (show 1 + i < 129 by omega),
      ite_eq_right (show ¬ 1 + i = 128 by omega), ite_eq_left (show 1 + i ≤ size wide by omega)]
    rw [Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_eq_getElem hi]
    rfl
  · cases wide <;> rfl
  · cases wide <;> cases carry <;> rfl
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    cases wide <;> cases carry <;> rfl
  · cases wide <;> rfl
  · cases wide <;> rfl

private theorem image_eq {c : V1.Casm} {n : Nat} {wide : Bool} (x y : Felt)
    (eq : c.bytecode.toList = words n wide) :
    let z := Felt.ofNat' ((x.val + y.val) % n)
    let carry := decide (n ≤ x.val + y.val)
    let rc := if carry || wide then z else shifted n z
    Automatic.memoryAt (image c n wide x y) = mem n wide carry x y z rc := by
  intro z carry rc
  funext a
  simp only [Automatic.memoryAt, image, eq, Array.getElem?_ofFn, mem]
  by_cases h : a < 129 <;> simp only [h, ↓reduceDIte, ↓reduceIte] <;> rfl

private theorem completeFrame {A : Annot} {c : V1.Casm} {n : Nat} {wide : Bool}
    (ok : ready A wide) (eq : c.bytecode.toList = words n wide)
    (fits : n ≤ 2^128) (limit : wide = true → n = 2^128)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    Frame A (Automatic.memoryAt (image c n wide x y)) c.bytecode.toList (steps n x y)
      (Automatic.start c 0 (inputs x y)) (final n wide x y) (inputs x y).flatten
      (answer n x y).flatten := by
  have len : c.bytecode.size = size wide := by
    rw [← Array.length_toList, eq, size_eq]
  have start : Automatic.start c 0 (inputs x y) = entry wide := by
    unfold Automatic.start
    rw [len]
    cases wide <;> rfl
  rw [image_eq x y eq, eq, start]
  have big : 2^128 + 2^128 < PRIME := by decide
  have sum : (x + y).val = x.val + y.val := Felt.val_add_of_lt (by omega)
  obtain ⟨small, join⟩ := Math.Unsigned.add_spec hx hy
  simp only [Math.Unsigned.addMod, decide_eq_true_eq] at small join
  let z := Felt.ofNat' ((x.val + y.val) % n)
  have residue : z.val = (x.val + y.val) % n := MathUnsigned.read_nat small (by omega)
  by_cases low : x.val + y.val < n
  · have plain : Felt.ofNat' ((x.val + y.val) % n) = x + y := by
      change z = x + y
      exact Fin.ext (by rw [residue, Nat.mod_eq_of_lt low, sum])
    have bound : (if wide then x + y else shifted n (x + y)).val < 2^128 := by
      split
      · omega
      · unfold shifted
        rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    simp only [steps, low, ite_true, final, decide_eq_false (Nat.not_le_of_lt low),
      Bool.false_or, answer, plain]
    exact frame ok bound (ordinary n wide x y)
  · have ge := Nat.le_of_not_gt low
    rw [ite_eq_left ge] at join
    have wrap : z + Felt.ofInt n = x + y := by
      apply Fin.ext
      rw [Felt.val_add, residue, Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega), sum, ← join]
    simp only [steps, low, ite_false, final, decide_eq_true ge, Bool.true_or, ite_true, answer]
    exact frame ok (show z.val < 2^128 by omega) (overflow n wide x y z limit wrap)

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {r : Report} {f : SFunc}
  {n : Nat} {wide : Bool}

private theorem evidence (ok : ValidLayout p c cert r f n wide)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    let m := Automatic.memoryAt (image c n wide x y)
    let s := Automatic.start c 0 (inputs x y)
    let t := final n wide x y
    (f, some 0) ∈ p.funcs.zip cert.entries ∧
      Automatic.Run p c cert {} r f (inputs x y) m 1 s t ∧
      Frame (annotOf p c cert {} r.envs) m c.bytecode.toList (steps n x y) s t
        (inputs x y).flatten (answer n x y).flatten := by
  intro m s t
  simp only [ValidLayout, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨-, fits, limit⟩, eq⟩, he⟩, shape⟩ := ok
  obtain ⟨⟨e, h⟩, _, zero⟩ := (Option.any_eq_true _ _).mp he
  change (e == 0) = true at zero
  rw [beq_iff_eq] at zero
  subst e
  have body := completeFrame shape eq fits limit x y hx hy
  have bound : 1 + c.bytecode.size < 2^64 := by
    rw [← Array.length_toList, eq, size_eq]
    cases wide <;> decide
  exact ⟨h, ⟨⟨0, h, rfl⟩, body.loaded, bound, fun _ => rfl, rfl, body.params,
    body.path.ret, body.path.frame, false, steps n x y, body.path.steps,
    fun i u hr => (body.path.safe i u hr).1,
    fun i u j comp hr => (body.path.safe i u hr).2 j comp⟩, body⟩

/-- Construct a complete execution for every bounded operand pair. The returned
stack is read in the original frame. The count includes the final RET. -/
theorem execute (ok : ValidLayout p c cert r f n wide)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    let m := Automatic.memoryAt (image c n wide x y)
    let s := Automatic.start c 0 (inputs x y)
    let t := final n wide x y
    Automatic.Run p c cert {} r f (inputs x y) m 1 s t ∧
      Casm.Run m (steps n x y + 1) s (Automatic.exit t) ∧
      (stackRef 3).eval m t = some (answer n x y).flatten := by
  obtain ⟨_, machine, body⟩ := evidence ok x y hx hy
  exact ⟨machine, Automatic.finish body.path.steps body.last, body.result⟩

/-- Package the same trace as an execution of a checked and evaluated function.
In particular, this makes Automatic.Execution.progress available at every prefix. -/
theorem execution (ok : ValidLayout p c cert r f n wide)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    ∀ vs, Automatic.check p c cert {} = .ok r →
      Automatic.evaluate p {} f (inputs x y) = .ok vs →
      Automatic.Execution p c cert {} f (inputs x y) (image c n wide x y) (steps n x y)
        vs r 0 (final n wide x y) := by
  intro vs accepted evaluated
  obtain ⟨he, machine, body⟩ := evidence ok x y hx hy
  exact ⟨accepted, evaluated, he, machine, body.path.steps,
    (Automatic.check_evaluated_sound accepted evaluated machine).1, body.ret,
    body.savedFrame, body.savedPc, body.last⟩

end HairyCairoChecker.Source.CompiledAdd
