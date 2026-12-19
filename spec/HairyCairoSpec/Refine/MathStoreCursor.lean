import HairyCairoSpec.Math.StoreCursor
import HairyCairoSpec.Refine.MathStore

/-! # A physical store for each admitted cursor expression

Existence uses the particular input operands, signed offsets and immediate
chosen at the site. The universal result holds for any successful run,
including runs on arbitrary immutable memory and different register files.
-/

namespace HairyCairoSpec.Refine.MathStoreCursor

open HairyCairoSpec.Math.StoreCursor Casm Sierra

/-- The actual frame or stack reference. -/
def location : Slot → CellRef
  | .frame i => ⟨.fp, i⟩
  | .stack i => ⟨.ap, i⟩

/-- Operand supplying the base address. -/
def source : Access → Slot
  | .cell r | .literal r _ => r
  | .indexed f _ => .frame f

/-- Sierra references in the input environment. -/
def refs : Access → List RefExpr
  | .cell r => [[.deref (location r)]]
  | .literal r k => [[.binOp .add (location r) (.imm k)]]
  | .indexed f i => [[.binOp .add ⟨.fp,f⟩ (.deref ⟨.ap,i⟩)]]

/-- The stack write implied by the expression. -/
def instruction (a : Access) : Instr :=
  let rhs := match a with
    | .cell r => ResOperand.deref (location r)
    | .literal r k => .binOp .add (location r) (.imm k)
    | .indexed f i => .binOp .add ⟨.fp,f⟩ (.deref ⟨.ap,i⟩)
  ⟨.assertEq ⟨.ap,0⟩ rhs, true⟩

/-- The output is the newly written topmost cell. -/
def fragment (a : Access) : Compiled :=
  ⟨[instruction a], [⟨.fallthrough, 1, 1, [stackRef 1]⟩], 0, none⟩

variable {a : Access} {r : Slot} {b d : Nat} {mem : Memory} {s t : Registers}

private theorem offset (h : r.fits) : offsetOk (location r).offset = true := by
  cases r <;> simp [location, Slot.fits, offsetOk] at * <;>
    exact ⟨decide_eq_true h.1, decide_eq_true (by omega)⟩

private theorem source_fit (h : Fits a) : (source a).fits := by
  cases a with
  | cell _ => exact h
  | literal _ _ | indexed _ _ => exact h.1

private theorem valid (fit : Fits a) : (instruction a).valid = true := by
  cases a with
  | cell r =>
    change (offsetOk 0 && (offsetOk (-1) && (offsetOk (location r).offset && true))) && true = true
    rw [offset fit]
    rfl
  | literal r _ =>
    change (offsetOk 0 && (offsetOk (location r).offset && (offsetOk 1 && true))) && true = true
    rw [offset fit.1]
    rfl
  | indexed f i =>
    change (offsetOk 0 && (offsetOk f && (offsetOk i && true))) && true = true
    have first : offsetOk f = true := offset fit.1
    have second : offsetOk i = true := offset fit.2
    rw [first, second]
    rfl

private theorem formed {e : CellExpr} {i : Instr}
    (made : storeCellInstr (e.shift 0) = some i) (legal : i.valid = true) :
    storeTempImpl [[e]] = some ⟨[i], [⟨.fallthrough, 1, 1, [stackRef 1]⟩], 0, none⟩ := by
  simp only [storeTempImpl, storeCells, made, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    List.length_cons, List.length_nil, List.all_cons, List.all_nil, legal, Bool.and_true, ↓reduceIte]
  rfl

theorem built (fit : Fits a) : storeTempImpl (refs a) = some (fragment a) := by
  have shift (c : CellRef) : c.shift 0 = c := by
    obtain ⟨u, o⟩ := c
    cases u <;> simp [CellRef.shift]
  cases a <;> apply formed _ (valid fit) <;>
    simp [CellExpr.shift, DerefOrImm.shift, shift, storeCellInstr, instruction]

theorem size (a : Access) : (fragment a).size = width a := by cases a <;> rfl

/-- The raw operands assigned to a base and a displacement. -/
def Reads (a : Access) (mem : Memory) (s : Registers) (b d : Nat) : Prop :=
  (location (source a)).read mem s = some (Felt.ofNat' b) ∧
    match a with
    | .indexed _ i => (location (.stack i)).read mem s = some (Felt.ofNat' d)
    | _ => True

theorem exact_address (ok : Admitted a b d) : (Felt.ofNat' (b+d)).val = b+d := by
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans ok.1 (show 2^64 < PRIME by decide))]

private theorem sum (b d : Nat) : Felt.ofNat' b + Felt.ofNat' d = Felt.ofNat' (b+d) := by
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofNat']
  exact (Nat.add_mod ..).symm

theorem evaluate (ok : Admitted a b d) (read : Reads a mem s b d) :
    evalRefs mem s (refs a) = some [[Felt.ofNat' (b+d)]] := by
  cases a with
  | cell r =>
    have hd : d = 0 := ok.2
    simp [refs, evalRefs, RefExpr.eval, CellExpr.eval, show (location r).read mem s = _ from read.1, hd]
  | literal r k =>
    have hd : d = k := ok.2
    simp [refs, evalRefs, RefExpr.eval, CellExpr.eval, show (location r).read mem s = _ from read.1,
      DerefOrImm.eval, Felt.ofInt_natCast, hd, sum]
  | indexed f i =>
    simp only [Reads, source, location] at read
    simp [refs, evalRefs, RefExpr.eval, CellExpr.eval, read.1, DerefOrImm.eval, read.2, sum]

/-- Choose disjoint address bands for all legal frame and stack offsets. -/
def start : Registers := ⟨0, 131072, 65536⟩

/-- Fall through by one or two words, advancing AP by just one. -/
def finish (a : Access) : Registers := ⟨width a, start.ap + 1, start.fp⟩

/-- Address in the witness image. -/
def position (r : Slot) : Nat :=
  ((start.base (location r).register : Int) + (location r).offset).toNat

/-- The same total immutable image contains the code, the operands and
the destination. Address one is an immediate word only in the literal case. -/
def image (a : Access) (b d : Nat) : Memory := fun j =>
  some (if j = 0 then Felt.ofInt (encode (instruction a).repr.1)
    else if j = start.ap then Felt.ofNat' (b+d)
    else if j = position (source a) then Felt.ofNat' b else Felt.ofNat' d)

private theorem address (fit : r.fits) :
    (location r).addr start = some (position r) ∧ 1 < position r ∧
    position r ≠ 65535 ∧ position r < start.ap := by
  cases r <;> simp only [Slot.fits, CellRef.addr, location, start, Registers.base, position] at * <;>
    rw [addr_eq (by omega)] <;> exact ⟨rfl, by omega, by omega, by omega⟩

private theorem base (fit : Fits a) (b d : Nat) :
    image a b d (position (source a)) = some (Felt.ofNat' b) := by
  obtain ⟨_, lo, _, hi⟩ := address (source_fit fit)
  simp [image, show position (source a) ≠ 0 by omega, Nat.ne_of_lt hi]

private theorem second (fit : Fits a) (b d : Nat) :
    image a b d 1 = some (Felt.ofNat' d) := by
  simp [image, start, Nat.ne_of_lt (address (source_fit fit)).2.1]

private theorem indexed {f i : Int} (fit : Fits (.indexed f i)) (b d : Nat) :
    image (.indexed f i) b d (position (.stack i)) = some (Felt.ofNat' d) := by
  obtain ⟨_, lo, _, hi⟩ := address fit.2
  have diff : position (.stack i) ≠ position (.frame f) := by
    simp only [position, location, start, Registers.base]
    simp only [Fits, Slot.fits] at fit
    omega
  simp [image, source, show position (.stack i) ≠ 0 by omega, Nat.ne_of_lt hi, diff]

theorem reads (fit : Fits a) (b d : Nat) : Reads a (image a b d) start b d := by
  constructor
  · rw [CellRef.read, (address (source_fit fit)).1]
    exact base fit b d
  · cases a with
    | cell _ | literal _ _ => trivial
    | indexed f i =>
      change (location (.stack i)).read _ _ = _
      rw [CellRef.read, (address fit.2).1]
      exact indexed fit b d

private theorem op0 (fit : r.fits) :
    addr (start.base (location r).register) (Offset.ofInt (location r).offset).val =
      some (position r) := by
  rw [Offset.val_ofInt (offset fit)]
  exact (address fit).1

private theorem op1 (fit : r.fits) (v : Felt) :
    op1AddressOf (location r).register.toOp1Addr start v (Offset.ofInt (location r).offset).val =
      some (position r) := by
  cases r <;> exact op0 fit

private theorem decodeWord (a : Access) :
    let i := instruction a
    decode (Felt.ofInt (encode i.repr.1)).val = some i.repr.1 := by
  intro i
  have lt := encode_lt_prime i.repr.1
  rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
    decode_encode _ i.repr_wellFormed]

theorem step (fit : Fits a) (ok : Admitted a b d) :
    Step (image a b d) start (finish a) := by
  have dst : image a b d start.ap = some (Felt.ofNat' (b+d)) := rfl
  have lhs := base fit b d
  have dec := decodeWord a
  have dest : addr start.ap (Offset.ofInt 0).val = some start.ap := by decide
  have scratch : addr start.fp (Offset.ofInt (-1)).val = some 65535 := by decide
  cases a with
  | cell r =>
    have hd : d = 0 := ok.2
    subst d
    refine Step.mk (o := ⟨Felt.ofNat' b, Felt.ofNat' 0, Felt.ofNat' b, some (Felt.ofNat' b)⟩)
      (dstA := start.ap) (op0A := 65535) (op1A := position r) rfl dec trivial dest scratch dst ?_
      (op1 fit _) lhs rfl rfl ?_ rfl rfl
    · simp [image, start, Ne.symm (address (source_fit fit)).2.2.1]
    · cases r <;> rfl
  | literal r k =>
    have hd : d = k := ok.2
    subst d
    have imm : addr start.pc (Offset.ofInt 1).val = some 1 := by decide
    refine Step.mk (o := ⟨Felt.ofNat' (b+k), Felt.ofNat' b, Felt.ofNat' k, some (Felt.ofNat' (b+k))⟩)
      (dstA := start.ap) (op0A := position r) (op1A := 1) rfl dec trivial dest
      (op0 fit.1) dst lhs imm (second fit b k) ?_ rfl rfl rfl rfl
    exact congrArg some (sum b k).symm
  | indexed f i =>
    refine Step.mk (o := ⟨Felt.ofNat' (b+d), Felt.ofNat' b, Felt.ofNat' d, some (Felt.ofNat' (b+d))⟩)
      (dstA := start.ap) (op0A := position (.frame f)) (op1A := position (.stack i))
      rfl dec trivial dest (op0 fit.1) dst lhs (op1 fit.2 _) (indexed fit b d) ?_ rfl rfl rfl rfl
    exact congrArg some (sum b d).symm

private theorem loaded (fit : Fits a) (ok : Admitted a b d) :
    Loaded (image a b d) 0 (wordsOf [instruction a]) := by
  intro j hj
  cases a with
  | cell _ | indexed _ _ =>
    have : j = 0 := by change j < 1 at hj; omega
    subst j
    rfl
  | literal _ k =>
    have hd : d = k := ok.2
    subst d
    have : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases this with rfl | rfl
    · rfl
    · rw [show (wordsOf [instruction _])[1] = (k : Int) from rfl, Felt.ofInt_natCast]
      exact second fit b k

theorem setting (fit : Fits a) (ok : Admitted a b d) :
    (fragment a).Setting identity (refs a) (image a b d) start [[Felt.ofNat' (b+d)]] := by
  refine ⟨loaded fit ok, by decide, by decide, ?_, evaluate ok (reads fit _ _), ⟨_, rfl⟩, ?_, fun _ => rfl⟩
  · intro br hb
    cases List.mem_singleton.mp hb
    simp [InRange, Exit.pc]
  · intro _ _ impossible
    cases impossible

/-- All exits agree on the branch, actual write, nominal replacement and
complete register change. No raw-address hypothesis on the producer is needed
to preserve an already evaluated cursor. -/
theorem all_exits {steps : Nat} {x : Felt} (id : Nat) (fit : Fits a)
    (pre : (fragment a).Setting identity (refs a) mem s [[x]])
    (run : RunIn mem (InRange s.pc (fragment a).size) steps s t)
    (exit : ¬ InRange s.pc (fragment a).size t.pc) :
    MathStore.Corresponds (fragment a) mem s t steps [x] (MathStore.answer id [x]) ∧
      (t.pc, t.ap, t.fp, steps) = (s.pc + width a, s.ap+1, s.fp, 1) ∧ mem s.ap = some x := by
  have h := MathStore.all_exits id (built fit) pre run exit
  exact ⟨h, Prod.ext (h.pc.trans (congrArg (s.pc + ·) (size a)))
    (Prod.ext h.ap (Prod.ext h.fp h.count)), h.cells 0 (Nat.zero_lt_succ 0)⟩

/-- Standalone execution on the actual fragment for the given source. -/
def Realized (id : Nat) (a : Access) (b d : Nat) : Prop :=
  let m := image a b d
  let x := Felt.ofNat' (b+d)
  let c := fragment a
  x.val = b+d ∧ Reads a m start b d ∧
    c.Setting identity (refs a) m start [[x]] ∧
    RunIn m (InRange start.pc c.size) 1 start (finish a) ∧
    ¬ InRange start.pc c.size (finish a).pc ∧
    MathStore.Corresponds c m start (finish a) 1 [x] (MathStore.answer id [x])

theorem realized (id : Nat) (fit : Fits a) (ok : Admitted a b d) : Realized id a b d := by
  have enter : InRange start.pc (fragment a).size start.pc := by
    rw [size]
    cases a <;> simp [InRange, width]
  have run := RunIn.step enter (step fit ok) (RunIn.done _)
  have exit : ¬ InRange start.pc (fragment a).size (finish a).pc := by
    simp [InRange, finish, size, start]
  exact ⟨exact_address ok, reads fit b d, setting fit ok, run, exit, (all_exits id fit (setting fit ok) run exit).1⟩

end HairyCairoSpec.Refine.MathStoreCursor
