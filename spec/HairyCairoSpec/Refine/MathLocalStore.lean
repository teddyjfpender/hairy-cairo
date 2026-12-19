import HairyCairoSpec.Math.LocalStore
import HairyCairoSpec.Refine.MathFrame

/-! # One-cell initialization on the actual FP and AP references

The constructive image also contains the allocation prefix's AP
instruction. A store is a later local fragment. No execution of the
intervening statements is being assumed or certified.
-/

namespace HairyCairoSpec.Refine.MathLocalStore

open HairyCairoSpec.Math.LocalStore Casm Sierra

/-- FP location occupied by the token and later used for the result. -/
def dst (a : Access) : CellRef := ⟨.fp, a.slot⟩

/-- The operand lies below AP. -/
def src (a : Access) : CellRef := ⟨.ap, -(a.depth : Int)⟩

/-- The two actual input references, in Sierra order. -/
def refs (a : Access) : List RefExpr := [[.deref (dst a)], [.deref (src a)]]

/-- A single equality constraint with no AP change. -/
def instruction (a : Access) : Instr := ⟨.assertEq (dst a) (.deref (src a)), false⟩

/-- The output is the initialized FP reference. -/
def fragment (a : Access) : Compiled :=
  ⟨[instruction a], [⟨.fallthrough, 0, 1, [[.deref (dst a)]]⟩], 0, none⟩

variable {a : Access} {mem : Memory} {s t : Registers} {n : Nat} {old x : Felt}

private theorem offsets (h : Fits a) :
    offsetOk a.slot = true ∧ offsetOk (-(a.depth : Int)) = true := by
  unfold Fits at h
  simp only [offsetOk, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem local_eq (a : Access) : localCells a.slot 1 = [.deref (dst a)] := by
  simp [localCells, List.range_succ, dst]

private theorem valid (h : Fits a) : (instruction a).valid = true := by
  change (offsetOk a.slot && (offsetOk (-1) && (offsetOk (-(a.depth : Int)) && true))) && true = true
  rw [(offsets h).1, (offsets h).2]
  rfl

private theorem formed {d r : CellRef} {i : Instr}
    (cells : RefExpr.asFpCells [.deref d] = some [d])
    (code : storeLocalCells [d] [.deref r] = some [i]) (valid : i.valid = true) :
    storeLocalImpl [[.deref d], [.deref r]] =
      some ⟨[i], [⟨.fallthrough, 0, 1, [[.deref d]]⟩], 0, none⟩ := by
  simp only [storeLocalImpl, cells, Option.bind_eq_bind, Option.bind_some, code, List.all_cons,
    List.all_nil, valid, List.map_cons, List.map_nil, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rfl

theorem built (h : Fits a) : storeLocalImpl (refs a) = some (fragment a) :=
  formed (d := dst a) (r := src a) rfl rfl (valid h)

/-- Sierra consumes a width-one token. The actual filler is unobservable. -/
theorem exact_result (id : Nat) (old x : Felt) (b : Nat) (ys : List Sierra.Value) :
    storeLocal.rel b [[old], [x]] ys ↔
      (b, ys.map fun v => (id, v)) = result id x := by
  simp [storeLocal, result, List.map_eq_singleton_iff]
  intro _
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩

private theorem inputs {v w : Felt} :
    evalRefs mem s (refs a) = some [[v], [w]] ↔
      (dst a).read mem s = some v ∧ (src a).read mem s = some w := by
  simp [refs, evalRefs, RefExpr.eval, CellExpr.eval, Option.bind_eq_some_iff]

/-- Every admissible execution, including one without any frame-placement
hypothesis, forces its previously opaque filler to equal the source. -/
theorem exited (fit : Fits a)
    (setting : (fragment a).Setting storeLocal (refs a) mem s [[old], [x]])
    (run : RunIn mem (InRange s.pc (fragment a).size) n s t)
    (exit : ¬ InRange s.pc (fragment a).size t.pc) :
    old = x ∧ (t.pc, t.ap, t.fp, n) = transfer s.pc s.ap s.fp ∧
      (fragment a).Outcome storeLocal mem s t n [[old], [x]] 0 [[x]] := by
  obtain ⟨b, ys, br, hb, pc, ap, fp, steps, out, rel⟩ :=
    storeLocalImpl_sound (built fit) mem s t n _ setting run exit
  obtain ⟨rfl, u, v, same, rfl⟩ := rel
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, _⟩ := same
  cases hb
  change t.ap = s.ap at ap
  rw [evalRefs_congr ap fp] at out
  have read := (inputs.mp setting.inputs).1
  obtain ⟨_, eq, same⟩ := evalRefs_single_deref.mp out
  simp only [List.cons.injEq] at same
  have equal : old = x := (Option.some.inj (read.symm.trans eq)).trans same.1.1.symm
  refine ⟨equal, ?_, _, rfl, pc, ap, fp, steps, ?_, rfl, _, _, rfl, rfl⟩
  · change t.pc = s.pc + 1 at pc
    change n = 1 at steps
    simp [transfer, pc, ap, fp, steps]
  · rw [evalRefs_congr ap fp]
    exact out

theorem addresses (placed : Placed a s.pc s.ap s.fp) :
    (dst a).addr s = some (s.fp + a.slot) ∧ (src a).addr s = some (s.ap - a.depth) := by
  unfold Placed at placed
  simp only [CellRef.addr, dst, src, Registers.base]
  rw [addr_eq (by omega), addr_eq (by omega)]
  simp only [Option.some.injEq]
  omega

/-- The concrete addresses are distinct, and every exiting run must
satisfy the equality of these two actual memory cells. -/
theorem stored (fit : Fits a) (placed : Placed a s.pc s.ap s.fp)
    (setting : (fragment a).Setting storeLocal (refs a) mem s [[old], [x]])
    (run : RunIn mem (InRange s.pc (fragment a).size) n s t)
    (exit : ¬ InRange s.pc (fragment a).size t.pc) :
    s.fp + a.slot < s.ap - a.depth ∧ mem (s.fp + a.slot) = some x ∧
      mem (s.ap - a.depth) = some x := by
  have equal := (exited fit setting run exit).1
  obtain ⟨d, r⟩ := inputs.mp setting.inputs
  rw [CellRef.read, (addresses placed).1, equal] at d
  rw [CellRef.read, (addresses placed).2] at r
  exact ⟨(separate fit placed).2.1, d, r⟩

/-- The prefix at PC zero, a separate store fragment at PC two,
and distinct stack and FP cells with the same chosen value. -/
def image (a : Access) (x : Felt) : Memory := fun addr =>
  if addr < 2 then MathFrame.image a.frame a.slot [x] addr
  else if addr = 2 then some (Felt.ofInt (encode (instruction a).repr.1))
  else if addr = 16+a.slot ∨ addr = 16+a.frame then some x else some 0

/-- Registers entering the separate store fragment. -/
def start (a : Access) : Registers := ⟨2, 16 + a.frame + a.depth, 16⟩

theorem placed (fit : Fits a) : Placed a (start a).pc (start a).ap (start a).fp := by
  unfold Fits at fit
  simp [Placed, start]
  omega

theorem cells (a : Access) (x : Felt) :
    image a x (16+a.slot) = some x ∧ image a x (16+a.frame) = some x := by
  simp [image, show ¬16+a.slot < 2 by omega, show ¬16+a.frame < 2 by omega,
    show 16+a.slot ≠ 2 by omega, show 16+a.frame ≠ 2 by omega]

theorem step (fit : Fits a) (x : Felt) :
    Step (image a x) (start a) {(start a) with pc := 3} := by
  let ins := instruction a
  refine Step.mk (w := Felt.ofInt (encode ins.repr.1)) (i := ins.repr.1)
    (o := ⟨x, 0, x, some x⟩) (dstA := 16+a.slot) (op0A := 15) (op1A := 16+a.frame)
    rfl ?_ trivial ?_ rfl (cells a x).1 ?_ ?_ (cells a x).2 rfl rfl rfl rfl rfl
  · have lt := encode_lt_prime ins.repr.1
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
      decode_encode _ ins.repr_wellFormed]
  · change addr 16 (Offset.ofInt a.slot).val = _
    rw [Offset.val_ofInt (offsets fit).1]
    exact (addresses (placed fit)).1
  · simp [image, show 15 ≠ 16+a.slot by omega, show 15 ≠ 16+a.frame by omega]
  · change addr (16+a.frame+a.depth) (Offset.ofInt (-(a.depth : Int))).val = _
    rw [Offset.val_ofInt (offsets fit).2, addr_eq (by omega)]
    congr 1
    omega

/-- Prefix and store witnesses share an immutable frame, including its
actual local cell. Their states need not be adjacent in the full program. -/
def Realized (xs : List Math.Frame.Local) (a : Access) (x : Felt) : Prop :=
  let mem := image a x
  let s := start a
  let t := {s with pc := 3}
  MathFrame.Execution xs mem ⟨0, 16, 16⟩ ∧
    (localCells a.slot 1).eval mem ⟨0, 16, 16⟩ = some [x] ∧
    Placed a s.pc s.ap s.fp ∧
    (fragment a).Setting storeLocal (refs a) mem s [[x], [x]] ∧
    RunIn mem (InRange s.pc (fragment a).size) 1 s t ∧
    ¬ InRange s.pc (fragment a).size t.pc ∧
    (fragment a).Outcome storeLocal mem s t 1 [[x], [x]] 0 [[x]]

theorem realized {xs : List Math.Frame.Local} (valid : Math.Frame.Admitted xs)
    (size : a.frame = Math.Frame.size xs) (fit : Fits a) (x : Felt) :
    Realized xs a x := by
  have total : ∀ i, (image a x i).isSome := by
    intro i
    unfold image
    split
    · rw [size]
      exact (MathFrame.entry_image valid a.slot [x]).total i
    repeat' split
    all_goals rfl
  have entry : MathFrame.Entry (Math.Frame.size xs) (image a x) ⟨0, 16, 16⟩ := by
    refine ⟨rfl, by decide, (MathFrame.entry_image valid a.slot [x]).fits, ?_, total⟩
    intro i hi
    change image a x (0+i) = _
    rw [Nat.zero_add, image, ite_eq_left (show i < 2 from hi), size]
    simpa using (MathFrame.entry_image valid a.slot [x]).code i hi
  have setting : (fragment a).Setting storeLocal (refs a) (image a x) (start a) [[x], [x]] := by
    refine ⟨?_, by change 2 < 2^64; decide, (placed fit).2.2, ?_, inputs.mpr ?_, ⟨_, _, rfl, rfl⟩, ?_, total⟩
    · intro i hi
      have : i = 0 := by change i < 1 at hi; omega
      subst i
      rfl
    · intro br h
      cases List.mem_singleton.mp h
      change ¬ InRange 2 1 3
      decide
    · obtain ⟨d, r⟩ := addresses (placed fit)
      simp only [CellRef.read, d, r, Option.bind_some]
      simp only [start, Nat.add_sub_cancel]
      exact cells a x
    · intro _ _ h; cases h
  have run : RunIn (image a x) (InRange (start a).pc (fragment a).size) 1
      (start a) {(start a) with pc := 3} :=
    .step (by change InRange 2 1 2; decide) (step fit x) (.done _)
  have exit : ¬ InRange (start a).pc (fragment a).size 3 := by change ¬ InRange 2 1 3; decide
  refine ⟨MathFrame.progress valid entry, ?_, placed fit, setting, run, exit,
    (exited fit setting run exit).2.2⟩
  rw [local_eq]
  have read := (inputs.mp setting.inputs).1
  change (dst a).read (image a x) (start a) = some x at read
  have eq : (dst a).read (image a x) ⟨0,16,16⟩ = some x := read
  simp [RefExpr.eval, CellExpr.eval, eq]

end HairyCairoSpec.Refine.MathLocalStore
