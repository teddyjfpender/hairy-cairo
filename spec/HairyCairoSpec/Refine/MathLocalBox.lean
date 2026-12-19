import HairyCairoSpec.Math.LocalBox
import HairyCairoSpec.Refine.MathFrame
import HairyCairoSpec.Refine.Libfuncs.Box

/-! # A multi-cell local store with an actual boxed source

The pointer is taken from a fixed FP-relative cell. Each assertion
checks the corresponding heap cell against a distinct FP slot.
-/

namespace HairyCairoSpec.Refine.MathLocalBox

open HairyCairoSpec.Math.LocalBox Casm Sierra

/-- Where the pointer remains available throughout the copy. -/
def pointer (a : Access) : CellRef := ⟨.fp, -(a.depth : Int)⟩

/-- Ordered destination cells. -/
def dst (a : Access) (j : Nat) : CellRef := ⟨.fp, (a.slot : Int) + j⟩

/-- Both exact input expressions. -/
def refs (a : Access) : List RefExpr :=
  [localCells a.slot a.width, unboxRef (pointer a) a.width]

/-- One assertion per pair of cells, in order. -/
def instruction (a : Access) (j : Nat) : Instr :=
  ⟨.assertEq (dst a j) (.doubleDeref (pointer a) j), false⟩

/-- The result reuses the entire FP interval. -/
def fragment (a : Access) : Compiled :=
  ⟨(List.range a.width).map (instruction a),
    [⟨.fallthrough, 0, a.width, [localCells a.slot a.width]⟩], 0, none⟩

variable {a : Access} {s t : Registers} {mem : Memory} {old x : Sierra.Value} {n : Nat}

private theorem offsets (fit : Fits a) {j : Nat} (hj : j < a.width) :
    offsetOk ((a.slot : Int) + j) = true ∧ offsetOk (-(a.depth : Int)) = true ∧
    offsetOk j = true := by
  unfold Fits at fit
  simp only [offsetOk, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem valid (fit : Fits a) {j : Nat} (hj : j < a.width) :
    (instruction a j).valid = true := by
  obtain ⟨d,p,i⟩ := offsets fit hj
  change (offsetOk ((a.slot : Int)+j) && (offsetOk (-(a.depth : Int)) &&
    (offsetOk j && true))) && true = true
  rw [d,p,i]
  rfl

private theorem destinations (a : Access) (js : List Nat) :
    RefExpr.asFpCells (js.map (fun j => CellExpr.deref (dst a j))) = some (js.map (dst a)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold RefExpr.asFpCells at *
    simp only [List.map_cons, List.mapM_cons, ih]
    rfl

private theorem listed (a : Access) (js : List Nat) :
    storeLocalCells (js.map (dst a)) (js.map (fun j : Nat => .doubleDeref (pointer a) j)) =
      some (js.map (instruction a)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, storeLocalCells, ih]
    rfl

theorem built (fit : Fits a) : storeLocalImpl (refs a) = some (fragment a) := by
  have ok : ((List.range a.width).map (instruction a)).all Instr.valid = true := by
    rw [List.all_eq_true]
    intro ins member
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
    exact valid fit (j := j) (List.mem_range.mp inside)
  have cells : localCells a.slot a.width = ((List.range a.width).map (dst a)).map CellExpr.deref :=
    by rw [List.map_map]; rfl
  have dest : RefExpr.asFpCells (localCells a.slot a.width) =
      some ((List.range a.width).map (dst a)) := destinations a _
  have code : storeLocalCells ((List.range a.width).map (dst a)) (unboxRef (pointer a) a.width) =
      some ((List.range a.width).map (instruction a)) := listed a _
  have width : (unboxRef (pointer a) a.width).length = a.width := by simp [unboxRef]
  simp only [refs, storeLocalImpl, dest, Option.bind_eq_bind, Option.bind_some, code, ok, width,
    beq_iff_eq.mpr cells]
  rfl

theorem size (a : Access) : (fragment a).size = a.width := by
  have count (js : List Nat) : codeSize (js.map (instruction a)) = js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.map_cons, codeSize_cons, ih]
      exact Nat.add_comm 1 js.length
  exact (count _).trans (List.length_range)

theorem exact_result (id : Nat) (old x : Sierra.Value) (b : Nat) (ys : List Sierra.Value) :
    storeLocal.rel b [old, x] ys ↔
      (b, ys.map fun v => (id,v)) = result id x := by
  simp [storeLocal, result, List.map_eq_singleton_iff]
  intro _
  constructor
  · rintro ⟨_, _, ⟨rfl,rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨_, _, ⟨rfl,rfl⟩, rfl⟩

/-- Exact length and actual memory value at every index. -/
def Block (mem : Memory) (base n : Nat) (x : Sierra.Value) : Prop :=
  x.length = n ∧ ∀ i, ∀ h : i < x.length, mem (base + i) = some x[i]

private theorem read_iff {base : Nat} :
    (List.range n).mapM (fun i => mem (base+i)) = some x ↔ Block mem base n x := by
  induction n generalizing base x with
  | zero => cases x <;> simp [Block]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    have index : ((fun i => mem (base+i)) ∘ Nat.succ) = fun i => mem (base+1+i) := by
      funext i
      change mem (base+i.succ) = mem (base+1+i)
      congr 1
      omega
    rw [index, Nat.add_zero]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, ih]
    cases x with
    | nil => simp [Block]
    | cons y ys =>
      constructor
      · rintro ⟨_, first, _, ⟨len, cells⟩, eq⟩
        cases eq
        refine ⟨by simp [len], ?_⟩
        rintro (_ | j) h
        · exact first
        · simpa [Nat.add_assoc, Nat.add_comm 1] using cells j (by simpa using h)
      · rintro ⟨len,cells⟩
        refine ⟨y, cells 0 (by simp), ys, ⟨by simpa using len, ?_⟩, rfl⟩
        intro j h
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact cells j.succ (by simpa using h)

theorem local_iff :
    (localCells a.slot a.width).eval mem s = some x ↔ Block mem (s.fp+a.slot) a.width x := by
  rw [← read_iff, localCells, RefExpr.eval, List.mapM_map]
  have reads : CellExpr.eval mem s ∘
      (fun i : Nat => CellExpr.deref ⟨.fp,(a.slot : Int) + i⟩) = fun i => mem (s.fp+a.slot+i) := by
    funext i
    simp only [Function.comp_apply, CellExpr.eval, CellRef.read, CellRef.addr, Registers.base]
    rw [addr_eq (by omega), Option.bind_some]
    congr 1
    omega
  rw [reads]

theorem heap_iff {p : Felt} (ptr : (pointer a).read mem s = some p) :
    (unboxRef (pointer a) a.width).eval mem s = some x ↔ Block mem p.val a.width x := by
  rw [unboxRef_eval _ ptr, Heap.read, read_iff]

theorem inputs_iff {p : Felt} (ptr : (pointer a).read mem s = some p) :
    evalRefs mem s (refs a) = some [old,x] ↔
      Block mem (s.fp+a.slot) a.width old ∧ Block mem p.val a.width x := by
  rw [← local_iff, ← heap_iff ptr]
  simp [refs, evalRefs, Option.bind_eq_some_iff]

/-- All valid exits give the same ordered tuple as the source. The
unobservable initial filler is also that tuple in immutable memory. -/
theorem exited (fit : Fits a)
    (setting : (fragment a).Setting storeLocal (refs a) mem s [old,x])
    (run : RunIn mem (InRange s.pc (fragment a).size) n s t)
    (exit : ¬ InRange s.pc (fragment a).size t.pc) :
    old = x ∧ (t.pc,t.ap,t.fp,n) = transfer a s.pc s.ap s.fp ∧
      (fragment a).Outcome storeLocal mem s t n [old,x] 0 [x] := by
  obtain ⟨b, ys, br, hb, pc, ap, fp, steps, out, rel⟩ :=
    storeLocalImpl_sound (built fit) mem s t n _ setting run exit
  obtain ⟨rfl, u, v, same, rfl⟩ := rel
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, _⟩ := same
  cases hb
  change t.ap = s.ap at ap
  rw [evalRefs_congr ap fp] at out
  obtain ⟨a₀, _, read, _, eq⟩ := evalRefs_cons.mp setting.inputs
  obtain ⟨a₁, _, written, _, same⟩ := evalRefs_cons.mp out
  cases eq
  cases same
  have equal := Option.some.inj (read.symm.trans written)
  refine ⟨equal, ?_, _, rfl, pc, ap, fp, steps, ?_, rfl, _, _, rfl, rfl⟩
  · change t.pc = s.pc + (fragment a).size at pc
    change n = a.width at steps
    simp [transfer, pc, ap, fp, steps, size]
  · rw [evalRefs_congr ap fp]
    exact out

/-- Every successful run has identical values at all source and
destination indices. All source and destination addresses are distinct. -/
theorem simultaneous {p : Felt} (fit : Fits a) (placed : Placed a s.pc s.ap s.fp p.val)
    (ptr : (pointer a).read mem s = some p)
    (setting : (fragment a).Setting storeLocal (refs a) mem s [old,x])
    (run : RunIn mem (InRange s.pc (fragment a).size) n s t)
    (exit : ¬ InRange s.pc (fragment a).size t.pc) :
    Block mem (s.fp+a.slot) a.width x ∧ Block mem p.val a.width x ∧
    (unbox a.width mem).rel 0 [[p]] [x] ∧
    ∀ i j, i < a.width → j < a.width → s.fp+a.slot+i < p.val+j := by
  obtain ⟨first,second⟩ := (inputs_iff ptr).mp setting.inputs
  rw [(exited fit setting run exit).1] at first
  exact ⟨first, second, ⟨rfl, p, x, rfl, read_iff.mpr second, rfl⟩,
    fun _ _ left right => (separate fit placed left right).2.2.1⟩

/-- The standalone frame begins above the code and the pointer cell. -/
def fp (a : Access) := 2 + a.width + a.depth

/-- Place the independent source segment immediately above the frame. -/
def base (a : Access) := fp a + a.frame

/-- Control after j of the store instructions. -/
def state (a : Access) (j : Nat) : Registers := ⟨2+j, base a, fp a⟩

/-- Both fragments and all cells use the same immutable memory. -/
def image (a : Access) (x : Sierra.Value) : Memory := fun i => some <|
  if i < 2 then Felt.ofInt ((wordsOf (MathFrame.reservation a.frame).code)[i]?.getD 0)
  else if i < 2+a.width then Felt.ofInt (encode (instruction a (i-2)).repr.1)
  else if i = 2+a.width then Felt.ofNat' (base a)
  else if i < fp a + a.slot then 0
  else if i < base a then x[i-(fp a + a.slot)]?.getD 0
  else x[i-base a]?.getD 0

theorem placed (fit : Fits a) :
    Placed a 2 (base a) (fp a) (base a) := by
  unfold Fits at fit
  unfold Placed base fp
  omega

private theorem small (fit : Fits a) : (Felt.ofNat' (base a)).val = base a := by
  have bound := (placed fit).2.2.2
  have : 2^64 < PRIME := by decide
  exact (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (by omega))

private theorem ptr_read (fit : Fits a) :
    (pointer a).read (image a x) (state a 0) = some (Felt.ofNat' (base a)) := by
  unfold Fits at fit
  simp only [pointer, CellRef.read, state, CellRef.addr, Registers.base, fp]
  rw [addr_eq (by omega), Option.bind_some]
  have val : ((↑(2+a.width+a.depth) : Int) + -(a.depth : Int)).toNat = 2+a.width := by omega
  rw [val]
  simp [image, show ¬ 2+a.width < 2 by omega]

theorem blocks (fit : Fits a) (width : x.length = a.width) :
    Block (image a x) (fp a+a.slot) a.width x ∧ Block (image a x) (base a) a.width x := by
  unfold Fits at fit
  constructor <;> refine ⟨width, ?_⟩ <;> intro j h
  all_goals
    unfold image base fp
    repeat' split
    all_goals first | omega | simp [List.getElem?_eq_getElem h]

private theorem words (a : Access) :
    wordsOf (fragment a).code =
    (List.range a.width).map (fun j => (encode (instruction a j).repr.1 : Int)) := by
  suffices ∀ js : List Nat, wordsOf (js.map (instruction a)) =
      js.map (fun j => (encode (instruction a j).repr.1 : Int)) from this _
  intro js
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, List.map_cons, wordsOf, List.flatMap_cons]
    change [(encode (instruction a j).repr.1 : Int)] ++ wordsOf _ = _
    rw [ih]
    rfl

private theorem fetch {j : Nat} (hj : j < a.width) :
    image a x (2+j) = some (Felt.ofInt (encode (instruction a j).repr.1)) := by
  simp [image, hj, show ¬ 2+j < 2 by omega]

theorem loaded (a : Access) (x : Sierra.Value) :
    Loaded (image a x) 2 (wordsOf (fragment a).code) := by
  rw [words]
  intro j hj
  have h : j < a.width := by simpa using hj
  simpa using fetch (x := x) h


/-- Execute an arbitrary index using the actual two offsets, including
the pointer load and the indirect source operand. -/
theorem step (fit : Fits a) (width : x.length = a.width) {j : Nat} (hj : j < a.width) :
    Step (image a x) (state a j) (state a (j+1)) := by
  let ins := instruction a j
  have inside : j < x.length := by omega
  obtain ⟨d,p,i⟩ := offsets fit hj
  obtain ⟨dest,src⟩ := blocks fit width
  refine Step.mk (w := Felt.ofInt (encode ins.repr.1)) (i := ins.repr.1)
    (o := ⟨x[j], Felt.ofNat' (base a), x[j], some x[j]⟩)
    (dstA := fp a + a.slot + j) (op0A := 2+a.width) (op1A := base a + j)
    (fetch hj) ?_ trivial ?_ ?_ (dest.2 j inside) ?_ ?_ (src.2 j inside) rfl rfl rfl rfl rfl
  · have lt := encode_lt_prime ins.repr.1
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
      decode_encode _ ins.repr_wellFormed]
  · change addr (fp a) (Offset.ofInt ((a.slot : Int)+j)).val = _
    rw [Offset.val_ofInt d, addr_eq (by omega)]
    rw [Option.some.injEq]
    omega
  · change addr (fp a) (Offset.ofInt (-(a.depth : Int))).val = _
    unfold fp
    rw [Offset.val_ofInt p, addr_eq (by omega)]
    rw [Option.some.injEq]
    omega
  · simp [image, show ¬ 2+a.width < 2 by omega]
  · change addr (Felt.ofNat' (base a)).val (Offset.ofInt j).val = _
    rw [small fit, Offset.val_ofInt i, addr_eq (by omega)]
    congr 1

theorem suffix (fit : Fits a) (width : x.length = a.width)
    (j k : Nat) (stop : j+k = a.width) :
    RunIn (image a x) (InRange 2 a.width) k (state a j) (state a a.width) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at stop
    rw [stop]
    exact .done _
  | succ k ih =>
    have more : j < a.width := by omega
    exact .step ⟨Nat.le_add_right _ _, by simpa [state] using more⟩
      (step fit width more) (ih (j+1) (by omega))

/-- The entry prefix, unboxed value and every local assertion refer to
one memory. No execution of intervening statements is required. -/
def Realized (xs : List Math.Frame.Local) (a : Access) (x : Sierra.Value) : Prop :=
  let mem := image a x
  let s := state a 0
  let t := state a a.width
  let p := Felt.ofNat' (base a)
  MathFrame.Execution xs mem ⟨0, fp a, fp a⟩ ∧
    (localCells a.slot a.width).eval mem ⟨0, fp a, fp a⟩ = some x ∧
    Placed a s.pc s.ap s.fp p.val ∧ (pointer a).read mem s = some p ∧
    (unbox a.width mem).rel 0 [[p]] [x] ∧
    (fragment a).Setting storeLocal (refs a) mem s [x,x] ∧
    RunIn mem (InRange s.pc (fragment a).size) a.width s t ∧
    ¬ InRange s.pc (fragment a).size t.pc ∧
    (fragment a).Outcome storeLocal mem s t a.width [x,x] 0 [x]

theorem realized {xs : List Math.Frame.Local} (valid : Math.Frame.Admitted xs)
    (frame : a.frame = Math.Frame.size xs) (fit : Fits a) (width : x.length = a.width) :
    Realized xs a x := by
  obtain ⟨dest,src⟩ := blocks fit width
  have pos : Placed a 2 (base a) (fp a) (Felt.ofNat' (base a)).val := by
    rw [small fit]
    exact placed fit
  have bound : base a < 2^64 := by
    have := (placed fit).2.2.2
    omega
  have entry : MathFrame.Entry (Math.Frame.size xs) (image a x) ⟨0,fp a,fp a⟩ := by
    rw [← frame]
    refine ⟨rfl, by simp [fp]; omega, bound, ?_, fun _ => rfl⟩
    intro j hj
    have h : j < 2 := hj
    simp [image, h, List.getElem?_eq_getElem hj]
  have outside : ¬ InRange 2 (fragment a).size (2+a.width) := by simp [InRange,size]
  have setting : (fragment a).Setting storeLocal (refs a) (image a x) (state a 0) [x,x] := by
    refine ⟨loaded a x, by change 2 < 2^64; decide, bound, ?_,
      (inputs_iff (ptr_read fit)).mpr ⟨dest, ?_⟩, ⟨x,x,rfl,rfl⟩, ?_, fun _ => rfl⟩
    · intro br h
      cases List.mem_singleton.mp h
      change ¬ InRange 2 (fragment a).size (2+(fragment a).size)
      simp [InRange]
    · rw [small fit]
      exact src
    · intro _ _ h; cases h
  have run : RunIn (image a x) (InRange 2 (fragment a).size) a.width (state a 0) (state a a.width) := by
    rw [size]
    exact suffix fit width _ _ (Nat.zero_add _)
  have out := simultaneous fit pos (ptr_read fit) setting run outside
  exact ⟨MathFrame.progress valid entry, local_iff.mpr dest, pos, ptr_read fit, out.2.2.1,
    setting, run, outside, (exited fit setting run outside).2.2⟩

end HairyCairoSpec.Refine.MathLocalBox
