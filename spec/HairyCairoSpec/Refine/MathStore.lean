import HairyCairoSpec.Math.Store
import HairyCairoSpec.Refine.Libfuncs.Mem

/-! # Stack materialization at the machine boundary

For general admitted argument expressions, constrain every physical
destination in every exiting run. For existence choose a disjoint input
block immediately below AP. Shifting the stack-relative input reference
after each write makes the source offset exactly minus the width.
-/

namespace HairyCairoSpec.Refine.MathStore

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Math.Store

variable {x : List Felt} {c : Compiled} {mem : Memory} {s t : Registers}
  {width steps : Nat} {ins : List RefExpr}

/-- One logical move, including the nominal type tag that the VM erases. -/
def answer (id : Nat) (xs : List Felt) : Effect Felt :=
  ⟨0, [(id,xs)], xs, xs.length, xs.length⟩

theorem model (ty : Shape) (legal : Legal ty) (size : x.length = ty.width) :
    run ty [(ty.id, x)] = some (answer ty.id x) :=
  (run_iff ..).mpr ⟨legal, x, rfl, size, by unfold answer; rw [size]⟩

/-- The mathematical branch and values completely describe the Sierra relation. -/
theorem relation_iff (id : Nat) (b : Nat) (ys : List (List Felt)) :
    identity.rel b [x] ys ↔
      b = (answer id x).branch ∧ ys = (answer id x).outputs.map Prod.snd := by
  simp [identity, answer]

/-- The observable result includes each written address as well as the output
reference's value, branch, exact cost and complete register changes. -/
structure Corresponds (c : Compiled) (mem : Memory) (s t : Registers) (steps : Nat)
    (x : List Felt) (e : Effect Felt) : Prop where
  /-- The returned references give all and only the specified output cells. -/
  result : c.Outcome identity mem s t steps [x] e.branch (e.outputs.map Prod.snd)
  /-- Control falls through, with no hidden jump. -/
  pc : t.pc = s.pc + c.size
  /-- Storage grows by the exact result width. -/
  ap : t.ap = s.ap + e.advance
  /-- No frame shift. -/
  fp : t.fp = s.fp
  /-- One step per emitted cell. -/
  count : steps = e.steps
  /-- Every allocated memory cell is accounted for. -/
  cells : ∀ i (hi : i < e.writes.length), mem (s.ap + i) = some e.writes[i]

/-- All exits are constrained, even for deferred argument expressions. -/
theorem all_exits (id : Nat) (built : storeTempImpl ins = some c)
    (setting : c.Setting identity ins mem s [x])
    (trace : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Corresponds c mem s t steps x (answer id x) := by
  obtain ⟨b, ys, outcome⟩ := storeTempImpl_sound built mem s t steps [x] setting trace exit
  have relation : identity.rel b [x] ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := outcome
    exact h
  obtain ⟨rfl, rfl⟩ := (relation_iff id ..).mp relation
  unfold storeTempImpl at built
  split at built
  · rename_i r
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨code, hc, accepted⟩ := built
    split at accepted
    · rename_i valid
      cases accepted
      obtain ⟨v, rest, hv, _, same⟩ := evalRefs_cons.mp setting.inputs
      cases same
      have len : x.length = r.length := mapM_length hv
      obtain ⟨pc, ap, fp, count, writes⟩ := storeCells_run (s₀ := s) (base := s.pc)
        (total := codeSize code) hc valid (Nat.le_refl _) rfl (by simp) rfl setting.loaded hv trace exit
      exact ⟨outcome, pc, by simpa [answer, len] using ap, fp, count.trans len.symm, writes⟩
    · contradiction
  · contradiction

/-- The source offset -width must fit the signed 16-bit instruction field. -/
def Fits (width : Nat) : Prop := width ≤ 32768

instance (n : Nat) : Decidable (Fits n) := by unfold Fits; infer_instance

/-- Store one current source cell at AP, then increment AP. -/
def instruction (n : Nat) : Instr :=
  ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -(n : Int)⟩), true⟩

private theorem offset (fit : Fits width) : offsetOk (-(width : Int)) = true := by
  unfold Fits at fit
  simp only [offsetOk, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem valid (fit : Fits width) : (instruction width).valid = true := by
  change (offsetOk 0 && (offsetOk (-1) && (offsetOk (-(width : Int)) && true))) && true = true
  rw [offset fit]
  rfl

private theorem shifted (w d count : Nat) :
    storeCells d ((List.range' d count).map fun (i : Nat) => .deref ⟨.ap, (i : Int) - w⟩) =
      some (List.replicate count (instruction w)) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih =>
    have off : (d : Int) - w - d = -(w : Int) := by omega
    simp only [List.range'_succ, List.map_cons, storeCells, CellExpr.shift, CellRef.shift, off,
      storeCellInstr, ih, List.replicate_succ]
    rfl

/-- Exact standalone fragment produced by the actual store builder. -/
def fragment (w : Nat) : Compiled :=
  ⟨List.replicate w (instruction w), [⟨.fallthrough, w, w, [stackRef w]⟩], 0, none⟩

theorem built (fit : Fits width) :
    storeTempImpl [stackRef width] = some (fragment width) := by
  have copied : storeCells 0 (stackRef width) = some (List.replicate width (instruction width)) := by
    unfold stackRef
    rw [List.range_eq_range']
    exact shifted width 0 width
  have size : (stackRef width).length = width := by simp [stackRef]
  have accepted : (List.replicate width (instruction width)).all Instr.valid = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [(List.mem_replicate.mp hi).2]
    exact valid fit
  simp only [storeTempImpl, copied, Option.bind_eq_bind, Option.bind_some, size, accepted]
  rfl


/-- Code at [0,n), an unused operand slot at n, inputs at [n+1,2n+1),
outputs at [2n+1,3n+1). All four regions are disjoint. -/
def state (n j : Nat) : Registers := ⟨j, n + 1 + n + j, n + 1⟩

/-- A single total, immutable assignment for the whole execution. -/
def image (xs : List Felt) : Memory := fun a =>
  let n := xs.length
  some (if a < n then Felt.ofInt (encode (instruction n).repr.1)
    else if a < n + 1 then 0
    else if a < n + 1 + n then xs[a - (n + 1)]?.getD 0
    else xs[a - (n + 1 + n)]?.getD 0)

private theorem words (n k : Nat) :
    wordsOf (List.replicate k (instruction n)) = List.replicate k (encode (instruction n).repr.1 : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, wordsOf, List.flatMap_cons]
    change [(encode (instruction n).repr.1 : Int)] ++ wordsOf _ = _
    rw [ih]
    rfl

theorem size (n : Nat) : (fragment n).size = n := by
  have aux (k : Nat) : codeSize (List.replicate k (instruction n)) = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, codeSize_cons, ih]
      exact Nat.add_comm 1 k
  exact aux n

private theorem source (j : Nat) (h : j < x.length) :
    image x (x.length + 1 + j) = some x[j] := by
  simp [image, show ¬ x.length+1+j < x.length by omega,
    show ¬ x.length+1+j < x.length+1 by omega,
    show x.length+1+j < x.length+1+x.length by omega, List.getElem?_eq_getElem h]

private theorem destination (j : Nat) (h : j < x.length) :
    image x (x.length + 1 + x.length + j) = some x[j] := by
  simp [image, show ¬ x.length+1+x.length+j < x.length by omega,
    show ¬ x.length+1+x.length+j < x.length+1+x.length by omega,
    show ¬ x.length+1+x.length+j < x.length+1 by omega, List.getElem?_eq_getElem h]

theorem ready (fit : Fits x.length) :
    (fragment x.length).Setting identity [stackRef x.length] (image x) (state x.length 0) [x] := by
  refine ⟨?_, by change (0 : Nat) < 2^64; decide, ?_, ?_, ?_, ⟨x, rfl⟩, ?_, fun _ => rfl⟩
  · change Loaded (image x) 0 (wordsOf (List.replicate x.length (instruction x.length)))
    rw [words]
    intro j hj
    have h : j < x.length := by simpa using hj
    simp [image, h]
  · unfold Fits at fit
    simp only [state]
    omega
  · intro br hb
    simp only [fragment, List.mem_singleton] at hb
    subst br
    simp [InRange, Exit.pc]
  · have hx := stackRef_eval (mem := image x) (a := x.length + 1)
      (u := state x.length 0) (vs := x) rfl source
    simp [evalRefs, hx]
  · intro cell k h
    contradiction

private theorem step (fit : Fits x.length) (j : Nat) (h : j < x.length) :
    Step (image x) (state x.length j) (state x.length (j+1)) := by
  let n := x.length
  let ins := instruction n
  refine Step.mk (w := Felt.ofInt (encode ins.repr.1)) (i := ins.repr.1)
    (o := ⟨x[j], 0, x[j], some x[j]⟩)
    (dstA := n + 1 + n + j) (op0A := n) (op1A := n + 1 + j)
    ?_ ?_ trivial ?_ ?_ (destination j h) ?_ ?_ (source j h) rfl rfl rfl rfl rfl
  · simp [state, image, h, n, ins]
  · have lt := encode_lt_prime ins.repr.1
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
      decode_encode _ ins.repr_wellFormed]
  · change addr (n + 1 + n + j) (Offset.ofInt 0).val = _
    rw [Offset.val_ofInt (by decide), addr_eq (by omega)]
    congr 1
  · change addr (n + 1) (Offset.ofInt (-1)).val = _
    rw [Offset.val_ofInt (by decide), addr_eq (by omega)]
    congr 1
    omega
  · simp [image, n]
  · change addr (n + 1 + n + j) (Offset.ofInt (-(n : Int))).val = _
    rw [Offset.val_ofInt (offset fit), addr_eq (by omega)]
    congr 1
    omega



/-- Execute exactly the stores remaining after the first j cells. -/
theorem suffix (fit : Fits x.length) (j k : Nat) (endAt : j + k = x.length) :
    RunIn (image x) (InRange 0 x.length) k (state x.length j) (state x.length x.length) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at endAt
    rw [endAt]
    exact .done _
  | succ k ih =>
    have more : j < x.length := by omega
    exact .step ⟨Nat.zero_le j, by simpa [state] using more⟩ (step fit j more)
      (ih (j+1) (by omega))

/-- Every legal standalone argument has a run on actual encoded instructions
under the same setting and exit conditions as the universal proof. -/
def Realized (id : Nat) (xs : List Felt) : Prop :=
  let n := xs.length
  let cs := fragment n
  let initial := state n 0
  let final := state n n
  storeTempImpl [stackRef n] = some cs ∧ cs.Setting identity [stackRef n] (image xs) initial [xs] ∧
    RunIn (image xs) (InRange initial.pc cs.size) n initial final ∧
    ¬ InRange initial.pc cs.size final.pc ∧ Corresponds cs (image xs) initial final n xs (answer id xs)

theorem realized (id : Nat) (fit : Fits x.length) : Realized id x := by
  have trace : RunIn (image x) (InRange 0 (fragment x.length).size)
      x.length (state x.length 0) (state x.length x.length) := by
    rw [size]
    exact suffix fit _ _ (Nat.zero_add _)
  have out : ¬ InRange 0 (fragment x.length).size x.length := by simp [size, InRange]
  exact ⟨built fit, ready fit, trace, out, all_exits id (built fit) (ready fit) trace out⟩


end HairyCairoSpec.Refine.MathStore
