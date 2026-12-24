import HairyCairoSpec.Sierra.Libfuncs.Box

/-! # Contiguous cells, allocation and builtin records

Cairo memory is write-once. A box identifies a sequence of cells in that memory.
A builtin invocation is a record of consecutive input and output cells. The
CASM refinement proves the contents, ordering and pointer advance. Computing
the output function requires a separate contract for the builtin segment.
Nothing here postulates a correct hash or a correct bitwise operation.
-/

namespace HairyCairoSpec.Sierra

/-- These cells occur consecutively from a natural address. -/
def Heap.Cells (H : Heap) (a : Nat) : Value → Prop
  | [] => True
  | x :: xs => H a = some x ∧ Heap.Cells H (a+1) xs

theorem Heap.Cells.readFrom {H : Heap} {a : Nat} {xs : Value} (h : H.Cells a xs) :
    (List.range xs.length).mapM (fun i => H (a + i)) = some xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    have index : ((fun i => H (a+i)) ∘ Nat.succ) = fun i => H (a+1+i) := by
      funext i
      change H (a+i.succ) = H (a+1+i)
      congr 1
      omega
    rw [index, ih h.2, Nat.add_zero, h.1]
    rfl

/-- The returned pointer stores the original tuple, regardless of allocation
choice. The empty tuple uses the fixed address one. -/
def intoBox (n : Nat) : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ xs, vs = [xs] ∧ xs.length = n
    rel := fun b vs ws => b = 0 ∧ ∃ xs p, vs = [xs] ∧ ws = [[p]] ∧
      H.read p n = some xs ∧ (n = 0 → p = 1) }

/-- Any admitted pointer yields the original value when the box is opened in the
same write-once heap. In particular a prover cannot choose different contents. -/
theorem intoBox_unbox {H : Heap} {n b b' : Nat} {vs box ws : List Value}
    (h : (intoBox n H).rel b vs box) (u : (unbox n H).rel b' box ws) :
    b = 0 ∧ b' = 0 ∧ ws = vs := by
  obtain ⟨rfl, xs, p, rfl, rfl, hread, -⟩ := h
  obtain ⟨rfl, q, ys, he, hys, rfl⟩ := u
  simp only [List.cons.injEq, and_true] at he
  subst q
  rw [hread] at hys
  cases hys
  exact ⟨rfl, rfl, rfl⟩

/-- The simple write-then-read builtin records of 2.22.0. -/
inductive Builtin where
  /-- Two integers, then their AND, XOR, OR. -/
  | bitwise
  /-- Two field elements, then their hash. -/
  | pedersen
  /-- The three input lanes, then the three output lanes. -/
  | poseidon
  /-- Two input points and a scalar, then two output coordinates. -/
  | ecOp
  deriving DecidableEq, Repr

/-- How many cells the libfunc supplies to the builtin. -/
def Builtin.inputs : Builtin → Nat
  | .bitwise | .pedersen => 2
  | .poseidon => 3
  | .ecOp => 5

/-- How many cells the libfunc reads back. -/
def Builtin.outputs : Builtin → Nat
  | .bitwise | .poseidon => 3
  | .pedersen => 1
  | .ecOp => 2

/-- Total number of cells in one builtin record. -/
def Builtin.width (op : Builtin) := op.inputs + op.outputs

/-- A sequence of one-cell arguments. -/
def singles (xs : Value) : List Value := xs.map fun x => [x]

theorem singles_inj {xs ys : Value} (h : singles xs = singles ys) : xs = ys := by
  have e := congrArg List.flatten h
  have flatten : ∀ zs : Value, (singles zs).flatten = zs := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      change ([z] :: singles zs).flatten = _
      simp [ih]
  simpa only [flatten] using e

/-- A builtin record with the advertised pointer. The VM addresses cells using
an unreduced base plus a nonnegative signed-16-bit instruction offset. Recording
the lift explicitly avoids assuming that a field addition cannot wrap. -/
def Builtin.Record (op : Builtin) (H : Heap) (ptr : Felt) (xs ys : Value) : Prop :=
  xs.length = op.inputs ∧ ys.length = op.outputs ∧
  ∃ (base : Felt) (k : Nat), k + op.width ≤ 2 ^ 15 ∧ ptr = base + Felt.ofInt k ∧
    H.Cells (base.val + k) xs ∧ H.Cells (base.val + k + op.inputs) ys

/-- The memory contract of a libfunc that exchanges one record with a builtin. -/
def builtin (op : Builtin) : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ p xs, vs = [p] :: singles xs ∧ xs.length = op.inputs
    rel := fun b vs ws => b = 0 ∧ ∃ p xs ys, vs = [p] :: singles xs ∧
      ws = [p + Felt.ofNat' op.width] :: singles ys ∧ op.Record H p xs ys }

/-- Explicit external premise for interpreting a builtin record. The proof of
a correct CASM invocation does not establish the AIR constraints on H. -/
def Builtin.Contract (op : Builtin) (H : Heap) (p : Felt) (f : Value → Value) : Prop :=
  ∀ xs ys, op.Record H p xs ys → ys = f xs

/-- With that segment contract, the observed outputs are the specified function
of the actual input cells. This applies also to an arbitrary externally
specified two-to-one hash or three-lane permutation. -/
theorem builtin_result {H : Heap} {op : Builtin} {f : Value → Value} {p : Felt}
    {b : Nat} {xs : Value} {ws : List Value} (contract : op.Contract H p f)
    (h : (builtin op H).rel b ([p] :: singles xs) ws) :
    b = 0 ∧ ws = [p + Felt.ofNat' op.width] :: singles (f xs) := by
  obtain ⟨rfl, q, args, ys, he, rfl, record⟩ := h
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, he⟩ := he
  have eq := singles_inj he
  subst args
  rw [contract _ _ record]
  exact ⟨rfl, rfl⟩

/-- The three mathematical bitwise results in their actual lane order. -/
def bitwiseOutputs : Value → Value
  | [x, y] => [Felt.ofNat' (x.val &&& y.val), Felt.ofNat' (x.val ^^^ y.val),
               Felt.ofNat' (x.val ||| y.val)]
  | _ => []

theorem bitwise_result {H : Heap} {p x y : Felt} {b : Nat} {ws : List Value}
    (contract : Builtin.bitwise.Contract H p bitwiseOutputs)
    (h : (builtin .bitwise H).rel b [[p], [x], [y]] ws) :
    b = 0 ∧ ws = [[p + Felt.ofNat' 5], [Felt.ofNat' (x.val &&& y.val)],
      [Felt.ofNat' (x.val ^^^ y.val)], [Felt.ofNat' (x.val ||| y.val)]] :=
  builtin_result (xs := [x, y]) contract h

end HairyCairoSpec.Sierra
