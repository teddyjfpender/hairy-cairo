import HairyCairoSpec.Sierra.Libfuncs.Circuit

/-! # Circuit evaluation and modular builtin contracts

The local refinement records the constant, descriptor pointers, modulus,
actual count and branch. Separately, the builtin contract interprets
the recorded batch as modular equations. The host hint never supplies
an assumed answer or determines which table entries are checked.
-/

namespace HairyCairoSpec.Sierra.Circuit

/-- The three field offsets of a modular builtin equation. The verifier
for a failed inverse also constructs a row dynamically. -/
structure Row where
  /-- First operand offset. -/
  left : Felt
  /-- Second operand offset. -/
  right : Felt
  /-- Output offset. -/
  out : Felt

/-- A row in memory. -/
def Row.cells (r : Row) : Value := [r.left, r.right, r.out]

/-- The four-cell offsets of a gate equation. -/
def Triple.row (t : Triple) : Row :=
  ⟨Felt.ofInt (4*t.a), Felt.ofInt (4*t.b), Felt.ofInt (4*t.c)⟩

theorem rows_words (ts : List Triple) :
    (ts.map Triple.row).flatMap Row.cells = (ts.flatMap Triple.words).map Felt.ofInt := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih, Row.cells, Triple.words, Triple.row]

theorem rows_size (ts : List Triple) : ((ts.map Triple.row).flatMap Row.cells).length =
    3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, List.length_cons]
    have h : t.row.cells.length = 3 := rfl
    omega

/-- A four-limb value at the indicated cell offset. -/
def LimbValue (H : Heap) (base offset : Felt) (xs : Value) : Prop :=
  xs.length = 4 ∧ H.Cells (base + offset).val xs ∧ Small xs

/-- Four cells at the indicated offset, with no limb bound. -/
def LimbCells (H : Heap) (base offset : Felt) (zs : Value) : Prop :=
  zs.length = 4 ∧ H.Cells (base + offset).val zs

/-- The arithmetic statement of one modular equation, tied to the
contents of the values buffer at the three supplied offsets. The output
operand carries no `Small` bound: no consumer uses one (minimised for
issue #44; the operands keep theirs, which `Failure.invalid` needs). -/
def Equation (op : Nat → Nat → Nat) (H : Heap) (base : Felt) (m : Value) (r : Row) : Prop :=
  ∃ x y z, LimbValue H base r.left x ∧ LimbValue H base r.right y ∧ LimbCells H base r.out z ∧
    op (word x) (word y) % word m = word z % word m

/-- External AddMod or MulMod and value-limb premises, at this specific
builtin pointer. The header and all rows must occur in the same heap. -/
def BatchContract (op : Nat → Nat → Nat) (H : Heap) (ptr : Felt) : Prop :=
  ∀ (base start : Felt) (m : Value) (rows : List Row),
    m.length = 4 → Small m → 1 < word m → rows.length < 2^96 →
    Region H ptr (m ++ [base,start,Felt.ofNat' rows.length]) →
    H.Cells start.val (rows.flatMap Row.cells) →
    ∀ r ∈ rows, Equation op H base m r

/-- Runtime inputs to the evaluator. -/
structure Query where
  /-- Current AddMod pointer. -/
  add : Felt
  /-- Current MulMod pointer. -/
  mul : Felt
  /-- First addition triple. -/
  adds : Felt
  /-- Requested additions. -/
  na : Felt
  /-- First multiplication triple. -/
  muls : Felt
  /-- Requested multiplications. -/
  nm : Felt
  /-- First cell after the raw inputs. -/
  tail : Felt
  /-- Modulus in little-endian order. -/
  m : Value

/-- The four cells identifying both batches. -/
def Query.header (q : Query) : Value := [q.adds,q.na,q.muls,q.nm]

/-- Raw evaluation inputs including the typed zero and one. -/
def Query.args (q : Query) : List Value :=
  [[q.add], [q.mul], q.header, [q.tail], q.m, [0], [1]]

/-- Recovered start address of the values segment. -/
def Query.base (q : Query) (l : Layout) : Felt := q.tail - Felt.ofNat' l.inputEnd

/-- The initial value and both builtin records. With no addition gates
there is no AddMod write. The MulMod count comes from its seventh cell. -/
def Query.records (q : Query) (l : Layout) (H : Heap) (actual : Felt) : Prop :=
  H.Cells (q.base l).val [1,0,0,0] ∧
  (0 < l.adds.length → Region H q.add (q.m ++ [q.base l,q.adds,q.na])) ∧
  Region H q.mul (q.m ++ [q.base l,q.muls,actual])

/-- The actual batch widths fix both pointer advances. -/
def Query.next (q : Query) (l : Layout) (actual : Felt) : List Value :=
  [[q.add + Felt.ofNat' (7*l.adds.length)], [q.mul + actual * Felt.ofInt 7]]

/-- Success returns exactly the base and modulus. -/
def Query.outputs (q : Query) (l : Layout) : List Value :=
  q.next l q.nm ++ [q.base l :: q.m]

/-- A failure binds the first missing gate to the original descriptor. -/
def Query.token (q : Query) (l : Layout) (actual : Felt) : Value :=
  [q.muls,q.nm,actual,q.base l] ++ q.m

/-- Partial outputs and the additional failure token. -/
def Query.failure (q : Query) (l : Layout) (actual : Felt) : List Value :=
  q.next l actual ++ [(q.base l :: q.m) ++ [actual], q.token l actual]

/-- Scope of an individual evaluation. A mismatched count alone
produces a token, never a proof of an arithmetic failure. -/
def evaluate (l : Layout) : HeapSem := fun H =>
  { branches := 2
    pre := fun vs => vs[5]? = some [0] ∧ vs[6]? = some [1]
    rel := fun b vs ws => ∃ q : Query, vs = q.args ∧ q.m.length = 4 ∧
      ((b = 0 ∧ q.records l H q.nm ∧ ws = q.outputs l) ∨
       (b = 1 ∧ ∃ actual, actual ≠ q.nm ∧ q.records l H actual ∧ ws = q.failure l actual)) }

theorem Query.args_inj {q q' : Query} (h : q.args = q'.args) : q = q' := by
  cases q
  cases q'
  simp only [args, header, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, ⟨rfl,rfl,rfl,rfl⟩, rfl, rfl⟩ := h
  rfl

theorem split_cells {H : Heap} {p : Nat} {xs ys : Value}
    (h : H.Cells p (xs ++ ys)) : H.Cells p xs ∧ H.Cells (p + xs.length) ys := by
  induction xs generalizing p with
  | nil => exact ⟨trivial, h⟩
  | cons x xs ih =>
    obtain ⟨first, second⟩ := ih h.2
    exact ⟨⟨h.1,first⟩, by rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]; exact second⟩

/-- A complete evaluation of a loaded descriptor checks the equations
of exactly the graph's addition and multiplication tables. Counts and
pointers are tied to the descriptor by the actual input values. -/
theorem evaluated {H : Heap} {l : Layout} {q : Query} {ws : List Value}
    (desc : (descriptor l H).rel 0 [] [q.header])
    (bounded : q.adds.val + l.words.length < PRIME) (length : l.words.length < 2^96)
    (run : (evaluate l H).rel 0 q.args ws) (small : Small q.m) (modulus : 1 < word q.m)
    (add : BatchContract (· + ·) H q.add) (mul : BatchContract (· * ·) H q.mul) :
    ws = q.outputs l ∧ H.Cells (q.base l).val [1,0,0,0] ∧
    (∀ t ∈ l.adds, Equation (· + ·) H (q.base l) q.m t.row) ∧
    (∀ t ∈ l.muls, Equation (· * ·) H (q.base l) q.m t.row) := by
  obtain ⟨q', eq, width, ⟨-, recs, result⟩ | ⟨bad, -⟩⟩ := run
  case inr => cases bad
  cases Query.args_inj eq
  obtain ⟨one, writes, product⟩ := recs
  obtain ⟨-, -, p, hp, data⟩ := desc
  simp only [Query.header, Layout.header, List.cons.injEq, and_true] at hp
  obtain ⟨rfl, aCount, mPtr, mCount⟩ := hp
  have cap := l.wordCount
  have mulAddr : q.muls.val = q.adds.val + 3*l.adds.length := by
    rw [mPtr, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (show 3*l.adds.length < PRIME by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [Layout.words, List.flatMap_append, List.map_append, ← rows_words] at data
  obtain ⟨as, ms⟩ := split_cells data
  rw [rows_size, ← mulAddr] at ms
  refine ⟨result, one, ?_, ?_⟩
  · intro t ht
    have w := writes (List.length_pos_of_mem ht)
    rw [aCount] at w
    apply add _ q.adds _ (l.adds.map Triple.row) width small modulus
      (by rw [List.length_map]; omega) (by rw [List.length_map]; exact w) as
    exact List.mem_map_of_mem ht
  · intro t ht
    rw [mCount] at product
    apply mul _ q.muls _ (l.muls.map Triple.row) width small modulus
      (by rw [List.length_map]; omega) (by rw [List.length_map]; exact product) ms
    exact List.mem_map_of_mem ht

end HairyCairoSpec.Sierra.Circuit
