import HairyCairoSpec.Refine.Soundness
import HairyCairoSpec.Refine.Libfuncs.Overflow
import HairyCairoSpec.Sierra.Libfuncs.Felt252

/-! # Post-placement Lowered blocks

An operation consumes its operands and introduces the bindings of just
the chosen edge. Calls start a fresh frame, including recursive loop
helpers. Builtin cursors are ordinary linear operands. Effects share one
run context across the call tree. Both normal and panic returns carry
the concrete ABI values, including any implicit results.

The checker elaborates the saved blocks, including alignment, jumps and
fallthrough, to a linear address space. It obtains primitive relations
for that elaboration from the same declarative registry as Sierra. The
semantics below uses typed local names, block positions and function
stores. The simulation does not identify environments by assumption.
It proves that consuming, rebinding, joining and starting a new frame
commute with resolving names. -/

namespace HairyCairoSpec.Core.Lir

open HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Closed intervals in mathematical integers, including signed layouts. -/
structure Interval where
  /-- Smallest represented integer. -/
  lo : Int
  /-- Largest represented integer. -/
  hi : Int
  deriving DecidableEq, Inhabited

/-- A result range may flow to a wider range at a join. -/
def Interval.includes (dst src : Interval) : Prop :=
  dst.lo ≤ src.lo ∧ src.lo ≤ src.hi ∧ src.hi ≤ dst.hi

/-- A value from either incoming edge satisfies a common destination bound. -/
theorem Interval.join {left right dst : Interval} {x : Int}
    (hl : dst.includes left) (hr : dst.includes right)
    (edge : (left.lo ≤ x ∧ x ≤ left.hi) ∨ (right.lo ≤ x ∧ x ≤ right.hi)) :
    dst.lo ≤ x ∧ x ≤ dst.hi := by
  unfold includes at hl hr
  omega

/-- The integer carried by a layout lies in both closed bounds. -/
def Interval.contains (r : Interval) (v : Int) : Prop := r.lo ≤ v ∧ v ≤ r.hi

/-- Sum and difference use the appropriate endpoints for each operand. -/
def Interval.add (a b : Interval) : Interval := ⟨a.lo+b.lo, a.hi+b.hi⟩

/-- The minimum subtracts the maximum of the right-hand operand. -/
def Interval.sub (a b : Interval) : Interval := ⟨a.lo-b.hi, a.hi-b.lo⟩

/-- Take all four corners because both factors may have mixed signs. -/
def Interval.mul (a b : Interval) : Interval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

/-- Sound transfer for a bounded sum. -/
theorem Interval.add_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.add b).contains (x+y) := by
  unfold contains at *
  simp only [add]
  omega

/-- Sound transfer for a bounded difference. -/
theorem Interval.sub_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.sub b).contains (x-y) := by
  unfold contains at *
  simp only [sub]
  omega

private theorem scale {a : Interval} {x : Int} (c : Int) (hx : a.contains x) :
    min (c*a.lo) (c*a.hi) ≤ c*x ∧ c*x ≤ max (c*a.lo) (c*a.hi) := by
  rcases Int.le_total 0 c with h|h
  · exact ⟨Int.le_trans (Int.min_le_left ..) (Int.mul_le_mul_of_nonneg_left hx.1 h),
           Int.le_trans (Int.mul_le_mul_of_nonneg_left hx.2 h) (Int.le_max_right ..)⟩
  · exact ⟨Int.le_trans (Int.min_le_right ..) (Int.mul_le_mul_of_nonpos_left h hx.2),
           Int.le_trans (Int.mul_le_mul_of_nonpos_left h hx.1) (Int.le_max_left ..)⟩

/-- Sound transfer for a bounded product, without sign restrictions.
The checker additionally requires the resulting interval to fit the
field representation before assigning a result type. -/
theorem Interval.mul_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.mul b).contains (x*y) := by
  have l := scale a.lo hy
  have r := scale a.hi hy
  have outer := scale y hx
  rw [Int.mul_comm y a.lo, Int.mul_comm y a.hi, Int.mul_comm y x] at outer
  exact ⟨Int.le_trans (Int.le_min.mpr
           ⟨Int.le_trans (Int.min_le_left ..) l.1,Int.le_trans (Int.min_le_right ..) r.1⟩) outer.1,
         Int.le_trans outer.2 (Int.max_le.mpr
           ⟨Int.le_trans l.2 (Int.le_max_left ..),Int.le_trans r.2 (Int.le_max_right ..)⟩)⟩

/-- A closed bounded interval fits the field if it is nonempty and
no two members can differ by a whole field modulus. -/
def Interval.valid (r : Interval) : Bool :=
  decide (-(PRIME : Int) < r.lo ∧ r.lo ≤ r.hi ∧ r.hi < PRIME ∧ r.hi-r.lo < PRIME)

/-- A well-formed bounded cell determines a unique mathematical integer,
including in ranges spanning both signs. -/
theorem Interval.decode_unique {a : Interval} (valid : a.valid = true) {x y : Int}
    (hx : a.contains x) (hy : a.contains y) (eq : Felt.ofInt x = Felt.ofInt y) : x = y := by
  unfold Interval.valid at valid
  have bounds := of_decide_eq_true valid
  unfold contains at hx hy
  have cells := congrArg Fin.val eq
  by_cases positive : 0 ≤ x
  · rw [Felt.val_ofInt_of_nonneg positive (by omega)] at cells
    by_cases right : 0 ≤ y
    · rw [Felt.val_ofInt_of_nonneg right (by omega)] at cells
      omega
    · rw [Felt.val_ofInt_of_neg (by omega : y < 0) (by omega)] at cells
      omega
  · rw [Felt.val_ofInt_of_neg (by omega : x < 0) (by omega)] at cells
    by_cases right : 0 ≤ y
    · rw [Felt.val_ofInt_of_nonneg right (by omega)] at cells
      omega
    · rw [Felt.val_ofInt_of_neg (by omega : y < 0) (by omega)] at cells
      omega

/-- The runtime divisor is nonzero even if its underlying range starts at zero. -/
def Interval.quotient (a b : Interval) : Interval :=
  ⟨a.lo / b.hi, a.hi / max 1 b.lo⟩

/-- A remainder is strictly less than the actual divisor. -/
def Interval.remainder (b : Interval) : Interval := ⟨0,b.hi-1⟩

private theorem div_weaken {n lo hi : Int} (hn : 0 ≤ n) (hlo : 0 < lo) (h : lo ≤ hi) :
    n / hi ≤ n / lo := by
  exact Int.le_ediv_of_mul_le hlo (Int.le_trans
    (Int.mul_le_mul_of_nonneg_left h (Int.ediv_nonneg hn (by omega)))
    (Int.ediv_mul_le n (by omega)))

/-- Sound result bounds for bounded division. The separate hypotheses on
both intervals are exactly the nonnegative-domain tests in replay. -/
theorem Interval.div_rem_contains {a b : Interval} {x y : Int}
    (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) (hx : a.contains x) (hy : b.contains y) (nz : y ≠ 0) :
    (a.quotient b).contains (x/y) ∧ b.remainder.contains (x%y) := by
  unfold contains at *
  have positive : 0 < y := by omega
  have right : 0 < max 1 b.lo := Int.lt_of_lt_of_le (show (0:Int) < 1 by decide) (Int.le_max_left 1 b.lo)
  have bound : max 1 b.lo ≤ y := Int.max_le.mpr ⟨by omega,hy.1⟩
  refine ⟨⟨Int.le_trans (div_weaken ha positive hy.2) (Int.ediv_le_ediv positive hx.1),
            Int.le_trans (Int.ediv_le_ediv positive hx.2) (div_weaken (by omega) right bound)⟩,
          Int.emod_nonneg x nz,?_⟩
  have h := Int.emod_lt_of_pos x positive
  simp only [remainder]
  omega

/-- Split at the first integer of the right-hand arm. -/
def Interval.splitAt (a : Interval) (k : Int) : Interval × Interval :=
  (⟨a.lo,k-1⟩,⟨k,a.hi⟩)

/-- The two comparison branches refine the same integer without changing it. -/
theorem Interval.split_contains {a : Interval} {x : Int} (hx : a.contains x) (k : Int) :
    (x < k → (a.splitAt k).1.contains x) ∧ (k ≤ x → (a.splitAt k).2.contains x) := by
  unfold contains at *
  simp only [splitAt]
  omega

/-- Remove a single endpoint after testing equality. -/
def Interval.trim (a : Interval) (upper : Bool) : Interval :=
  if upper then ⟨a.lo,a.hi-1⟩ else ⟨a.lo+1,a.hi⟩

/-- The surviving branch of a trim operation has the tighter bounds. -/
theorem Interval.trim_contains {a : Interval} {x : Int} (hx : a.contains x)
    (upper : Bool) (ne : x ≠ if upper then a.hi else a.lo) :
    (a.trim upper).contains x := by
  cases upper <;> simp [contains, trim] at * <;> omega


/-- Concrete representation of a value at the block boundary. -/
inductive Representation where
  /-- One canonical field element. -/
  | felt
  /-- A scalar with a checked, closed layout interval. -/
  | bounded (range : Interval)
  /-- A pair of unsigned 128-bit limbs, low first. -/
  | limbs
  /-- Structures, enums including PanicResult, tokens, and other layouts. -/
  | opaqueValue
  deriving DecidableEq, Inhabited

/-- Numerical interpretation of the cells of a lowered value. An opaque
type delegates its interpretation to the corresponding Sierra primitive.
A concrete bounded interval still needs the validity check for uniqueness. -/
def Representation.realizes : Representation → Refine.Value → Prop
  | .opaqueValue, _ => True
  | .felt, [_] => True
  | .bounded r, [cell] => ∃ n, r.contains n ∧ cell = Felt.ofInt n
  | .limbs, [lo,hi] => lo.val < 2^128 ∧ hi.val < 2^128
  | _, _ => False

/-- Decoding the two concrete limbs recovers both cells, in low-first order. -/
theorem Representation.limbs_exact {lo hi : Felt} (ok : Representation.limbs.realizes [lo,hi]) :
    let n := lo.val + 2^128 * hi.val
    n < 2^256 ∧ n % (2^128) = lo.val ∧ n / (2^128) = hi.val := by
  change lo.val < 2^128 ∧ hi.val < 2^128 at ok
  dsimp only
  omega

/-- The three bounded binary operations whose cell-level meanings are
ordinary felt operations. Replay uses these same interval images. -/
inductive BoundedOp where
  /-- Sum. -/
  | add
  /-- Difference. -/
  | sub
  /-- Product. -/
  | mul

/-- Integer arithmetic before embedding. -/
def BoundedOp.onInt : BoundedOp → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Operation supplied to the Sierra field relation. -/
def BoundedOp.onCell : BoundedOp → Felt → Felt → Felt
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Interval arithmetic used for checking the destination type. -/
def BoundedOp.image : BoundedOp → Interval → Interval → Interval
  | .add => Interval.add
  | .sub => Interval.sub
  | .mul => Interval.mul

private theorem embed (x : Int) :
    ((Felt.ofInt x).val : Int) = x % (PRIME : Int) := by
  rw [Felt.val_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by rw [PRIME_eq]; decide))]

private theorem arithmetic (op : BoundedOp) (x y : Int) :
    op.onCell (Felt.ofInt x) (Felt.ofInt y) = Felt.ofInt (op.onInt x y) := by
  cases op with
  | add => exact Refine.encode_add x y
  | sub => exact Refine.encode_sub x y
  | mul =>
    change Felt.ofInt x * Felt.ofInt y = Felt.ofInt (x*y)
    apply Fin.ext
    apply Int.natCast_inj.mp
    rw [Felt.val_mul, Int.natCast_emod, Int.natCast_mul, embed, embed, embed, Int.mul_emod x y (PRIME : Int)]

/-- On typed inputs, the actual Sierra relation for bounded field
arithmetic returns precisely the embedded integer result. In the
validated output interval this integer is the unique decoding. -/
theorem BoundedOp.result (op : BoundedOp) {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) (ok : (op.image a b).valid = true)
    {branch : Nat} {outs : List Refine.Value}
    (step : (felt252BinOp op.onCell).rel branch [[Felt.ofInt x],[Felt.ofInt y]] outs) :
    branch = 0 ∧ outs = [[Felt.ofInt (op.onInt x y)]] ∧
    (Representation.bounded (op.image a b)).realizes [Felt.ofInt (op.onInt x y)] ∧
    ∀ n, (op.image a b).contains n → outs = [[Felt.ofInt n]] → n = op.onInt x y := by
  have hit : (op.image a b).contains (op.onInt x y) := by
    cases op with
    | add => exact Interval.add_contains hx hy
    | sub => exact Interval.sub_contains hx hy
    | mul => exact Interval.mul_contains hx hy
  obtain ⟨rfl,u,v,h,rfl⟩ := step
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl,rfl⟩ := h
  rw [arithmetic]
  refine ⟨rfl,rfl,⟨_,hit,rfl⟩,?_⟩
  intro n hn equality
  simp only [List.cons.injEq, and_true] at equality
  exact Interval.decode_unique ok hn hit equality.symm


/-- The type and representation are fixed for the lifetime of an SSA name. -/
structure Local where
  /-- Original lowered variable number. -/
  source : Nat
  /-- Concrete layout ID. -/
  typeId : Nat
  /-- Checked representation shared by all incoming edges. -/
  repr : Representation
  deriving DecidableEq, Inhabited

/-- Function-local assignment of numbered slots to typed names. -/
abbrev Scope := Array Local

/-- Keep the slot as well as the full original binding. No assumption
about hash tables or a proof-irrelevant inverse map is needed. -/
abbrev Binder := Nat × Local

/-- Resolve an occurrence in one function. Missing slots are rejected
by replay before execution, so the fallback is unobservable there. -/
def bindName (scope : Scope) (slot : Nat) : Binder :=
  (slot, scope[slot]?.getD default)

/-- Operands and results in the order required by the ABI. -/
def names (scope : Scope) (slots : List Nat) : List Binder :=
  slots.map (bindName scope)

/-- A store is indexed by a typed binding, not a bare slot number. -/
abbrev Store := Binder → Option Refine.Value

/-- Read the arguments simultaneously. -/
def read (s : Store) (xs : List Binder) : Option (List Refine.Value) := xs.mapM s

/-- Drop all consumed operands, including linear builtin tokens. -/
def consume (s : Store) (xs : List Binder) : Store := fun x =>
  if x ∈ xs then none else s x

/-- Bind the results of the selected edge. Shadowing a consumed name
is permitted, for example by a store that materialises its operand. -/
def assign (s : Store) : List Binder → List Refine.Value → Store
  | x :: xs, v :: vs => assign (fun y => if y = x then some v else s y) xs vs
  | _, _ => s

/-- Fresh call frame. -/
def parameters (xs : List Binder) (vs : List Refine.Value) : Store :=
  assign (fun _ => none) xs vs

/-- A statement's originating block and offset in the elaborated block. -/
structure Position where
  /-- Function index. -/
  fn : Nat
  /-- Lowered block ID. -/
  block : Nat
  /-- Offset including any alignment instruction. -/
  offset : Nat
  /-- Operation name, or return. -/
  op : String
  deriving Inhabited

/-- Physical address and the corresponding source position. -/
abbrev Point := Nat × Position

/-- The replayed placement of all blocks and their local names. -/
structure Layout where
  /-- Indexed by statement number. -/
  positions : Array Position
  /-- Indexed by function number. -/
  scopes : Array Scope

/-- Resolve a program counter to a block position. -/
def Layout.point (l : Layout) (pc : Nat) : Point := (pc,l.positions[pc]?.getD default)

/-- Scope in which a function entry executes. -/
def Layout.scope (l : Layout) (entry : Nat) : Scope :=
  l.scopes[(l.point entry).2.fn]?.getD #[]

/-- Instructions after resolving block labels and assigning primitive meanings. -/
inductive Instruction where
  /-- Return all ABI outputs, normal or panic. -/
  | finish (xs : List Binder)
  /-- An operation with one or more alternative control-flow edges. -/
  | apply (sem : ExecSem) (args : List Binder) (edges : List (Point × List Binder))
  /-- A direct, possibly recursive, call and its continuation. -/
  | call (callee : Scope) (entry : Point) (params args results : List Binder) (resumeAt : Point)

/-- Code indexed by frame and block position. -/
abbrev Code := Scope → Point → Option Instruction

/-- An execution of the resolved blocks. No termination assumption is
needed. Calls re-enter the same program with a separate typed store. -/
inductive Returns (code : Code) (h : RunContext) :
    Scope → Point → Store → List Refine.Value → Prop where
  /-- Execute an explicit return. -/
  | finish {g : Scope} {i : Point} {s : Store} {xs : List Binder} {vs : List Refine.Value} :
      code g i = some (.finish xs) → read s xs = some vs → Returns code h g i s vs
  /-- Evaluate an operation and follow the selected continuation. -/
  | apply {g : Scope} {i : Point} {s : Store} {sem : ExecSem} {args : List Binder}
      {edges : List (Point × List Binder)} {b : Nat} {ins outs : List Refine.Value}
      {dst : Point} {xs : List Binder} {vs : List Refine.Value} :
      code g i = some (.apply sem args edges) → read s args = some ins →
      (sem h).pre ins → (sem h).rel b ins outs → edges[b]? = some (dst,xs) →
      outs.length = xs.length → Returns code h g dst (assign (consume s args) xs outs) vs →
      Returns code h g i s vs
  /-- Execute a call and then the caller's continuation. -/
  | call {g k : Scope} {i entry next : Point} {s : Store} {ps args xs : List Binder}
      {ins outs vs : List Refine.Value} :
      code g i = some (.call k entry ps args xs next) → read s args = some ins →
      Returns code h k entry (parameters ps ins) outs → outs.length = xs.length →
      Returns code h g next (assign (consume s args) xs outs) vs → Returns code h g i s vs

/-- Interpretation of the replayed block stream at a particular frame.
The lookup supplied to this function is on the *reconstructed* code. -/
def resolve (l : Layout) (p : Nat → Option PStmt) : Code := fun g i =>
  match p i.1 with
  | some (.ret xs) => some (.finish (names g xs))
  | some (.invoke sem args edges) =>
      some (.apply sem (names g args) (edges.map fun e => (l.point e.1, names g e.2)))
  | some (.call entry ps args xs) =>
      some (.call (l.scope entry) (l.point entry) (names (l.scope entry) ps)
        (names g args) (names g xs) (l.point (i.1 + 1)))
  | none => none

/-- Only matching typed names can read the related Sierra cell lists. -/
def related (g : Scope) (v : Env Refine.Value) : Store := fun x =>
  if x = bindName g x.1 then v.find? x.1 else none

/-- Interpreting a slot as its typed lowered name preserves exactly the
numerical facts established about that slot. No typing premise is
manufactured for arbitrary, possibly malformed, initial values. -/
theorem realizes_related (g : Scope) (v : Env Refine.Value) :
    (∀ key cells, related g v key = some cells → key.2.repr.realizes cells) ↔
    (∀ slot cells, v.find? slot = some cells → (bindName g slot).2.repr.realizes cells) := by
  constructor
  · intro h slot cells found
    apply h (bindName g slot) cells
    simpa [related,bindName] using found
  · intro h key cells found
    unfold related at found
    split at found
    · rename_i same
      rw [same]
      exact h key.1 cells found
    · cases found

/-- Reading by resolved name is reading by slot. -/
theorem read_related (g : Scope) (v : Env Refine.Value) (xs : List Nat) :
    read (related g v) (names g xs) = v.get xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have here : related g v (bindName g x) = v.find? x := by simp [related, bindName]
    simp only [read, names, Env.get, List.map_cons, List.mapM_cons] at ih ⊢
    rw [here, ih]

/-- Consuming by resolved name is dropping the slots. -/
theorem consume_related (g : Scope) (v : Env Refine.Value) (xs : List Nat) :
    consume (related g v) (names g xs) = related g (v.drop xs) := by
  funext x
  unfold consume related
  rw [Env.find?_drop]
  by_cases same : x = bindName g x.1
  · have mem : x ∈ names g xs ↔ x.1 ∈ xs := by
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact hy
      · intro h
        exact List.mem_map.mpr ⟨x.1,h,same.symm⟩
    simp only [ite_eq_left same]
    simp [mem]
  · simp [same]

private theorem replace_related (g : Scope) (v : Env Refine.Value) (x : Nat) (a : Refine.Value) :
    (fun y => if y = bindName g x then some a else related g v y) =
      related g (v.set x a) := by
  funext y
  unfold related
  rw [Env.find?_set]
  by_cases h : y.1 = x
  · subst x
    by_cases e : y = bindName g y.1
    · simp only [ite_eq_left e, ↓reduceIte]
    · simp only [ite_eq_right e]
  · have neq : y ≠ bindName g x := fun e => h (congrArg Prod.fst e)
    simp [h,neq]

/-- Binding by resolved name is binding the slots. -/
theorem assign_related (g : Scope) (v : Env Refine.Value) (xs : List Nat)
    (vs : List Refine.Value) :
    assign (related g v) (names g xs) vs = related g (v.setAll xs vs) := by
  induction xs generalizing v vs with
  | nil => rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons a vs =>
      simp only [names, List.map_cons, assign, Env.setAll, replace_related]
      exact ih _ _

/-- Related input stores at a fresh function entry. -/
theorem parameters_related (g : Scope) (xs : List Nat) (vs : List Refine.Value) :
    parameters (names g xs) vs = related g (Env.ofList xs vs) := by
  have empty : (fun _ : Binder => (none : Option Refine.Value)) = related g [] := by
    funext x
    simp [related, Env.find?]
  unfold parameters Env.ofList
  rw [empty, assign_related]

/-- Backward simulation for a replayed layout. This works for arbitrary
effectful primitive relations and for unbounded call depth. -/
theorem backward {l : Layout} {p : Nat → Option PStmt} {h : RunContext} {i : Nat}
    {v : Env Refine.Value} {vs : List Refine.Value} (run : Refine.Returns p h i v vs) (g : Scope) :
    Returns (resolve l p) h g (l.point i) (related g v) vs := by
  induction run generalizing g with
  | @ret i v args vals code got =>
    apply Returns.finish (xs := names g args)
    · simp only [resolve, Layout.point, code]
    · rw [read_related, got]
  | @invoke i v sem args edges b ins outs dst xs vals code got pre rel edge len _ ih =>
    refine Returns.apply (sem := sem) (args := names g args)
      (edges := edges.map fun e => (l.point e.1,names g e.2)) (b := b)
      (ins := ins) (outs := outs) (dst := l.point dst) (xs := names g xs) ?_ ?_ pre rel ?_ ?_ ?_
    · simp only [resolve, Layout.point, code]
    · rw [read_related, got]
    · simp [List.getElem?_map, edge]
    · simpa [names] using len
    · rw [consume_related, assign_related]
      exact ih g
  | @call i v entry ps args xs ins outs vals code got _ len _ inner outer =>
    refine Returns.call (k := l.scope entry) (entry := l.point entry) (next := l.point (i+1))
      (ps := names (l.scope entry) ps) (args := names g args) (xs := names g xs)
      (ins := ins) (outs := outs) ?_ ?_ ?_ ?_ ?_
    · simp only [resolve, Layout.point, code]
    · rw [read_related, got]
    · rw [parameters_related]
      exact inner _
    · simpa [names] using len
    · rw [consume_related, assign_related]
      exact outer g

/-- A finite Lowered execution prefix that attempts to apply a primitive
outside its semantic domain. A panic result is an ordinary return, never
one of these counterexamples. Failure may occur in any recursive frame. -/
inductive IllTyped (code : Code) (h : RunContext) : Scope → Point → Store → Prop where
  /-- The current primitive observes an inadmissible tuple. -/
  | here {g : Scope} {i : Point} {s : Store} {sem : ExecSem} {args : List Binder}
      {edges : List (Point × List Binder)} {ins : List Refine.Value} :
      code g i = some (.apply sem args edges) → read s args = some ins →
      ¬ (sem h).pre ins → IllTyped code h g i s
  /-- Follow a valid operation and one branch to the failure. -/
  | apply {g : Scope} {i : Point} {s : Store} {sem : ExecSem} {args : List Binder}
      {edges : List (Point × List Binder)} {b : Nat} {ins outs : List Refine.Value}
      {dst : Point} {xs : List Binder} :
      code g i = some (.apply sem args edges) → read s args = some ins →
      (sem h).pre ins → (sem h).rel b ins outs → edges[b]? = some (dst,xs) →
      outs.length = xs.length → IllTyped code h g dst (assign (consume s args) xs outs) →
      IllTyped code h g i s
  /-- The failing invocation is inside the called function. -/
  | callIn {g k : Scope} {i entry next : Point} {s : Store} {ps args xs : List Binder}
      {ins : List Refine.Value} :
      code g i = some (.call k entry ps args xs next) → read s args = some ins →
      IllTyped code h k entry (parameters ps ins) → IllTyped code h g i s
  /-- The callee returns successfully and execution later reaches the failure. -/
  | callRet {g k : Scope} {i entry next : Point} {s : Store} {ps args xs : List Binder}
      {ins outs : List Refine.Value} :
      code g i = some (.call k entry ps args xs next) → read s args = some ins →
      Returns code h k entry (parameters ps ins) outs → outs.length = xs.length →
      IllTyped code h g next (assign (consume s args) xs outs) → IllTyped code h g i s

/-- The same simulation that transports returns also transports reachable
precondition violations. It needs no argument validity or preservation
invariant, including for callees. -/
theorem backward_ill {l : Layout} {p : Nat → Option PStmt} {h : RunContext} {i : Nat}
    {v : Env Refine.Value} (bad : Refine.IllTyped p h i v) (g : Scope) :
    IllTyped (resolve l p) h g (l.point i) (related g v) := by
  induction bad generalizing g with
  | @here i v sem args edges ins code got invalid =>
    refine IllTyped.here (sem := sem) (args := names g args)
      (edges := edges.map fun e => (l.point e.1,names g e.2)) (ins := ins) ?_ ?_ invalid
    · simp only [resolve, Layout.point, code]
    · rw [read_related, got]
  | @invoke i v sem args edges b ins outs dst xs code got pre rel edge len _ ih =>
    refine IllTyped.apply (sem := sem) (args := names g args)
      (edges := edges.map fun e => (l.point e.1,names g e.2)) (b := b)
      (ins := ins) (outs := outs) (dst := l.point dst) (xs := names g xs) ?_ ?_ pre rel ?_ ?_ ?_
    · simp only [resolve, Layout.point, code]
    · rw [read_related, got]
    · simp [List.getElem?_map, edge]
    · simpa [names] using len
    · rw [consume_related, assign_related]
      exact ih g
  | @callIn i v entry ps args xs ins code got _ ih =>
    refine IllTyped.callIn (k := l.scope entry) (entry := l.point entry) (next := l.point (i+1))
      (ps := names (l.scope entry) ps) (args := names g args) (xs := names g xs)
      (ins := ins) ?_ ?_ ?_
    · simp only [resolve, Layout.point, code]
    · rw [read_related, got]
    · rw [parameters_related]
      exact ih _
  | @callRet i v entry ps args xs ins outs code got run len _ ih =>
    refine IllTyped.callRet (k := l.scope entry) (entry := l.point entry) (next := l.point (i+1))
      (ps := names (l.scope entry) ps) (args := names g args) (xs := names g xs)
      (ins := ins) (outs := outs) ?_ ?_ ?_ ?_ ?_
    · simp only [resolve, Layout.point, code]
    · rw [read_related, got]
    · rw [parameters_related]
      exact backward run _
    · simpa [names] using len
    · rw [consume_related, assign_related]
      exact ih g

/-! The converse simulation. Resolving the local names cannot introduce a new
return value or a failing precondition, including in a nested call. -/

/-- An edge of a resolved branch comes from an edge of the statement. -/
theorem mapped_edge {l : Layout} {g : Scope} {edges : List (Nat × List Nat)}
    {b : Nat} {dst : Point} {xs : List Binder}
    (e : (edges.map fun r => (l.point r.1,names g r.2))[b]? = some (dst,xs)) :
    ∃ pc vars, edges[b]? = some (pc, vars) ∧ dst = l.point pc ∧ xs = names g vars := by
  rw [List.getElem?_map] at e
  cases h : edges[b]? with
  | none => simp [h] at e
  | some pair =>
    rcases pair with ⟨pc, vars⟩
    rw [h] at e
    cases e
    exact ⟨pc, vars, rfl, rfl, rfl⟩

theorem forward {l : Layout} {p : Nat → Option PStmt} {h : RunContext} {i : Point}
    {g : Scope} {s : Store} {v : Env Refine.Value} {vs : List Refine.Value}
    (run : Returns (resolve l p) h g i s vs) (eq : s = related g v) :
    Refine.Returns p h i.1 v vs := by
  induction run generalizing v with
  | @finish g i s xs vs op got =>
    subst s
    unfold resolve at op
    split at op <;> cases op
    rw [read_related] at got
    exact .ret (by assumption) got
  | @apply g i s sem args edges b ins outs dst xs vs op got pre rel edge len _ ih =>
    subst s
    unfold resolve at op
    split at op <;> cases op
    rw [read_related] at got
    obtain ⟨pc, vars, branch, rfl, rfl⟩ := mapped_edge edge
    refine .invoke (by assumption) got pre rel branch (by simpa [names] using len) ?_
    exact ih (by rw [consume_related, assign_related])
  | @call g k i entry next s ps args xs ins outs vs op got _ len _ inner outer =>
    subst s
    unfold resolve at op
    split at op <;> cases op
    rw [read_related] at got
    refine .call (by assumption) got (inner (parameters_related ..)) (by simpa [names] using len) ?_
    exact outer (by rw [consume_related, assign_related])

theorem forward_ill {l : Layout} {p : Nat → Option PStmt} {h : RunContext} {i : Point}
    {g : Scope} {s : Store} {v : Env Refine.Value}
    (bad : IllTyped (resolve l p) h g i s) (eq : s = related g v) :
    Refine.IllTyped p h i.1 v := by
  induction bad generalizing v with
  | @here g i s sem args edges ins op got invalid =>
    subst s
    unfold resolve at op
    split at op <;> cases op
    rw [read_related] at got
    exact .here (by assumption) got invalid
  | @apply g i s sem args edges b ins outs dst xs op got pre rel edge len _ ih =>
    subst s
    unfold resolve at op
    split at op <;> cases op
    rw [read_related] at got
    obtain ⟨pc, vars, branch, rfl, rfl⟩ := mapped_edge edge
    refine .invoke (by assumption) got pre rel branch (by simpa [names] using len) ?_
    exact ih (by rw [consume_related, assign_related])
  | @callIn g k i entry next s ps args xs ins op got _ ih =>
    subst s
    unfold resolve at op
    split at op <;> cases op
    rw [read_related] at got
    exact .callIn (by assumption) got (ih (parameters_related ..))
  | @callRet g k i entry next s ps args xs ins outs op got run len _ ih =>
    subst s
    unfold resolve at op
    split at op <;> cases op
    rw [read_related] at got
    refine .callRet (by assumption) got (forward run (parameters_related ..))
      (by simpa [names] using len) ?_
    exact ih (by rw [consume_related, assign_related])

end HairyCairoSpec.Core.Lir
