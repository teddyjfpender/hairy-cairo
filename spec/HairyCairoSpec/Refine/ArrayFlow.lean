import HairyCairoSpec.Refine.DictFlow
import HairyCairoSpec.Refine.Recorded

/-! # What the arrays of a whole execution hold

An `Array<T>` value is two pointers. `WriteOnce.Holds` says which list they
denote, one operation at a time. This file follows the lists through a whole
execution. No theorem here mentions a memory contract, freshness or
disjointness.

* `Held W n v xs`: the value `v` denotes the list `xs` of elements of `n` cells,
  and `Made W n v xs`: the invocations made so far built exactly that list. A
  list is made by `array_new`, by appending the value an `array_append` was
  given, by popping, slicing, or viewing a boxed tuple as a span, or it was
  given to the run by its caller.
* `Op.Effect` is the content relation of each operation: what the output holds,
  in terms of what the input held. `Op.effect` proves it.
* `Content` says where the arrays and boxes are inside a value, through
  structs, enums, boxes and arrays of arrays. `Content.Valid` gives each of
  them its list.
* `Plan.Ok` is a decidable check of a program, and `Plan.contents` the result:
  along every returning execution each operation has its `Effect`, and the
  returned values are valid for the claimed contents.

Three premises stay. The program is the recorded one (`Refine/Recorded.lean`),
which the certified code gives. Memory is indexed by field elements
(`FieldMemory`). The run puts fewer than `2 ^ 128` cells into arrays
(`World.bound`), counting those its caller passed in.

Where the analysis knows nothing of a value it says `plain`, which claims
nothing. So the check does not refuse a program for an operation it does not
follow, and an array that comes back from a system call is `plain`.
-/

namespace HairyCairoSpec.Refine.ArrayFlow

open HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Refine.WriteOnce
open HairyCairoSpec.Refine.DictFlow (Call)

/-! ## The invocations of an execution -/

/-- `Returns`, with every invocation it performs, in order, callees included.
It keeps the precondition of each one. `DictFlow.Traced` does not, and the
index bounds of `array_get` and `array_slice` are preconditions. -/
inductive Traced (P : Nat → Option PStmt) (H : RunContext) :
    Nat → Env Value → List Value → List Call → Prop where
  /-- `return(args)`. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Traced P H i V vs []
  /-- An invocation, then the rest. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} {es : List Call} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Traced P H t ((V.drop args).setAll xs outs) vs es → Traced P H i V vs (⟨i, vals, outs⟩ :: es)
  /-- A call: the callee's invocations, then the rest of the caller's. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} {es₁ es₂ : List Call} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Traced P H entry (Env.ofList ps vals) rets es₁ → rets.length = xs.length →
      Traced P H (i + 1) ((V.drop args).setAll xs rets) vs es₂ → Traced P H i V vs (es₁ ++ es₂)

/-- Every returning execution has its list of invocations. -/
theorem traced {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value} {vs : List Value}
    (h : Returns P H i V vs) : ∃ es, Traced P H i V vs es := by
  induction h with
  | ret hp hv => exact ⟨_, .ret hp hv⟩
  | invoke hp hv pre rel br len _ ih => exact ⟨_, .invoke hp hv pre rel br len ih.choose_spec⟩
  | call hp hv _ len _ l r => exact ⟨_, .call hp hv l.choose_spec len r.choose_spec⟩

/-! ## Contents -/

/-- Where the arrays and boxes of a value are. -/
inductive Content where
  /-- Nothing is claimed. -/
  | plain
  /-- An array, or a snapshot of one, of elements of `n` cells. -/
  | array (n : Nat) (inner : Content)
  /-- A pointer to `n` cells. -/
  | box (n : Nat) (inner : Content)
  /-- The first `n` cells, then the rest. -/
  | pair (n : Nat) (a b : Content)
  /-- An enum value. With selector `sel` the payload follows `pad` cells of
  padding and has content `a`. With another selector the value has content `b`. -/
  | variant (sel : Felt) (pad : Nat) (a b : Content)
  deriving DecidableEq, Repr

/-- The width and the content of a variable. -/
abbrev Slot := Nat × Content

/-- A libfunc, as the lists see it. -/
inductive Op where
  /-- Nothing is known of the outputs. -/
  | other
  /-- The outputs are the inputs. -/
  | keep
  /-- Both outputs are the input: `dup`, `snapshot_take`. -/
  | dup
  /-- The output is the second input. -/
  | store
  /-- The output has the cells of all inputs. -/
  | join
  /-- The outputs are the input, cut into these widths. -/
  | cut (sizes : List Nat)
  /-- The output is an enum value with this selector and padding, of a type with this content. -/
  | inject (sel : Felt) (pad : Nat) (shape : Content)
  /-- Branch `b` takes selector `cases[b].1` and gives the payload after `cases[b].2` cells. -/
  | select (cases : List (Felt × Nat))
  /-- `array_new` of a type with these elements. -/
  | new (n : Nat) (inner : Content)
  /-- `array_append`. -/
  | append
  /-- `array_pop_front` and `array_snapshot_pop_front`. -/
  | popFront (n : Nat)
  /-- `array_snapshot_pop_back`. -/
  | popBack (n : Nat)
  /-- `array_get`. -/
  | get (n : Nat)
  /-- `array_len`. -/
  | len (n : Nat)
  /-- `array_slice`. -/
  | slice (n : Nat)
  /-- `span_from_tuple`: a box of `m` elements of `n` cells. -/
  | span (m n : Nat)
  /-- `into_box`. -/
  | intoBox (n : Nat)
  /-- `unbox`. -/
  | unbox (n : Nat)
  deriving DecidableEq, Repr

/-- What the relation of a libfunc must say for its `Op`. -/
def Op.Meaning (H : Heap) : Op → Nat → List Value → List Value → Prop
  | .other, _, _, _ => True
  | .keep, _, ins, outs => outs = ins
  | .dup, _, ins, outs => outs = ins ++ ins
  | .store, _, ins, outs => outs = ins.drop 1
  | .join, _, ins, outs => outs = [ins.flatten]
  | .cut sizes, _, ins, outs => ∃ v, ins = [v] ∧ outs = splitBy sizes v
  | .inject sel pad _, _, ins, outs => ∃ v, ins = [v] ∧ outs = [sel :: (List.replicate pad 0 ++ v)]
  | .select cases, b, ins, outs => ∃ sel pad inner, cases[b]? = some (sel, pad) ∧
      ins = [sel :: inner] ∧ outs = [inner.drop pad]
  | .new _ _, b, ins, outs => arrayNew.rel b ins outs
  | .append, b, ins, outs => arrayAppend.rel b ins outs ∧ AppendStored H ins
  | .popFront n, b, ins, outs => 0 < n ∧ ∃ consume, (arrayPopFront n consume).rel b ins outs
  | .popBack n, b, ins, outs => 0 < n ∧ (arrayPopBack n).rel b ins outs
  | .get n, b, ins, outs => (0 < n ∧ n < 2 ^ 64) ∧ (arrayGet n).pre ins ∧ (arrayGet n).rel b ins outs
  | .len n, b, ins, outs => (0 < n ∧ n < 2 ^ 64) ∧ (arrayLength n).rel b ins outs
  | .slice n, b, ins, outs => (0 < n ∧ n < 2 ^ 64) ∧ (arraySlice n).pre ins ∧ (arraySlice n).rel b ins outs
  | .span m n, b, ins, outs => (spanFromTuple (m * n)).rel b ins outs ∧
      ∃ p x, ins = [[p]] ∧ H.read p (m * n) = some x
  | .intoBox n, b, ins, outs => (Sierra.intoBox n H).rel b ins outs
  | .unbox n, b, ins, outs => (Sierra.unbox n H).rel b ins outs

/-! ## Lists with a history -/

/-- An execution up to some point. -/
structure World where
  /-- The memory of the whole execution. -/
  heap : Heap
  /-- The operation of each statement. -/
  op : Nat → Option Op
  /-- The arrays the caller passed in, with their element width and their list. -/
  given : Nat → Value → List Value → Prop
  /-- A bound on the cells of each of them. -/
  base : Nat
  /-- The invocations so far, in order. -/
  calls : List Call

/-- The same execution, later. -/
def World.after (W : World) (es : List Call) : World := { W with calls := W.calls ++ es }

/-- Cells an invocation puts into an array. -/
def Op.grows : Op → Call → Nat
  | .append, e => (e.ins.getD 1 []).length
  | .span m n, _ => m * n
  | _, _ => 0

/-- Cells one invocation puts into an array. -/
def World.cost (W : World) (e : Call) : Nat := ((W.op e.site).map (·.grows e)).getD 0

/-- No array has more cells than this. -/
def World.bound (W : World) : Nat := W.base + (W.calls.map W.cost).sum

/-- **The invocations so far built this list.** Each element is a value that
some `array_append` of the run was given, or an element of a list the caller
passed in or of a boxed tuple. -/
inductive Made (W : World) (n : Nat) : Value → List Value → Prop where
  /-- The caller passed it in. -/
  | given {v : Value} {xs : List Value} : W.given n v xs → Made W n v xs
  /-- A new array is empty. -/
  | new {e : Call} {m : Nat} {inner : Content} {v : Value} : e ∈ W.calls → W.op e.site = some (.new m inner) →
      e.outs = [v] → Made W n v []
  /-- An append adds the value it was given. -/
  | append {e : Call} {u v x : Value} {xs : List Value} : Made W n u xs → e ∈ W.calls →
      W.op e.site = some .append → e.ins = [u, x] → e.outs = [v] → x.length = n → Made W n v (xs ++ [x])
  /-- A pop takes the first element away. -/
  | popFront {e : Call} {u v p x : Value} {xs : List Value} : Made W n u (x :: xs) → e ∈ W.calls →
      W.op e.site = some (.popFront n) → e.ins = [u] → e.outs = [v, p] → Made W n v xs
  /-- A pop takes the last element away. -/
  | popBack {e : Call} {u v p x : Value} {xs : List Value} : Made W n u (xs ++ [x]) → e ∈ W.calls →
      W.op e.site = some (.popBack n) → e.ins = [u] → e.outs = [v, p] → Made W n v xs
  /-- A slice keeps the elements it names. -/
  | slice {e : Call} {rc rc' u v : Value} {i k : Felt} {xs : List Value} : Made W n u xs → e ∈ W.calls →
      W.op e.site = some (.slice n) → e.ins = [rc, u, [i], [k]] → e.outs = [rc', v] →
      Made W n v ((xs.drop i.val).take k.val)
  /-- A span of a boxed tuple has the tuple's members. -/
  | span {e : Call} {m : Nat} {p : Felt} {v x : Value} : e ∈ W.calls → W.op e.site = some (.span m n) →
      e.ins = [[p]] → e.outs = [v] → W.heap.read p (m * n) = some x →
      Made W n v (splitBy (List.replicate m n) x)

/-- The value `v` is an array that holds `xs`, and the run built that list. -/
def Held (W : World) (n : Nat) (v : Value) (xs : List Value) : Prop :=
  ∃ a b, v = [a, b] ∧ Holds W.heap n a b xs ∧ xs.length * n ≤ W.bound ∧ Made W n v xs

theorem Made.after {W : World} {n : Nat} {v : Value} {xs : List Value} (es : List Call) (h : Made W n v xs) :
    Made (W.after es) n v xs := by
  have old : ∀ {e : Call}, e ∈ W.calls → e ∈ (W.after es).calls := fun h => List.mem_append_left _ h
  induction h with
  | given h => exact .given h
  | new h o eq => exact .new (old h) o eq
  | append _ h o i eq len ih => exact .append ih (old h) o i eq len
  | popFront _ h o i eq ih => exact .popFront ih (old h) o i eq
  | popBack _ h o i eq ih => exact .popBack ih (old h) o i eq
  | slice _ h o i eq ih => exact .slice ih (old h) o i eq
  | span h o i eq r => exact .span (old h) o i eq r

theorem World.after_bound (W : World) (es : List Call) :
    (W.after es).bound = W.bound + (es.map W.cost).sum := by
  show W.base + ((W.calls ++ es).map W.cost).sum = _
  rw [List.map_append, List.sum_append, ← Nat.add_assoc]; rfl

theorem World.bound_le (W : World) (es : List Call) : W.bound ≤ (W.after es).bound := by
  rw [W.after_bound]; exact Nat.le_add_right ..

theorem World.after_after (W : World) (es fs : List Call) : (W.after es).after fs = W.after (es ++ fs) := by
  simp [World.after]

theorem Held.after {W : World} {n : Nat} {v : Value} {xs : List Value} (es : List Call) (h : Held W n v xs) :
    Held (W.after es) n v xs := by
  obtain ⟨a, b, rfl, holds, small, made⟩ := h
  exact ⟨a, b, rfl, holds, Nat.le_trans small (W.bound_le es), made.after es⟩

/-- **One value has one list**, whatever the history of the two claims. -/
theorem Held.unique {W W' : World} {n : Nat} {v : Value} {xs ys : List Value} (pos : 0 < n)
    (same : W'.heap = W.heap) (small : W.bound < PRIME) (small' : W'.bound < PRIME)
    (hx : Held W n v xs) (hy : Held W' n v ys) : xs = ys := by
  obtain ⟨a, b, rfl, hx, lx, -⟩ := hx
  obtain ⟨_, _, e, hy, ly, -⟩ := hy
  cases e
  rw [same] at hy
  exact hx.unique pos hy (by omega) (by omega)

/-! ## The content relation of each operation -/

/-- What the outputs of an invocation hold, given what its inputs held. `W` is
the execution before it, and `W'` after it. -/
def Op.Effect (W W' : World) : Op → List Value → List Value → Prop
  | .new _ _, _, outs => ∃ v, outs = [v] ∧ ∀ n, Held W' n v []
  | .append, ins, outs => ∃ u x v, ins = [u, x] ∧ outs = [v] ∧
      ∀ xs, Held W x.length u xs → Held W' x.length v (xs ++ [x])
  | .popFront n, ins, outs => ∃ u, ins = [u] ∧ ∀ xs, Held W n u xs →
      (∃ x rest v p, xs = x :: rest ∧ outs = [v, [p]] ∧ Held W' n v rest ∧ W.heap.read p n = some x) ∨
      (xs = [] ∧ (outs = [] ∨ outs = [u]))
  | .popBack n, ins, outs => ∃ u, ins = [u] ∧ ∀ xs, Held W n u xs →
      (∃ x rest v p, xs = rest ++ [x] ∧ outs = [v, [p]] ∧ Held W' n v rest ∧ W.heap.read p n = some x) ∨
      (xs = [] ∧ outs = [u])
  | .get n, ins, outs => ∃ rc u i, ins = [[rc], u, [i]] ∧ ∀ xs, Held W n u xs →
      (∃ (h : i.val < xs.length) (rc' p : Felt), outs = [[rc'], [p]] ∧ W.heap.read p n = some xs[i.val]) ∨
      (xs.length ≤ i.val ∧ ∃ rc' : Felt, outs = [[rc']])
  | .len n, ins, outs => ∃ u, ins = [u] ∧ ∀ xs, Held W n u xs → outs = [[Felt.ofNat' xs.length]]
  | .slice n, ins, outs => ∃ rc u i k, ins = [[rc], u, [i], [k]] ∧ ∀ xs, Held W n u xs →
      (i.val + k.val ≤ xs.length ∧ ∃ (rc' : Felt) (v : Value), outs = [[rc'], v] ∧
        Held W' n v ((xs.drop i.val).take k.val)) ∨
      (xs.length < i.val + k.val ∧ ∃ rc' : Felt, outs = [[rc']])
  | .span m n, ins, outs => ∃ p x v, ins = [[p]] ∧ outs = [v] ∧ W.heap.read p (m * n) = some x ∧
      Held W' n v (splitBy (List.replicate m n) x)
  | .intoBox n, ins, outs => ∃ x p, ins = [x] ∧ outs = [[p]] ∧ W.heap.read p n = some x
  | .unbox n, ins, outs => ∃ p x, ins = [[p]] ∧ outs = [x] ∧ W.heap.read p n = some x
  | _, _, _ => True

private theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → ∀ {b : Nat} {y : β}, ys[b]? = some y → ∃ x, xs[b]? = some x ∧ f x = some y
  | [], ys, h, b, y, hy => by simp at h; subst h; simp at hy
  | x :: xs, ys, h, b, y, hy => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    cases b with
    | zero => simp at hy; subst hy; exact ⟨x, rfl, hz⟩
    | succ b => simpa using mapM_get hzs (by simpa using hy)

private theorem cells_of {H : Heap} : ∀ {x : Value} {a : Nat}, (∀ i y, x[i]? = some y → H (a + i) = some y) →
    H.Cells a x
  | [], _, _ => trivial
  | y :: x, a, h => ⟨h 0 y rfl, cells_of fun i z hz => by
      have := h (i + 1) z (by simpa using hz)
      rwa [show a + (i + 1) = a + 1 + i by omega] at this⟩

private theorem read_get {H : Heap} {p : Felt} {n : Nat} {x : Value} (h : H.read p n = some x) :
    ∀ {i : Nat} {y : Felt}, x[i]? = some y → H (p.val + i) = some y := fun {i y} hy => by
  obtain ⟨j, hj, hf⟩ := mapM_get h hy
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  simpa using hf

/-- A read of consecutive cells, cut in two. -/
private theorem read_split {H : Heap} (field : FieldMemory H) {p : Felt} {j k : Nat} {x : Value}
    (h : H.read p (j + k) = some x) :
    H.read p j = some (x.take j) ∧ H.read (p + Felt.ofNat' j) k = some (x.drop j) := by
  have len := read_length h
  constructor
  · have : H.Cells p.val (x.take j) := cells_of fun i y hy => by
      rw [List.getElem?_take] at hy
      split at hy
      · exact read_get h hy
      · cases hy
    have := this.readFrom
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this
  · have : H.Cells (p + Felt.ofNat' j).val (x.drop j) := cells_of fun i y hy => by
      rw [List.getElem?_drop] at hy
      have := read_get h hy
      rw [field] at this ⊢
      rw [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      exact this
    have := this.readFrom
    rwa [List.length_drop, show x.length - j = k by omega] at this

/-- The members of a tuple are consecutive elements. -/
theorem elems_split {H : Heap} (field : FieldMemory H) {n : Nat} : ∀ {m : Nat} {p : Felt} {x : Value},
    H.read p (m * n) = some x → Elems H n p (splitBy (List.replicate m n) x)
  | 0, _, _, _ => trivial
  | m + 1, p, x, h => by
    rw [Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨one, rest⟩ := read_split field h
    exact ⟨one, elems_split field rest⟩

private theorem split_length {m n : Nat} : ∀ {x : Value}, (splitBy (List.replicate m n) x).length = m := by
  induction m with
  | zero => intro x; rfl
  | succ m ih => intro x; simp [List.replicate_succ, splitBy, ih]

private theorem big : 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide

private theorem product {i n : Nat} (hi : i < 2 ^ 33) (hn : n < 2 ^ 64) : i * n < 2 ^ 128 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hn)) (by decide)

/-- **Every operation has its effect on the lists.** The memory is arbitrary
apart from being indexed by field elements. -/
theorem Op.effect {W : World} {op : Op} {e : Call} {b : Nat} (field : FieldMemory W.heap)
    (site : W.op e.site = some op) (mean : op.Meaning W.heap b e.ins e.outs)
    (small : (W.after [e]).bound < 2 ^ 128) : op.Effect W (W.after [e]) e.ins e.outs := by
  have prime := big
  have here : e ∈ (W.after [e]).calls := by simp [World.after]
  have total := W.after_bound [e]
  have cost : ([e].map W.cost).sum = op.grows e := by simp [World.cost, site]
  rw [cost] at total
  cases op with
  | other | keep | dup | store | join | cut | inject | select => trivial
  | new m inner =>
    obtain ⟨rfl, hi, p, ho⟩ := id mean
    refine ⟨[p, p], ho, fun n => ⟨p, p, rfl, Holds.new (H := W.heap) ⟨rfl, rfl, p, rfl⟩, by simp, .new here site ho⟩⟩
  | append =>
    obtain ⟨⟨rfl, a, z, x, hi, ho⟩, stored⟩ := mean
    refine ⟨_, x, _, hi, ho, fun xs ⟨_, _, eq, holds, fits', made⟩ => ?_⟩
    cases eq
    refine ⟨_, _, rfl, holds.append ((stored _ _ _ hi).read field) ⟨rfl, _, _, _, rfl, rfl⟩, ?_,
      .append (made.after [e]) here site hi ho rfl⟩
    have grow : Op.append.grows e = x.length := by simp [Op.grows, hi]
    rw [total, grow, List.length_append, Nat.add_mul]
    simpa using fits'
  | popFront n =>
    obtain ⟨pos, consume, rel⟩ := mean
    obtain ⟨a, z, hi, -⟩ := id rel
    refine ⟨_, hi, fun xs ⟨_, _, eq, holds, fits', made⟩ => ?_⟩
    cases eq
    rw [hi] at rel
    rcases holds.pop pos (by omega) rel with ⟨rfl, x, rest, a', p, rfl, ho, holds', read⟩ | ⟨rfl, rfl⟩
    · refine .inl ⟨x, rest, _, p, rfl, ho, ⟨_, _, rfl, holds', ?_, .popFront (made.after [e]) here site hi ho⟩, ?_⟩
      · refine Nat.le_trans ?_ (Nat.le_trans fits' (W.bound_le _))
        exact Nat.mul_le_mul_right n (by simp)
      · obtain ⟨_, _, eq, ⟨-, -, eo⟩ | ⟨h, -⟩⟩ := rel
        · cases eq; rw [ho] at eo; cases eo
          exact holds.1.1
        · cases h
    · refine .inr ⟨rfl, ?_⟩
      obtain ⟨_, _, eq, ⟨h, -⟩ | ⟨-, -, eo⟩⟩ := rel
      · cases h
      · cases eq
        cases consume
        · exact .inr eo
        · exact .inl eo
  | popBack n =>
    obtain ⟨pos, rel⟩ := mean
    obtain ⟨a, z, hi, -⟩ := id rel
    refine ⟨_, hi, fun xs ⟨_, _, eq, holds, fits', made⟩ => ?_⟩
    cases eq
    rw [hi] at rel
    rcases holds.popBack pos (by omega) rel with ⟨rfl, x, rest, z', p, rfl, ho, holds', read⟩ | ⟨rfl, rfl, ho⟩
    · refine .inl ⟨x, rest, _, p, rfl, ho, ⟨_, _, rfl, holds', ?_, .popBack (made.after [e]) here site hi ho⟩, read⟩
      refine Nat.le_trans ?_ (Nat.le_trans fits' (W.bound_le _))
      exact Nat.mul_le_mul_right n (by simp)
    · exact .inr ⟨rfl, ho⟩
  | get n =>
    obtain ⟨⟨pos, wide⟩, ⟨rc, a, z, i, hi, index⟩, rel⟩ := mean
    refine ⟨rc, _, i, hi, fun xs ⟨_, _, eq, holds, fits', made⟩ => ?_⟩
    cases eq
    rw [hi] at rel
    have low := W.bound_le [e]
    rcases holds.get (by omega) (product (by omega) wide) pos rel with
      ⟨rfl, lt, rc', p, ho, read⟩ | ⟨rfl, out⟩
    · refine .inl ⟨lt, rc', p, ho, ?_⟩
      obtain ⟨_, _, _, _, eq, ⟨-, -, eo⟩ | ⟨h, -⟩⟩ := rel
      · cases eq; rw [ho] at eo; cases eo
        rw [mul_offset]
        exact holds.1.get lt
      · cases h
    · refine .inr ⟨out, ?_⟩
      obtain ⟨_, _, _, _, eq, ⟨h, -⟩ | ⟨-, -, eo⟩⟩ := rel
      · cases h
      · exact ⟨_, eo⟩
  | len n =>
    obtain ⟨⟨pos, wide⟩, rel⟩ := mean
    obtain ⟨a, z, hi⟩ : ∃ a z, e.ins = [[a, z]] := by
      unfold arrayLength at rel
      split at rel
      · obtain ⟨-, a, z, hi, -⟩ := rel; exact ⟨a, z, hi⟩
      · obtain ⟨-, a, z, -, hi, -⟩ := rel; exact ⟨a, z, hi⟩
    refine ⟨_, hi, fun xs ⟨_, _, eq, holds, fits', made⟩ => ?_⟩
    cases eq
    rw [hi] at rel
    exact (holds.length pos (by omega) (by omega) rel).2
  | slice n =>
    obtain ⟨⟨pos, wide⟩, ⟨rc, a, z, i, k, hi, hik, hk⟩, rel⟩ := mean
    refine ⟨rc, _, i, k, hi, fun xs ⟨_, _, eq, holds, fits', made⟩ => ?_⟩
    cases eq
    rw [hi] at rel
    have low := W.bound_le [e]
    rcases holds.slice (by omega) (product (by omega) wide) pos rel with
      ⟨rfl, fits, rc', a', z', ho, holds'⟩ | ⟨rfl, out, rc', ho⟩
    · refine .inl ⟨fits, _, _, ho, _, _, rfl, holds', ?_, .slice (made.after [e]) here site hi ho⟩
      refine Nat.le_trans (Nat.mul_le_mul_right n ?_) (Nat.le_trans fits' low)
      rw [List.length_take, List.length_drop]; omega
    · exact .inr ⟨out, _, ho⟩
  | span m n =>
    obtain ⟨⟨rfl, a, hi, ho⟩, p, x, hi', read⟩ := mean
    cases hi.symm.trans hi'
    refine ⟨a, x, _, hi, ho, read, _, _, rfl, ⟨elems_split field read, by rw [split_length]⟩, ?_,
      .span here site hi ho read⟩
    rw [split_length, total]
    exact Nat.le_add_left ..
  | intoBox n =>
    obtain ⟨-, x, p, hi, ho, read, -⟩ := mean
    exact ⟨x, p, hi, ho, read⟩
  | unbox n =>
    obtain ⟨-, p, x, hi, read, ho⟩ := mean
    exact ⟨p, x, hi, ho, read⟩

/-! ## Values with their contents -/

/-- Every claimed array holds a list the run built, and every claimed box opens. -/
def Content.Valid (W : World) : Content → Value → Prop
  | .plain, _ => True
  | .array n inner, v => ∃ xs, Held W n v xs ∧ ∀ x ∈ xs, inner.Valid W x
  | .box n inner, v => ∃ p x, v = [p] ∧ W.heap.read p n = some x ∧ inner.Valid W x
  | .pair n a b, v => a.Valid W (v.take n) ∧ b.Valid W (v.drop n)
  | .variant sel pad a b, v =>
    (v.head? = some sel → a.Valid W (v.drop (pad + 1))) ∧ (v.head? ≠ some sel → b.Valid W v)

theorem Content.Valid.after {W : World} (es : List Call) : ∀ {c : Content} {v : Value}, c.Valid W v →
    c.Valid (W.after es) v
  | .plain, _, _ => trivial
  | .array .., _, ⟨xs, held, all⟩ => ⟨xs, held.after es, fun x hx => (all x hx).after es⟩
  | .box .., _, ⟨p, x, e, read, h⟩ => ⟨p, x, e, read, h.after es⟩
  | .pair .., _, ⟨h, g⟩ => ⟨h.after es, g.after es⟩
  | .variant .., _, ⟨h, g⟩ => ⟨fun e => (h e).after es, fun e => (g e).after es⟩

/-- `a` claims no more than `b`. -/
def Content.le : Content → Content → Bool
  | .plain, _ => true
  | .array n a, .array m b => n == m && a.le b
  | .box n a, .box m b => n == m && a.le b
  | .pair n a b, .pair m c d => n == m && a.le c && b.le d
  | .variant s p a b, .variant t q c d => s == t && p == q && a.le c && b.le d
  | _, _ => false

theorem Content.le_valid {W : World} : ∀ {a b : Content}, a.le b = true → ∀ {v : Value}, b.Valid W v → a.Valid W v
  | .plain, _, _, _, _ => trivial
  | .array n a, .array m b, h, v, ⟨xs, held, all⟩ => by
    simp only [Content.le, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨xs, held, fun x hx => le_valid h (all x hx)⟩
  | .box n a, .box m b, h, v, ⟨p, x, e, read, g⟩ => by
    simp only [Content.le, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨p, x, e, read, le_valid h g⟩
  | .pair n a b, .pair m c d, h, v, ⟨g, k⟩ => by
    simp only [Content.le, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h⟩, h'⟩ := h
    exact ⟨le_valid h g, le_valid h' k⟩
  | .variant s p a b, .variant t q c d, h, v, ⟨g, k⟩ => by
    simp only [Content.le, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h⟩, h'⟩ := h
    exact ⟨fun e => le_valid h (g e), fun e => le_valid h' (k e)⟩

/-- What both claim. -/
def Content.meet : Content → Content → Content
  | .array n a, .array m b => if n = m then .array n (a.meet b) else .plain
  | .box n a, .box m b => if n = m then .box n (a.meet b) else .plain
  | .pair n a b, .pair m c d => if n = m then .pair n (a.meet c) (b.meet d) else .plain
  | .variant s p a b, .variant t q c d =>
    if s = t ∧ p = q then .variant s p (a.meet c) (b.meet d) else .plain
  | _, _ => .plain

theorem Content.meet_le : ∀ (a b : Content), (a.meet b).le a = true ∧ (a.meet b).le b = true
  | .array n a, .array m b => by
    simp only [Content.meet]; split
    · next e => subst e; simp [Content.le, meet_le a b]
    · exact ⟨rfl, rfl⟩
  | .box n a, .box m b => by
    simp only [Content.meet]; split
    · next e => subst e; simp [Content.le, meet_le a b]
    · exact ⟨rfl, rfl⟩
  | .pair n a b, .pair m c d => by
    simp only [Content.meet]; split
    · next e => subst e; simp [Content.le, meet_le a c, meet_le b d]
    · exact ⟨rfl, rfl⟩
  | .variant s p a b, .variant t q c d => by
    simp only [Content.meet]; split
    · next e => obtain ⟨rfl, rfl⟩ := e; simp [Content.le, meet_le a c, meet_le b d]
    · exact ⟨rfl, rfl⟩
  | .plain, _ => by simp [Content.meet, Content.le]
  | .array .., .plain | .array .., .box .. | .array .., .pair .. | .array .., .variant ..
  | .box .., .plain | .box .., .array .. | .box .., .pair .. | .box .., .variant ..
  | .pair .., .plain | .pair .., .array .. | .pair .., .box .. | .pair .., .variant ..
  | .variant .., .plain | .variant .., .array .. | .variant .., .box .. | .variant .., .pair .. => ⟨rfl, rfl⟩

/-- The values have the widths and the contents of the slots. -/
def Slots (W : World) : List Slot → List Value → Prop
  | [], [] => True
  | s :: ss, v :: vs => (v.length = s.1 ∧ s.2.Valid W v) ∧ Slots W ss vs
  | _, _ => False

theorem Slots.after {W : World} (es : List Call) : ∀ {ss : List Slot} {vs : List Value}, Slots W ss vs →
    Slots (W.after es) ss vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨l, h⟩, t⟩ => ⟨⟨l, h.after es⟩, t.after es⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Slots.append {W : World} : ∀ {ss ts : List Slot} {vs ws : List Value}, Slots W ss vs → Slots W ts ws →
    Slots W (ss ++ ts) (vs ++ ws)
  | [], _, [], _, _, g => g
  | _ :: _, _, _ :: _, _, ⟨a, h⟩, g => ⟨a, h.append g⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

/-- Slots of these widths that claim nothing. -/
def plains (ws : List Nat) : List Slot := ws.map (·, .plain)

theorem slots_plains {W : World} : ∀ (vs : List Value), Slots W (plains (vs.map List.length)) vs
  | [] => trivial
  | _ :: vs => ⟨⟨rfl, trivial⟩, slots_plains vs⟩

/-- The slots claim no more than these. -/
def slotsLe : List Slot → List Slot → Bool
  | [], [] => true
  | s :: ss, t :: ts => s.1 == t.1 && s.2.le t.2 && slotsLe ss ts
  | _, _ => false

theorem slotsLe_valid {W : World} : ∀ {ss ts : List Slot} {vs : List Value}, slotsLe ss ts = true → Slots W ts vs →
    Slots W ss vs
  | [], [], _, _, h => h
  | s :: ss, t :: ts, v :: vs, h, ⟨⟨l, g⟩, r⟩ => by
    simp only [slotsLe, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨⟨l.trans h.1.1.symm, Content.le_valid h.1.2 g⟩, slotsLe_valid h.2 r⟩
  | _ :: _, _ :: _, [], _, h => h.elim
  | [], _ :: _, _, h, _ => by simp [slotsLe] at h
  | _ :: _, [], _, h, _ => by simp [slotsLe] at h

/-! ## Contents of the outputs -/

/-- The first slot, then the others. -/
def joinContent : List Slot → Content
  | [] => .plain
  | s :: ss => let rest := joinContent ss
    if s.2 = .plain ∧ rest = .plain then .plain else .pair s.1 s.2 rest

/-- Cut a content into widths. -/
def cutContent : List Nat → Content → List Slot
  | [], _ => []
  | n :: ns, .pair m a b => if n = m then (n, a) :: cutContent ns b else plains (n :: ns)
  | ns, _ => plains ns

theorem cutContent_widths : ∀ (ns : List Nat) (c : Content), (cutContent ns c).map Prod.fst = ns
  | [], c => by cases c <;> rfl
  | n :: ns, .pair m a b => by
    simp only [cutContent]; split
    · simp [cutContent_widths ns b]
    · simp [plains, Function.comp_def]
  | _ :: _, .plain | _ :: _, .array .. | _ :: _, .box .. | _ :: _, .variant .. => by
    simp [cutContent, plains, Function.comp_def]

/-- The payload of the variant with selector `sel`. -/
def Content.payload (sel : Felt) (pad : Nat) : Content → Content
  | .variant s p a b => if s = sel then if p = pad then a else .plain else b.payload sel pad
  | _ => .plain

/-- The enum content with this payload for selector `sel`. -/
def Content.inject (sel : Felt) (pad : Nat) (c : Content) : Content → Content
  | .variant s p a b => if s = sel then if p = pad then .variant s p c b else .plain
    else .variant s p a (Content.inject sel pad c b)
  | _ => .plain

/-- What an operation gives branch `b`, if the widths agree. -/
def Op.give (op : Op) (ss : List Slot) (b : Nat) : List Slot :=
  match op, ss with
  | .keep, ss => ss
  | .dup, ss => ss ++ ss
  | .store, ss => ss.drop 1
  | .join, ss => [((ss.map Prod.fst).sum, joinContent ss)]
  | .cut sizes, [(_, c)] => cutContent sizes c
  | .inject sel pad shape, [(n, c)] => [(pad + n + 1, Content.inject sel pad c shape)]
  | .select cases, [(n, c)] => match cases[b]? with
    | some (sel, pad) => [(n - 1 - pad, c.payload sel pad)]
    | none => []
  | .new n inner, _ => [(2, .array n inner)]
  | .append, [(_, .array n c), (m, d)] => if m = n then [(2, .array n (c.meet d))] else []
  | .popFront n, [(_, .array m c)] | .popBack n, [(_, .array m c)] =>
    if m = n then if b = 0 then [(2, .array n c), (1, .box n c)] else [(2, .array n c)] else []
  | .get n, [_, (_, .array m c), _] => if m = n ∧ b = 0 then [(1, .plain), (1, .box n c)] else []
  | .slice n, [_, (_, .array m c), _, _] => if m = n ∧ b = 0 then [(1, .plain), (2, .array n c)] else []
  | .span _ n, _ => [(2, .array n .plain)]
  | .intoBox n, [(_, c)] => [(1, .box n c)]
  | .unbox n, [(_, .box m c)] => if m = n then [(n, c)] else []
  | _, _ => []

/-- The output slots of branch `b`. -/
def Op.outs (op : Op) (ss : List Slot) (widths : List (List Nat)) (b : Nat) : List Slot :=
  let ws := widths.getD b []
  if (op.give ss b).map Prod.fst = ws then op.give ss b else plains ws

private theorem join_valid {W : World} : ∀ {ss : List Slot} {vs : List Value}, Slots W ss vs →
    (joinContent ss).Valid W vs.flatten
  | [], [], _ => trivial
  | s :: ss, v :: vs, ⟨⟨l, h⟩, t⟩ => by
    simp only [joinContent, List.flatten_cons]
    split
    · trivial
    · exact ⟨by rw [← l, List.take_left']; exact h; rfl, by rw [← l, List.drop_left']; exact join_valid t; rfl⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem plains_valid {W : World} {ws : List Nat} {vs : List Value} (h : ws = vs.map List.length) :
    Slots W (plains ws) vs := h ▸ slots_plains vs

private theorem cut_valid {W : World} : ∀ {ns : List Nat} {c : Content} {v : Value}, c.Valid W v →
    ns = (splitBy ns v).map List.length → Slots W (cutContent ns c) (splitBy ns v)
  | [], c, v, _, _ => by cases c <;> trivial
  | n :: ns, .pair m a b, v, h, len => by
    simp only [cutContent]
    split
    · next e =>
      subst e
      simp only [splitBy, List.map_cons, List.cons.injEq] at len
      exact ⟨⟨len.1.symm, h.1⟩, cut_valid h.2 len.2⟩
    · exact plains_valid len
  | _ :: _, .plain, _, _, len | _ :: _, .array .., _, _, len | _ :: _, .box .., _, _, len
  | _ :: _, .variant .., _, _, len => plains_valid len

private theorem payload_valid {W : World} {sel : Felt} {pad : Nat} {v : Value} : ∀ {c : Content},
    c.Valid W (sel :: v) → (c.payload sel pad).Valid W (v.drop pad)
  | .variant s p a b, h => by
    simp only [Content.payload]
    split
    · next e =>
      split
      · next e' => subst e; subst e'; simpa using h.1 rfl
      · trivial
    · next ne => exact payload_valid (h.2 (by simpa [eq_comm] using ne))
  | .plain, _ | .array .., _ | .box .., _ | .pair .., _ => trivial

private theorem inject_valid {W : World} {sel : Felt} {pad : Nat} {c : Content} {v : Value} (h : c.Valid W v) :
    ∀ (shape : Content), (Content.inject sel pad c shape).Valid W (sel :: (List.replicate pad 0 ++ v))
  | .variant s p a b => by
    simp only [Content.inject]
    split
    · next e =>
      split
      · next e' => subst e; subst e'; exact ⟨fun _ => by simpa using h, fun ne => absurd rfl ne⟩
      · trivial
    · next ne => exact ⟨fun e => absurd (by simpa using e.symm) ne, fun _ => inject_valid h b⟩
  | .plain | .array .. | .box .. | .pair .. => trivial

/-- **The outputs have the contents the analysis gives them.** -/
theorem Op.step {W : World} {op : Op} {e : Call} {b : Nat} {ss : List Slot} {widths : List (List Nat)}
    (field : FieldMemory W.heap) (site : W.op e.site = some op) (mean : op.Meaning W.heap b e.ins e.outs)
    (small : (W.after [e]).bound < 2 ^ 128) (sized : widths[b]? = some (e.outs.map List.length))
    (fit : Slots W ss e.ins) : Slots (W.after [e]) (op.outs ss widths b) e.outs := by
  have eff := Op.effect field site mean small
  have prime := big
  have low := W.bound_le [e]
  unfold Op.outs
  simp only [List.getD_eq_getElem?_getD, sized, Option.getD_some]
  split
  case isFalse => exact slots_plains _
  next wide =>
  obtain ⟨site', ins, outs⟩ := e
  simp only at mean fit wide eff ⊢
  generalize hW : W.after [⟨site', ins, outs⟩] = W' at *
  have later : ∀ {c : Content} {v : Value}, c.Valid W v → c.Valid W' v := fun h => hW ▸ h.after _
  have fit' : Slots W' ss ins := hW ▸ fit.after _
  unfold Op.give at wide ⊢
  split at wide
  · cases mean; exact fit'
  · cases mean; exact fit'.append fit'
  · cases mean
    match ss, ins, fit' with
    | [], [], _ => trivial
    | _ :: _, _ :: _, h => exact h.2
  · cases mean
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
    exact ⟨⟨wide.symm, join_valid fit'⟩, trivial⟩
  · obtain ⟨v, rfl, rfl⟩ := mean
    exact cut_valid fit'.1.2 ((cutContent_widths _ _).symm.trans wide)
  · obtain ⟨v, rfl, rfl⟩ := mean
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
    exact ⟨⟨wide.symm, inject_valid fit'.1.2 _⟩, trivial⟩
  · obtain ⟨sel, pad, inner, hc, rfl, rfl⟩ := mean
    simp only [hc, List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide ⊢
    exact ⟨⟨wide.symm, payload_valid fit'.1.2⟩, trivial⟩
  · obtain ⟨v, rfl, held⟩ := eff
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
    exact ⟨⟨wide.symm, [], held _, by simp⟩, trivial⟩
  · obtain ⟨u, x, v, rfl, rfl, grow⟩ := eff
    split
    case isFalse ne => rw [ite_eq_right ne] at wide; simp at wide
    next e =>
    rw [ite_eq_left e] at wide
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
    obtain ⟨⟨_, xs, held, all⟩, ⟨len, item⟩, _⟩ := fit
    simp only at len
    subst e
    rw [← len] at held ⊢
    refine ⟨⟨wide.symm, _, grow xs held, fun y hy => ?_⟩, trivial⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact Content.le_valid (Content.meet_le _ _).1 (later (all y hy))
    · cases List.mem_singleton.mp hy
      exact Content.le_valid (Content.meet_le _ _).2 (later item)
  -- pops, at either end
  iterate 2
    obtain ⟨u, rfl, effect⟩ := eff
    split
    case isFalse ne => rw [ite_eq_right ne] at wide; simp at wide; exact wide ▸ trivial
    next e =>
    rw [ite_eq_left e] at wide
    subst e
    obtain ⟨⟨_, xs, held, all⟩, _⟩ := fit
    rcases effect xs held with ⟨x, rest, v, p, rfl, rfl, held', read⟩ | ⟨rfl, rest⟩
    · split at wide
      case isFalse => simp at wide
      next zero =>
      rw [ite_eq_left zero]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
      exact ⟨⟨wide.1.symm, rest, held', fun y hy => later (all y (by simp [hy]))⟩,
        ⟨rfl, p, x, rfl, by rw [← hW]; exact read, later (all x (by simp))⟩, trivial⟩
    · have rest : outs = [] ∨ outs = [u] := by first | exact rest | exact .inr rest
      rcases rest with rfl | rfl
      · split at wide <;> simp at wide
      · split at wide
        case isTrue => simp at wide
        next zero =>
        rw [ite_eq_right zero]
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
        exact ⟨⟨wide.symm, [], hW ▸ held.after _, by simp⟩, trivial⟩
  -- `array_get`
  · obtain ⟨rc, u, i, rfl, effect⟩ := eff
    split
    case isFalse ne => rw [ite_eq_right ne] at wide; simp at wide; exact wide ▸ trivial
    next e =>
    rw [ite_eq_left e] at wide
    obtain ⟨rfl, -⟩ := e
    obtain ⟨_, ⟨_, xs, held, all⟩, _⟩ := fit
    rcases effect xs held with ⟨lt, rc', p, rfl, read⟩ | ⟨-, rc', rfl⟩
    · exact ⟨⟨rfl, trivial⟩, ⟨rfl, p, _, rfl, by rw [← hW]; exact read, later (all _ (List.getElem_mem lt))⟩, trivial⟩
    · simp at wide
  -- `array_slice`
  · obtain ⟨rc, u, i, k, rfl, effect⟩ := eff
    split
    case isFalse ne => rw [ite_eq_right ne] at wide; simp at wide; exact wide ▸ trivial
    next e =>
    rw [ite_eq_left e] at wide
    obtain ⟨rfl, -⟩ := e
    obtain ⟨_, ⟨_, xs, held, all⟩, _⟩ := fit
    rcases effect xs held with ⟨-, rc', v, rfl, held'⟩ | ⟨-, rc', rfl⟩
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
      exact ⟨⟨rfl, trivial⟩, ⟨wide.2.symm, _, held',
        fun y hy => later (all y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))⟩, trivial⟩
    · simp at wide
  -- `span_from_tuple`
  · obtain ⟨p, x, v, rfl, rfl, read, held⟩ := eff
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
    exact ⟨⟨wide.symm, _, held, fun _ _ => trivial⟩, trivial⟩
  -- boxes
  · obtain ⟨x, p, rfl, rfl, read⟩ := eff
    exact ⟨⟨rfl, p, x, rfl, by rw [← hW]; exact read, fit'.1.2⟩, trivial⟩
  · obtain ⟨p, x, rfl, rfl, read⟩ := eff
    split
    case isFalse ne => rw [ite_eq_right ne] at wide; simp at wide
    next e =>
    rw [ite_eq_left e] at wide
    subst e
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at wide
    obtain ⟨⟨_, q, y, eq, read', h⟩, _⟩ := fit'
    cases eq
    rw [← hW] at read'
    cases read.symm.trans read'
    exact ⟨⟨wide.symm, h⟩, trivial⟩
  · simp only [List.map_nil] at wide
    rw [List.map_eq_nil_iff.mp wide.symm]
    trivial

/-! ## The check -/

/-- A proposed analysis of a program. Nothing about it is trusted. -/
structure Plan where
  /-- The operation of each invocation. -/
  op : Nat → Option Op
  /-- The widths of the outputs of each branch of each invocation. -/
  widths : Nat → List (List Nat)
  /-- The live variables at each statement. `none` where the analysis makes no claim. -/
  ctx : Nat → Option (Env Slot)
  /-- What the function around each statement returns. -/
  ret : Nat → List Slot

/-- The variables of `c'` are in `c`, with at least these contents. -/
def covers (c c' : Env Slot) : Bool := c'.all fun (x, s) =>
  match c.find? x with
  | some t => s.1 == t.1 && s.2.le t.2
  | none => false

/-- Statement `i` claims no more than `c`, in a function returning `r`. -/
def Plan.lands (F : Plan) (c : Env Slot) (i : Nat) (r : List Slot) : Bool :=
  match F.ctx i with
  | some c' => covers c c' && F.ret i == r
  | none => false

/-- The check of one statement with live variables `c`. -/
def Plan.stmtOk (F : Plan) (i : Nat) (c : Env Slot) : PStmt → Bool
  | .ret args => match c.get args with
    | some ss => slotsLe (F.ret i) ss
    | none => false
  | .invoke _ args brs =>
    match c.get args, F.op i with
    | some ss, some op => (List.range brs.length).all fun b => match brs[b]? with
      | some (t, xs) => F.lands ((c.drop args).setAll xs (op.outs ss (F.widths i) b)) t (F.ret i)
      | none => true
    | _, _ => false
  | .call entry ps args xs =>
    match c.get args with
    | some ss => F.lands (Env.ofList ps ss) entry (F.ret entry) &&
        F.lands ((c.drop args).setAll xs (F.ret entry)) (i + 1) (F.ret i)
    | none => false

/-- Every statement with a claim passes. -/
def Plan.Ok (F : Plan) (P : Nat → Option PStmt) : Prop :=
  ∀ i c s, F.ctx i = some c → P i = some s → F.stmtOk i c s = true

/-- The relations of the program mean what `op` and `widths` say, on typed inputs. -/
def Plan.Sound (F : Plan) (P : Nat → Option PStmt) (H : RunContext) : Prop :=
  ∀ i sem args brs op, P i = some (.invoke sem args brs) → F.op i = some op →
    ∀ b vals outs, (sem H).pre vals → (sem H).rel b vals outs →
      op.Meaning H.heap b vals outs ∧ (F.widths i)[b]? = some (outs.map List.length)

/-- What the analysis claims of the inputs of invocation `i`. -/
def Plan.inputs (F : Plan) (P : Nat → Option PStmt) (i : Nat) : Option (List Slot) :=
  match P i, F.ctx i with
  | some (.invoke _ args _), some c => c.get args
  | _, _ => none

/-! ## Whole executions -/

/-- What is known of one invocation. `W` is the execution before it. -/
structure Told (F : Plan) (P : Nat → Option PStmt) (W : World) (e : Call) : Prop where
  /-- Its statement was analysed, and its inputs have the claimed contents. -/
  inputs : ∃ ss, F.inputs P e.site = some ss ∧ Slots W ss e.ins
  /-- Its outputs hold what the operation makes of its inputs. -/
  effect : ∃ op, F.op e.site = some op ∧ op.Effect W (W.after [e]) e.ins e.outs

/-- The effect at a statement whose operation is known. -/
theorem Told.at {F : Plan} {P : Nat → Option PStmt} {W : World} {e : Call} {op : Op} (h : Told F P W e)
    (known : F.op e.site = some op) : op.Effect W (W.after [e]) e.ins e.outs := by
  obtain ⟨_, eq, effect⟩ := h.effect
  cases known.symm.trans eq
  exact effect

/-- Every invocation is told of, each in the execution before it. -/
def AllTold (F : Plan) (P : Nat → Option PStmt) : World → List Call → Prop
  | _, [] => True
  | W, e :: es => Told F P W e ∧ AllTold F P (W.after [e]) es

variable {F : Plan} {P : Nat → Option PStmt}

theorem AllTold.append : ∀ {es fs : List Call} {W : World}, AllTold F P W es → AllTold F P (W.after es) fs →
    AllTold F P W (es ++ fs)
  | [], fs, W, _, g => by simpa [World.after] using g
  | e :: es, fs, W, ⟨h, t⟩, g => ⟨h, AllTold.append t (by rw [World.after_after]; exact g)⟩

/-- The invocation at one place of the execution. -/
theorem AllTold.at : ∀ {es fs : List Call} {e : Call} {W : World}, AllTold F P W (es ++ e :: fs) →
    Told F P (W.after es) e
  | [], _, _, W, h => by simpa [World.after] using h.1
  | _ :: es, fs, e, W, h => by
    have := AllTold.at (es := es) h.2
    rwa [World.after_after] at this

/-- The live variables have values of their widths and contents. -/
def Live (W : World) (c : Env Slot) (V : Env Value) : Prop :=
  ∀ x s, c.find? x = some s → ∃ v, V.find? x = some v ∧ v.length = s.1 ∧ s.2.Valid W v

theorem Live.after {W : World} {c : Env Slot} {V : Env Value} (h : Live W c V) (es : List Call) :
    Live (W.after es) c V := fun x s hx => by
  obtain ⟨v, hv, l, g⟩ := h x s hx
  exact ⟨v, hv, l, g.after es⟩

theorem Live.get {W : World} {c : Env Slot} {V : Env Value} (h : Live W c V) : ∀ {xs : List Nat} {ss : List Slot}
    {vs : List Value}, c.get xs = some ss → V.get xs = some vs → Slots W ss vs
  | [], ss, vs, hs, hv => by cases hs; cases hv; trivial
  | x :: xs, ss, vs, hs, hv => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hs hv
    obtain ⟨s, hs, ss, hss, rfl⟩ := hs
    obtain ⟨v, hv, vs, hvs, rfl⟩ := hv
    obtain ⟨w, hw, l, g⟩ := h x s hs
    cases hv.symm.trans hw
    exact ⟨⟨l, g⟩, h.get hss hvs⟩

theorem Live.drop {W : World} {c : Env Slot} {V : Env Value} (h : Live W c V) (xs : List Nat) :
    Live W (c.drop xs) (V.drop xs) := fun x s hx => by
  rw [Env.find?_drop] at hx ⊢
  split at hx
  · cases hx
  · next no => rw [ite_eq_right no]; exact h x s hx

theorem Live.setAll {W : World} : ∀ {xs : List Nat} {ss : List Slot} {vs : List Value} {c : Env Slot} {V : Env Value},
    Live W c V → Slots W ss vs → Live W (c.setAll xs ss) (V.setAll xs vs)
  | [], _, _, _, _, h, _ => h
  | _ :: _, [], [], _, _, h, _ => h
  | x :: xs, s :: ss, v :: vs, c, V, h, g => by
    refine Live.setAll (xs := xs) (fun y t hy => ?_) g.2
    rw [Env.find?_set] at hy ⊢
    split at hy
    · next e => cases hy; rw [ite_eq_left e]; exact ⟨v, rfl, g.1⟩
    · next ne => rw [ite_eq_right ne]; exact h y t hy
  | _ :: _, [], _ :: _, _, _, _, g => g.elim
  | _ :: _, _ :: _, [], _, _, _, g => g.elim

theorem Live.covers {W : World} {c c' : Env Slot} {V : Env Value} (h : Live W c V) (ok : covers c c' = true) :
    Live W c' V := fun x s hx => by
  have := List.all_eq_true.mp ok (x, s) (Env.mem_of_find? hx)
  simp only at this
  split at this
  · next t ht =>
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨v, hv, l, g⟩ := h x t ht
    exact ⟨v, hv, l.trans this.1.symm, Content.le_valid this.2 g⟩
  · cases this

private theorem Plan.lands_ok {c : Env Slot} {i : Nat} {r : List Slot} (h : F.lands c i r = true) :
    ∃ c', F.ctx i = some c' ∧ ArrayFlow.covers c c' = true ∧ F.ret i = r := by
  unfold Plan.lands at h
  split at h
  · next c' hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨c', hc, h⟩
  · cases h

/-- **What a checked program knows of its arrays.** Along every returning
execution each invocation has its effect on the lists, and the values it
returns have the claimed contents. The history starts with what `W` has. -/
theorem Plan.contents {H : RunContext} (ok : F.Ok P) (sound : F.Sound P H) (field : FieldMemory H.heap)
    {i : Nat} {V : Env Value} {vs : List Value} {es : List Call} (run : Traced P H i V vs es) :
    ∀ (c : Env Slot) (W : World), W.heap = H.heap → W.op = F.op → F.ctx i = some c → Live W c V →
      (W.after es).bound < 2 ^ 128 → AllTold F P W es ∧ Slots (W.after es) (F.ret i) vs := by
  induction run with
  | @ret i V args vs hp hv =>
    intro c W _ _ hc live _
    have chk := ok i c _ hc hp
    simp only [Plan.stmtOk] at chk
    split at chk <;> try contradiction
    next ss hss => exact ⟨trivial, slotsLe_valid chk ((live.after []).get hss hv)⟩
  | @invoke i V sem args brs b vals outs t xs vs es hp hv pre rel hb len _ ih =>
    intro c W hh ho hc live small
    have chk := ok i c _ hc hp
    simp only [Plan.stmtOk] at chk
    split at chk <;> try contradiction
    next ss op hss hop =>
    have here := List.all_eq_true.mp chk b (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
    simp only [hb] at here
    obtain ⟨c', hc', cov, hr⟩ := Plan.lands_ok here
    obtain ⟨mean, sized⟩ := sound i sem args brs op hp hop b vals outs pre rel
    have fit := live.get hss hv
    have site : W.op i = some op := by rw [ho]; exact hop
    rw [show W.after (⟨i, vals, outs⟩ :: es) = (W.after [⟨i, vals, outs⟩]).after es from
      (W.after_after [_] es).symm] at small ⊢
    have small' := Nat.lt_of_le_of_lt (World.bound_le _ es) small
    rw [← hh] at mean
    have out := Op.step (e := ⟨i, vals, outs⟩) (by rw [hh]; exact field) site mean small' sized fit
    obtain ⟨told, fin⟩ := ih c' (W.after [⟨i, vals, outs⟩]) hh ho hc'
      ((((live.drop args).after _).setAll out).covers cov) small
    refine ⟨⟨⟨⟨ss, ?_, fit⟩, op, hop, Op.effect (e := ⟨i, vals, outs⟩) (by rw [hh]; exact field) site mean small'⟩,
      told⟩, hr ▸ fin⟩
    simp [Plan.inputs, hp, hc, hss]
  | @call i V entry ps args xs vals rets vs es₁ es₂ hp hv _ len _ ih₁ ih₂ =>
    intro c W hh ho hc live small
    have chk := ok i c _ hc hp
    simp only [Plan.stmtOk] at chk
    split at chk <;> try contradiction
    next ss hss =>
    simp only [Bool.and_eq_true] at chk
    obtain ⟨c₁, hc₁, cov₁, -⟩ := Plan.lands_ok chk.1
    obtain ⟨c₂, hc₂, cov₂, hr⟩ := Plan.lands_ok chk.2
    rw [← W.after_after] at small ⊢
    have none : Live W ([] : Env Slot) ([] : Env Value) := fun _ _ h => by cases h
    obtain ⟨told₁, fin₁⟩ := ih₁ c₁ W hh ho hc₁ ((none.setAll (live.get hss hv)).covers cov₁)
      (Nat.lt_of_le_of_lt (World.bound_le _ es₂) small)
    obtain ⟨told₂, fin₂⟩ := ih₂ c₂ (W.after es₁) hh ho hc₂
      ((((live.drop args).after es₁).setAll fin₁).covers cov₂) small
    exact ⟨told₁.append told₂, hr ▸ fin₂⟩

end HairyCairoSpec.Refine.ArrayFlow
