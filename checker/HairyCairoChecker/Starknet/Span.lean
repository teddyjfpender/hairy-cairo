import HairyCairoChecker.Starknet.ReplyTyping

/-!
# A length invariant for deserialization loops

A new array is empty. Each recursive call may advance the end by one cell
provided it keeps at least one unit of gas in the caller. Consequently the
sum of the length and the activation's gas bound stays below 2^32. Returning
the array forgets the gas part of this invariant. Ordinary width and gas
checks still apply to every statement.
-/

namespace HairyCairoChecker.V1.Starknet.Span

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
local notation "Value" => HairyCairoSpec.Sierra.Value

/-- A fact about one Sierra value. -/
inductive Mark where
  /-- No additional information. -/
  | plain
  /-- Before or just after the single append of a loop iteration. -/
  | build (extra : Nat)
  /-- Two pointers less than 2^32 words apart. -/
  | array
  /-- The array at the start of a ByteArray. -/
  | bytes
  /-- The component after the two cells of the remaining input span. -/
  | tail (inner : Mark)
  /-- The unpadded payload of the first variant of a binary enum. -/
  | ok (inner : Mark)
  deriving DecidableEq, Repr

/-- The distance is the field subtraction in the Sierra relation. -/
def Mark.Valid (n : Nat) : Mark → Value → Prop
  | .plain, _ => True
  | .build k, v => ∃ a b : Felt, v = [a, b] ∧ (b - a).val + n < 2^32 + k
  | .array, v => ∃ a b : Felt, v = [a, b] ∧ (b - a).val < 2^32
  | .bytes, v => ∃ (a b : Felt) (t : Value), v = a :: b :: t ∧ (b - a).val < 2^32
  | .tail x, v => x.Valid n (v.drop 2)
  | .ok x, v => ∀ t, v = 0 :: t → x.Valid n t

/-- An append advances the distance by at most one even across the field boundary. -/
theorem advance (a b : Felt) : (b + Felt.ofNat' 1 - a).val ≤ (b - a).val + 1 := by
  have := a.isLt
  have := b.isLt
  simp only [Felt.val_sub, Felt.val_add, Felt.val_ofNat', PRIME_eq] at *
  omega

/-- The loop invariant is independent of the initial address. -/
theorem start {n : Nat} (small : n < 2^32) (a : Felt) : Mark.Valid n (.build 0) [a, a] :=
  ⟨a, a, rfl, by have := a.isLt; simp only [Felt.val_sub, PRIME_eq] at *; omega⟩

/-- The extra cell needs a positive debit at the next call. -/
theorem append_one {n : Nat} {a b : Felt} (h : Mark.Valid n (.build 0) [a, b]) :
    Mark.Valid n (.build 1) [a, b + Felt.ofNat' 1] := by
  obtain ⟨_, _, eq, bound⟩ := h
  cases eq
  exact ⟨_, _, rfl, by have := advance a b; omega⟩

/-- Removing an activation bound from a published result. -/
def Mark.closed : Mark → Bool
  | .build _ => false
  | .tail x | .ok x => x.closed
  | _ => true

/-- The check for a call parameter. The caller saves `d` units and
the callee has the reduced bound. -/
def fits (d : Nat) (x y : Mark) : Bool :=
  y == .plain || (x == y && x.closed) ||
  match x, y with
  | .build a, .build b => decide (a ≤ b + d)
  | .build 0, .array => true
  | _, _ => false

theorem Mark.stable {n m : Nat} {v : Value} : ∀ {x : Mark}, x.closed → x.Valid n v → x.Valid m v
  | .plain, _, h | .array, _, h | .bytes, _, h => h
  | .tail _, c, h => Mark.stable (v := v.drop 2) c h
  | .ok _, c, h => fun t eq => Mark.stable (v := t) c (h t eq)

theorem fits_valid {n d : Nat} {x y : Mark} {v : Value} (le : d ≤ n)
    (sub : fits d x y) (h : x.Valid n v) : y.Valid (n - d) v := by
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sub
  rcases sub with (rfl | ⟨rfl, c⟩) | test
  · trivial
  · exact x.stable c h
  · split at test
    · obtain ⟨a, b, rfl, small⟩ := h
      exact ⟨_, _, rfl, by have := of_decide_eq_true test; omega⟩
    · obtain ⟨a, b, rfl, small⟩ := h
      exact ⟨_, _, rfl, by omega⟩
    · cases test

/-- Marking plan proposed for a function. The checker verifies every use. -/
structure Plan where
  /-- Mark of each variable in each function. -/
  var : Nat → Nat → Mark
  /-- Marks of returned values. -/
  out : Nat → Nat → Mark

/-- All currently defined variables satisfy their labels. -/
def Holds (n : Nat) (M : Nat → Mark) (V : Refine.Env Value) : Prop :=
  ∀ x v, V.find? x = some v → (M x).Valid n v

/-- A mark for every operand. -/
abbrev Valid (n : Nat) := Aligned (Mark.Valid n)

variable {n : Nat} {M : Nat → Mark} {V : Refine.Env Value}

theorem Holds.drop (h : Holds n M V) (xs : List Nat) : Holds n M (V.drop xs) := by
  intro x v hv
  rw [Env.find?_drop] at hv
  split at hv
  · cases hv
  · exact h x v hv

theorem Holds.setAll (h : Holds n M V) {xs : List Nat} {vs : List Value}
    (ok : Valid n (xs.map M) vs) : Holds n M (V.setAll xs vs) := by
  generalize eq : xs.map M = labels at ok
  induction ok generalizing xs V with
  | nil => cases xs <;> first | exact h | cases eq
  | @cons s ss v vs hv rest ih =>
    cases xs with
    | nil => cases eq
    | cons x xs =>
      cases eq
      apply ih _ rfl
      intro y u hu
      rw [Env.find?_set] at hu
      split at hu
      · subst y; cases hu; exact hv
      · exact h y _ hu

theorem Holds.get (h : Holds n M V) :
    ∀ {xs : List Nat} {vs : List Value}, V.get xs = some vs → Valid n (xs.map M) vs
  | [], _, hv => by cases hv; exact .nil
  | x :: xs, _, hv => by
    obtain ⟨v, _, head, tail, rfl⟩ := mapM_cons_some.mp hv
    exact .cons (h x v head) (Holds.get h (xs := xs) tail)

/-- A list of parameter checks. -/
def accepts (d : Nat) : List Mark → List Mark → Bool
  | [], [] => true
  | x :: xs, y :: ys => fits d x y && accepts d xs ys
  | _, _ => false

theorem accepted {d : Nat} (le : d ≤ n) : ∀ {xs ys : List Mark} {vs : List Value},
    accepts d xs ys → Valid n xs vs → Valid (n - d) ys vs
  | [], [], _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, _, ok, .cons h rest => by
    simp only [accepts, Bool.and_eq_true] at ok
    exact .cons (fits_valid le ok.1 h) (accepted le ok.2 rest)

theorem closed_results {m : Nat} : ∀ {xs : List Mark} {vs : List Value},
    xs.all Mark.closed → Valid n xs vs → Valid m xs vs
  | [], _, _, .nil => .nil
  | _ :: _, _, ok, .cons hv rest => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact .cons (Mark.stable ok.1 hv) (closed_results ok.2 rest)

end HairyCairoChecker.V1.Starknet.Span

namespace HairyCairoChecker.V1.Starknet.Span

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoSpec.Sierra (RunContext ExecSem)
local notation "Value" => HairyCairoSpec.Sierra.Value

private def option (v : Mark) := Mark.ok v
private def pair (v : Mark) := Mark.tail (option v)
private def result (v : Mark) := Mark.ok (pair v)

/-- Hints for the original and optimized ERC20Upgradeable. The numeric
identifiers only propose marks. Every producer and consumer is checked
against the instructions of the actual program. -/
def preset (p : Sierra) : Plan :=
  let fn := fun (k i : Nat) => p.funcs[k]?.any (·.entry == i)
  let vars := fun (i x : Nat) =>
    if fn 18 i then match x with
      | 14 | 22 => result .bytes
      | 15 | 23 => pair .bytes
      | 18 | 26 => option .bytes
      | 6 | 27 => .bytes
      | _ => .plain
    else if fn 37 i then match x with
      | 9 => .build 0
      | 13 => result .array
      | 14 => pair .array
      | 17 => option .array
      | 19 => .array
      | 50 => .bytes
      | 46 | 51 | 62 | 75 => option .bytes
      | 47 | 52 | 64 | 76 => pair .bytes
      | 48 | 53 | 54 | 65 | 71 | 77 => result .bytes
      | _ => .plain
    else if fn 38 i then match x with
      | 6 | 7 => .bytes
      | _ => .plain
    else if fn 57 i then match x with
      | 3 => .build 0
      | 26 => .build 1
      | 12 | 38 => option .array
      | 13 | 40 => pair .array
      | 14 | 31 | 41 | 43 => result .array
      | _ => .plain
    else if fn 58 i then match x with
      | 6 | 8 => .bytes
      | 9 => .array
      | _ => .plain
    else .plain
  let out := fun (i x : Nat) =>
    if x != 2 then Mark.plain
    else if fn 37 i then result .bytes
    else if fn 57 i then result .array
    else .plain
  ⟨vars, out⟩

/-- Additional information about the function results. -/
def results (M : Plan) (f : Fun) : List Mark :=
  (List.range f.outs.length).map (M.out f.entry)

variable {n : Nat} {M : Nat → Mark} {V : Refine.Env Value}

theorem ready {x y : Mark} {v : Value} (h : fits 0 x y) (good : x.Valid n v) : y.Valid n v :=
  fits_valid (Nat.zero_le _) h good

theorem readyList {xs ys : List Mark} {vs : List Value} (h : accepts 0 xs ys)
    (good : Valid n xs vs) : Valid n ys vs :=
  accepted (Nat.zero_le _) h good

/-- Unmarked outputs satisfy the plan without any extra premise. -/
def free (ms : List Mark) : Bool := ms.all (· == .plain)

theorem free_valid : ∀ {ms : List Mark} {vs : List Value},
    free ms → vs.length = ms.length → Valid n ms vs
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, h, len => by
    simp only [free, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .cons trivial (free_valid h (Nat.succ.inj len))

/-- Input marks, number of input cells where relevant and marked outputs.
The caller aligns them against the actual branch targets. -/
def Transfer (op : Impl) (ins : List Mark) (types : List Shape) (outs : Nat → List Mark) : Prop :=
  ∀ {n : Nat} {H : RunContext} {vs ys : List Value} {b : Nat}, n < 2^32 →
    Valid n ins vs → All n types vs → (op.sem H).pre vs → (op.sem H).rel b vs ys →
      ys.length = (outs b).length → Valid n (outs b) ys

private def sized (s : Shape) (k : Nat) : Bool := s.uniform && s.size == k

private theorem size_of {s : Shape} {k : Nat} {v : Value} (yes : sized s k)
    (good : s.Valid n v) : v.length = k := by
  simp only [sized, Bool.and_eq_true, beq_iff_eq] at yes
  exact (good.length yes.1).trans yes.2

variable {outs : Nat → List Mark}

private theorem initial (out : outs 0 = [.build 0]) (ss : List Shape) (ins : List Mark) :
    Transfer .arrayNew ins ss outs := by
  rintro n H _ _ _ small _ _ _ ⟨rfl, _, a, rfl⟩ _
  rw [out]
  exact .cons (start small a) .nil

private theorem increment {s t : Shape} {u : Mark} (one : sized t 1) (out : outs 0 = [.build 1]) :
    Transfer .arrayAppend [.build 0, u] [s, t] outs := by
  rintro n H _ _ _ _ good typed _ ⟨rfl, a, b, v, rfl, rfl⟩ _
  cases good with | cons h _ =>
  cases typed with | cons _ rest =>
  cases rest with | cons hv _ =>
  rw [out, size_of one hv]
  exact .cons (append_one h) .nil

private theorem wrap {x y : Mark} {k : Int} {pad : Nat} (fits : Felt.ofInt k = 0 → pad = 0 ∧ fits 0 x y)
    (out : outs 0 = [.ok y]) (ss : List Shape) : Transfer (.enumInit k pad) [x] ss outs := by
  rintro n H _ _ _ _ good _ _ ⟨rfl, v, rfl, rfl⟩ _
  cases good with | cons h _ =>
  rw [out]
  refine .cons ?_ .nil
  intro t eq
  have ⟨zero, rest⟩ := List.cons.inj eq
  obtain ⟨rfl, inc⟩ := fits zero
  cases rest
  exact ready inc h

private theorem unwrap {x y : Mark} {a b : Nat} {delta : Array Int} (fits : fits 0 x y)
    (big : b ≤ a) (out : outs 0 = [y]) (fail : free (outs 1)) (ss : List Shape) :
    Transfer (.enumV2 false [a,b] delta) [.ok x] ss outs := by
  rintro n H _ _ _ _ good _ _ ⟨sel, v, rfl, (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)⟩ len
  · cases good with | cons h _ =>
    rw [out, Nat.max_eq_left big, Nat.sub_self, List.drop_zero]
    exact .cons (ready fits (h v rfl)) .nil
  · exact free_valid fail len

private theorem bytesOut {x y : Mark} (out : outs 0 = [.bytes]) (ss : List Shape) :
    Transfer .structConstruct [.array, x, y] ss outs := by
  rintro n H _ _ _ _ good _ _ ⟨rfl, rfl⟩ _
  cases good with | cons h _ =>
  obtain ⟨a, b, rfl, small⟩ := h
  rw [out]
  exact .cons ⟨a, b, _, rfl, small⟩ .nil

private theorem bytesIn {s t : Nat} (out : outs 0 = [.array, .plain, .plain]) (ss : List Shape) :
    Transfer (.structDeconstruct [2, s, t]) [.bytes] ss outs := by
  rintro n H _ _ _ _ good _ _ ⟨rfl, v, rfl, rfl⟩ _
  cases good with | cons h _ =>
  obtain ⟨a, b, u, rfl, small⟩ := h
  rw [out]
  exact .cons ⟨a, b, rfl, small⟩ (.cons trivial (.cons trivial .nil))

private theorem packTail {x y z : Mark} {s t : Shape} (size : sized s 2)
    (fits : fits 0 x y) (out : outs 0 = [.tail y]) :
    Transfer .structConstruct [z, x] [s, t] outs := by
  rintro n H _ _ _ _ good typed _ ⟨rfl, rfl⟩ _
  cases good with | cons _ rest =>
  cases rest with | cons h last =>
  cases last
  cases typed with | cons ht _ =>
  rw [out]
  refine .cons ?_ .nil
  simp only [Mark.Valid, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.drop_append_of_le_length (Nat.le_of_eq (size_of size ht).symm), List.drop_eq_nil_of_le (Nat.le_of_eq (size_of size ht)), List.nil_append]
  exact ready fits h

private theorem unpackTail {x y : Mark} {k : Nat} (fits : fits 0 x y)
    (out : outs 0 = [.plain, y]) (ss : List Shape) :
    Transfer (.structDeconstruct [2, k]) [.tail x] ss outs := by
  rintro n H _ _ _ _ good _ ⟨u, rfl, len⟩ ⟨rfl, v, eq, rfl⟩ _
  cases eq
  cases good with | cons h _ =>
  have same : (u.drop 2).take k = u.drop 2 := by
    apply List.take_of_length_le
    simp [len]
  rw [out]
  simp only [Sierra.splitBy, same]
  exact .cons trivial (.cons (ready fits h) .nil)

private theorem copied {x y z : Mark} (left : fits 0 x y) (right : fits 0 x z)
    (out : outs 0 = [y, z]) (ss : List Shape) : Transfer .dup [x] ss outs := by
  rintro n H _ _ _ _ good _ _ ⟨rfl, v, rfl, rfl⟩ _
  cases good with | cons h _ =>
  rw [out]
  exact .cons (ready left h) (.cons (ready right h) .nil)

private theorem localStore {z x : Mark} (out : outs 0 = [x]) (ss : List Shape) :
    Transfer .storeLocal [z, x] ss outs := by
  rintro n H _ _ _ _ good _ _ ⟨rfl, _, _, rfl, rfl⟩ _
  rw [out]
  cases good with | cons _ rest => exact rest

private theorem moved {x : Mark} (out : outs 0 = [x]) (ss : List Shape) : Transfer .rename [x] ss outs := by
  rintro n H _ _ _ _ good _ _ ⟨rfl, v, rfl, rfl⟩ _
  rw [out]
  exact good

/-- Check all writes to marked variables, using only the instruction's
actual semantics and the verified operand widths. -/
def transfer (outs : Nat → List Mark) :
    (op : Impl) → (ins : List Mark) → (ss : List Shape) → Option (PLift (Transfer op ins ss outs))
  | .arrayNew, ins, ss =>
    if h : outs 0 = [.build 0] then some ⟨initial h ss ins⟩ else none
  | .arrayAppend, [.build 0, _], [_, t] =>
    if h : sized t 1 ∧ outs 0 = [.build 1] then some ⟨increment h.1 h.2⟩ else none
  | .enumInit k pad, [x], ss =>
    match out : outs 0 with
    | [.ok y] =>
      if h : Felt.ofInt k = 0 → pad = 0 ∧ fits 0 x y then some ⟨wrap h out ss⟩ else none
    | _ => none
  | .enumV2 false [a, b] _, [.ok x], ss =>
    match out : outs 0 with
    | [y] =>
      if h : fits 0 x y ∧ b ≤ a ∧ free (outs 1) then some ⟨unwrap h.1 h.2.1 out h.2.2 ss⟩ else none
    | _ => none
  | .structConstruct, [.array, _, _], ss =>
    if h : outs 0 = [.bytes] then some ⟨bytesOut h ss⟩ else none
  | .structDeconstruct [2, _, _], [.bytes], ss =>
    if h : outs 0 = [.array, .plain, .plain] then some ⟨bytesIn h ss⟩ else none
  | .structConstruct, [_, x], [s, _] =>
    match out : outs 0 with
    | [.tail y] =>
      if h : sized s 2 ∧ fits 0 x y then some ⟨packTail h.1 h.2 out⟩ else none
    | _ => none
  | .structDeconstruct [2, _], [.tail x], ss =>
    match out : outs 0 with
    | [.plain, y] =>
      if h : fits 0 x y then some ⟨unpackTail h out ss⟩ else none
    | _ => none
  | .dup, [x], ss =>
    match out : outs 0 with
    | [y, z] =>
      if h : fits 0 x y ∧ fits 0 x z then some ⟨copied h.1 h.2 out ss⟩ else none
    | _ => none
  | .storeLocal, [_, x], ss =>
    if h : outs 0 = [x] then some ⟨localStore h ss⟩ else none
  | .rename, [x], ss | .storeTemp, [x], ss =>
    if h : outs 0 = [x] then some ⟨by intro n H; exact moved h ss (H := H)⟩ else none
  | _, _, _ => none
end HairyCairoChecker.V1.Starknet.Span
