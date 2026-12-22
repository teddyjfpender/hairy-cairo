import HairyCairoChecker.Source.SignedSplit
import HairyCairoSpec.Refine.SymbolicStep
import HairyCairoSpec.Source.Core.Int

/-! # Integer-core bodies as finite lists of symbolic paths

`sym` evaluates a resolved expression on symbolic operands. Each operation has
its own case, so a body is any composition of them: no arrangement, literal or
width is fixed. A signed comparison, a checked sum or difference and a
conversion from felt252 *ask* a question (`Key`) with at most three answers,
and evaluation continues once for each answer. An answer already given on the
same path is reused.

`sym_sound` is the law. If the evaluation succeeds, then for every input the
integer-core value is defined, and one of the listed paths has true answers,
the same value and the same number of consumed range cells. `Key.facts` are the
arithmetic conditions that a true answer provides to the machine replay, and
`Key.valid` proves them.

Unsigned words, calls, and conversions of anything but a parameter have no
case. Their evaluation fails, and the declaration is refused.
-/

namespace HairyCairoChecker.Source.IntPaths

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoSpec.Source HairyCairoSpec.Source.SignedOps HairyCairoSpec.Math.Signed
open HairyCairoSpec.Source.Core.Int (Ty Expr Exprs Val Cmp Fn eval evalList)
open HairyCairoSpec.Sierra (asInt asInt_mul asInt_ofInt)

/-- Integer constant embedded in the Cairo field. -/
def num (n : Nat) : Term := .lit (Felt.ofNat' n)

/-- Position of a width among the witness atoms of one parameter. -/
def index : Width → Nat
  | .i8 => 0
  | .i16 => 1
  | .i32 => 2
  | .i64 => 3
  | .i128 => 4

/-- Atoms reserved for one parameter: its value and five splits. -/
def stride : Nat := 11

/-- The value of parameter `i`. -/
def operand (i : Nat) : Term := .atom (stride * i)
/-- Quotient of the split of a rejected parameter. -/
def quotient (w : Width) (i : Nat) : Term := .atom (stride * i + (2 * index w + 1))
/-- Remainder of the split of a rejected parameter. -/
def remainder (w : Width) (i : Nat) : Term := .atom (stride * i + (2 * index w + 2))

/-- The atoms denote the parameters and their splits. -/
def valuation (xs : List Felt) : Valuation := fun n =>
  let x := xs.getD (n / stride) 0
  match n % stride with
  | 0 => x
  | 1 => (SignedSplit.witness .i8 x).1
  | 2 => (SignedSplit.witness .i8 x).2
  | 3 => (SignedSplit.witness .i16 x).1
  | 4 => (SignedSplit.witness .i16 x).2
  | 5 => (SignedSplit.witness .i32 x).1
  | 6 => (SignedSplit.witness .i32 x).2
  | 7 => (SignedSplit.witness .i64 x).1
  | 8 => (SignedSplit.witness .i64 x).2
  | 9 => (SignedSplit.witness .i128 x).1
  | _ => (SignedSplit.witness .i128 x).2

/-- Every witness atom is the split of its parameter. -/
def Split (e : Valuation) : Prop := ∀ w i,
  (quotient w i).eval e = (SignedSplit.witness w ((operand i).eval e)).1 ∧
  (remainder w i).eval e = (SignedSplit.witness w ((operand i).eval e)).2

theorem valuation_operand (xs : List Felt) (i : Nat) : (operand i).eval (valuation xs) = xs.getD i 0 := by
  simp [operand, Term.eval, valuation, stride]

theorem valuation_split (xs : List Felt) : Split (valuation xs) := by
  intro w i
  rw [valuation_operand]
  cases w <;> simp [quotient, remainder, Term.eval, valuation, stride, index, Nat.mul_add_div]

/-- A question whose answer decides a branch, with its symbolic operands. -/
inductive Key where
  /-- Order of two signed words. -/
  | cmp (w : Width) (x y : Term)
  /-- Side on which a checked sum or difference leaves the interval. -/
  | ovf (sub : Bool) (w : Width) (x y : Term)
  /-- Whether parameter `i` fits a signed word: `.eq` when it does, else `.lt`. -/
  | cast (w : Width) (i : Nat)
  deriving DecidableEq

/-- Order of two integers. -/
def order (a b : Int) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- The true answer at a valuation. -/
def Key.answer (e : Valuation) : Key → Ordering
  | .cmp _ x y => order (asInt (x.eval e)) (asInt (y.eval e))
  | .ovf sub w x y => (overflowing sub w.half (asInt (x.eval e)) (asInt (y.eval e))).1
  | .cast w i => if fits w ((operand i).eval e) then .eq else .lt

/-- The operands are words of the stated width. -/
def Key.Typed (e : Valuation) : Key → Prop
  | .cmp w x y | .ovf _ w x y => InRange w.half (asInt (x.eval e)) ∧ InRange w.half (asInt (y.eval e))
  | .cast _ _ => True

/-- Answers a path may take. -/
def Key.options : Key → List Ordering
  | .cast _ _ => [.eq, .lt]
  | _ => [.lt, .eq, .gt]

/-- Sum or difference before wrapping. -/
def raw (sub : Bool) (x y : Term) : Term := if sub then .minus x y else x.add y

/-- Wrapped sum or difference on the given side. -/
def wrapped (w : Width) (side : Ordering) (z : Term) : Term :=
  match side with
  | .lt => z.add (num (2 * w.half))
  | .gt => .minus z (num (2 * w.half))
  | .eq => z

/-- The 128-bit column of a difference whose sign is known. -/
def diff (x y : Term) (less : Bool) : Term :=
  if less then (Term.minus x y).add (num (2^128)) else .minus x y

/-- Conditions provided by a true answer. -/
def Key.facts : Key → Ordering → List Fact
  | .cmp _ x y, o =>
    [if o = .eq then .same (.minus x y) (.lit 0) else .nonzero (.minus x y),
      .small (diff x y (o == .lt)), .small (diff y x (o == .gt))]
  | .ovf sub w x y, o =>
    let z := raw sub x y
    match o with
    | .lt => [.small (z.add (num (2^128 + w.half)))]
    | .gt => [.small (.minus z (num w.half))]
    | .eq => [.small (z.add (num w.half)), .small (z.add (num (2^128 - w.half)))]
  | .cast w i, o =>
    if o = .eq then [.small ((operand i).add (num w.half)), .small ((operand i).add (num (2^128 - w.half)))]
    else
      [.same (.minus ((Term.times (quotient w i) (num (SignedSplit.scale w))).add (remainder w i))
          (.minus (operand i) (num w.half))) (.lit 0),
        .nonzero (.minus (quotient w i) (num SignedSplit.top)), .small (remainder w i),
        .small ((remainder w i).add (num (SignedSplit.lift w))), .small (quotient w i)]

private theorem num_eval (e : Valuation) (n : Nat) : (num n).eval e = Felt.ofInt n := by
  simp [num, Term.eval, Felt.ofInt_natCast]

private theorem bounded {n : Int} (h : 0 ≤ n ∧ n < 2^128) : (Felt.ofInt n).val < 2^128 := by
  rw [Felt.val_ofInt_of_nonneg h.1 (by rw [PRIME_eq]; omega)]
  omega

private theorem encoded (x : Felt) : x = Felt.ofInt (asInt x) := (Sierra.ofInt_asInt x).symm

private theorem raw_eval (sub : Bool) (x y : Term) (e : Valuation) :
    (raw sub x y).eval e = Felt.ofInt (arithmetic sub (asInt (x.eval e)) (asInt (y.eval e))) := by
  cases sub
  · simp only [raw, Bool.false_eq_true, ite_false, Term.eval_add, arithmetic]
    rw [← encode_add, ← encoded, ← encoded]
  · simp only [raw, ite_true, Term.eval, arithmetic]
    rw [← encode_sub, ← encoded, ← encoded]

private theorem minus_eval (x y : Term) (e : Valuation) :
    (Term.minus x y).eval e = Felt.ofInt (asInt (x.eval e) - asInt (y.eval e)) :=
  raw_eval true x y e

private theorem diff_small {w : Width} {x y : Term} {e : Valuation} {less : Bool}
    (hx : InRange w.half (asInt (x.eval e))) (hy : InRange w.half (asInt (y.eval e)))
    (h : less = decide (asInt (x.eval e) < asInt (y.eval e))) : ((diff x y less).eval e).val < 2^128 := by
  have := w.bounds
  unfold InRange at hx hy
  subst h
  unfold diff
  split <;> simp only [Term.eval_add, minus_eval, num_eval, encode_add] <;>
    apply bounded <;> simp_all only [decide_eq_true_eq] <;> omega

private theorem ofInt_zero {n : Int} (lo : -(2^128) ≤ n) (hi : n < 2^128) : Felt.ofInt n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have k := congrArg asInt h
    rwa [asInt_ofInt lo hi, show asInt 0 = 0 by rfl] at k
  · rintro rfl
    rfl

private theorem sides {w : Width} {a b : Int} (sub : Bool) (ha : InRange w.half a) (hb : InRange w.half b) :
    -(2 * (w.half : Int)) ≤ arithmetic sub a b ∧ arithmetic sub a b < 2 * w.half := by
  unfold InRange at ha hb
  unfold arithmetic
  split <;> omega

private theorem sub_self (x : Felt) : x - x = 0 := by
  rw [encoded x, encode_sub, Int.sub_self]
  rfl

/-- A true answer proves all of its conditions. -/
theorem Key.valid {e : Valuation} (split : Split e) (k : Key) (typed : k.Typed e) :
    Valid (k.facts (k.answer e)) e := by
  intro f mem
  cases k with
  | cmp w x y =>
    obtain ⟨hx, hy⟩ := typed
    have size := w.bounds
    have bx := hx
    have bY := hy
    unfold InRange at bx bY
    simp only [Key.facts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · split
      · next h =>
        simp only [Fact.Holds, minus_eval]
        change _ = (0 : Felt)
        rw [ofInt_zero (by omega) (by omega)]
        simp only [Key.answer, order] at h
        repeat' split at h
        all_goals first | contradiction | omega
      · next h =>
        simp only [Fact.Holds, minus_eval]
        rw [ne_eq, ofInt_zero (by omega) (by omega)]
        intro z
        apply h
        simp only [Key.answer, order]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · apply diff_small hx hy
      simp only [Key.answer, order]
      repeat' split
      all_goals simp_all
    · apply diff_small hy hx
      simp only [Key.answer, order]
      repeat' split
      all_goals simp_all <;> omega
  | ovf sub w x y =>
    obtain ⟨hx, hy⟩ := typed
    have size := w.bounds
    have lim := sides sub hx hy
    simp only [Key.facts, Key.answer, overflowing_eq sub hx hy] at mem
    by_cases low : arithmetic sub (asInt (x.eval e)) (asInt (y.eval e)) < -w.half
    · simp only [low, ite_true, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      simp only [Fact.Holds, Term.eval_add, raw_eval, num_eval, encode_add]
      exact bounded (by omega)
    · by_cases high : w.half ≤ arithmetic sub (asInt (x.eval e)) (asInt (y.eval e))
      · simp only [low, high, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at mem
        subst mem
        have := raw_eval sub x y e
        have := num_eval e w.half
        simp only [Fact.Holds, Term.eval, *, encode_sub]
        exact bounded (by omega)
      · simp only [low, high, ite_false, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp only [Fact.Holds, Term.eval_add, raw_eval, num_eval, encode_add] <;>
          exact bounded (by omega)
  | cast w i =>
    obtain ⟨q, r⟩ := split w i
    simp only [Key.facts, Key.answer] at mem
    cases ok : fits w ((operand i).eval e) with
    | true =>
      have h := SignedSplit.accepted ok
      simp only [ok, ite_true, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · simpa only [Fact.Holds, Term.eval_add, num, Term.eval] using h.1
      · simpa only [Fact.Holds, Term.eval_add, num, Term.eval] using h.2
    | false =>
      obtain ⟨sum, trap, hr, hl, hq⟩ := SignedSplit.refused ok
      simp only [ok, Bool.false_eq_true, ite_false, reduceCtorEq, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · simp only [Fact.Holds, Term.eval, Term.eval_add, num, q, r]
        rw [sum]
        exact sub_self _
      all_goals simp only [Fact.Holds, Term.eval_add, Term.eval, num, q, r] <;> assumption

/-! ## Paths -/

/-- Answers given on a path, with its range consumption. -/
structure State where
  /-- Answered questions. -/
  known : List (Key × Ordering) := []
  /-- Range cells consumed. -/
  used : Nat := 0
  /-- Cells reserved behind the pointer by the statements executed so far. -/
  slack : Nat := 0
  /-- Libfuncs that consume range cells on this path. -/
  libs : List String := []

/-- Every recorded answer is the true one and concerns typed operands. -/
def State.Holds (e : Valuation) (s : State) : Prop :=
  ∀ r ∈ s.known, r.1.Typed e ∧ r.1.answer e = r.2

/-- Conditions provided by all answers of a path. -/
def State.facts (s : State) : List Fact := s.known.flatMap fun r => r.1.facts r.2

theorem State.valid {e : Valuation} (split : Split e) {s : State} (h : s.Holds e) : Valid s.facts e := by
  intro f mem
  obtain ⟨r, hr, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨t, a⟩ := h r hr
  rw [← a] at mem
  exact r.1.valid split t f mem

/-- Account for one range-checked statement: cells used and cells reserved. -/
def State.charge (s : State) (lib : String) (used reserved : Nat) : State :=
  { s with used := s.used + used, slack := max (s.slack - used) (reserved - used),
           libs := if lib ∈ s.libs then s.libs else lib :: s.libs }

private def stored (known : List (Key × Ordering)) (k : Key) : Option Ordering :=
  (known.find? (·.1 = k)).map (·.2)

/-- An answer that is already known, possibly with exchanged operands. -/
def reuse (known : List (Key × Ordering)) (k : Key) : Option Ordering :=
  match stored known k, k with
  | some o, _ => some o
  | none, .cmp w x y => (stored known (.cmp w y x)).map Ordering.swap
  | none, _ => none

/-- Continue with the known answer, or with each possible one. -/
def ask (k : Key) (s : State) : List (Ordering × State) :=
  match reuse s.known k with
  | some o => [(o, s)]
  | none => k.options.map fun o => (o, { s with known := (k, o) :: s.known })

private theorem stored_sound {e : Valuation} {s : State} (h : s.Holds e) {k : Key} {o : Ordering}
    (hit : stored s.known k = some o) : k.Typed e ∧ k.answer e = o := by
  unfold stored at hit
  cases hf : s.known.find? (·.1 = k) with
  | none => simp [hf] at hit
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at hit
    have eq : r.1 = k := by simpa using List.find?_some hf
    have := h r (List.mem_of_find?_eq_some hf)
    rw [eq, hit] at this
    exact this

private theorem order_swap (a b : Int) : (order a b).swap = order b a := by
  unfold order
  repeat' split
  all_goals first | rfl | omega

private theorem reuse_sound {e : Valuation} {s : State} (h : s.Holds e) {k : Key} {o : Ordering}
    (hit : reuse s.known k = some o) : k.answer e = o := by
  unfold reuse at hit
  split at hit
  · next q hs => cases hit; exact (stored_sound h hs).2
  · next w x y hs =>
    cases hq : stored s.known (.cmp w y x) with
    | none => simp [hq] at hit
    | some q =>
      simp only [hq, Option.map_some, Option.some.injEq] at hit
      have := (stored_sound h hq).2
      rw [← hit, ← this]
      exact (order_swap _ _).symm
  · cases hit

private theorem answer_option (e : Valuation) (k : Key) : k.answer e ∈ k.options := by
  cases k with
  | cast w i => simp only [Key.answer, Key.options]; split <;> simp
  | cmp w x y => simp only [Key.options]; cases Key.answer e (.cmp w x y) <;> simp
  | ovf s w x y => simp only [Key.options]; cases Key.answer e (.ovf s w x y) <;> simp

/-- The true answer is among the continuations. -/
theorem ask_sound {e : Valuation} {s : State} (h : s.Holds e) (k : Key) (typed : k.Typed e) :
    ∃ t, (k.answer e, t) ∈ ask k s ∧ t.Holds e ∧ t.used = s.used := by
  unfold ask
  cases hit : reuse s.known k with
  | some o =>
    rw [reuse_sound h hit]
    exact ⟨s, by simp, h, rfl⟩
  | none =>
    refine ⟨{ s with known := (k, k.answer e) :: s.known },
      List.mem_map.mpr ⟨_, answer_option e k, rfl⟩, ?_, rfl⟩
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨typed, rfl⟩
    · exact h r mem

/-! ## Symbolic evaluation -/

/-- Symbolic values. The shape of a value, and every Boolean, is known on a path. -/
inductive SVal where
  /-- A field element. -/
  | felt (t : Term)
  /-- A signed word. -/
  | int (w : Width) (t : Term)
  /-- A decided Boolean. -/
  | bool (b : Bool)
  /-- A tuple. -/
  | tuple (vs : List SVal)
  /-- `None`. -/
  | none
  /-- `Some`. -/
  | some (v : SVal)

mutual
/-- A symbolic value denotes a source value. -/
inductive Rep (e : Valuation) : SVal → Val → Prop where
  /-- Equal field elements. -/
  | felt (t : Term) : Rep e (.felt t) (.felt (t.eval e))
  /-- The encoded word, inside its interval. -/
  | int {w : Width} {t : Term} {n : Int} (range : InRange w.half n) (eq : t.eval e = Felt.ofInt n) :
      Rep e (.int w t) (.int (.i w) n)
  /-- The same Boolean. -/
  | bool (b : Bool) : Rep e (.bool b) (.bool b)
  /-- Componentwise. -/
  | tuple {vs : List SVal} {xs : List Val} (h : Reps e vs xs) : Rep e (.tuple vs) (.tuple xs)
  /-- `None`. -/
  | none : Rep e .none (.opt .none)
  /-- `Some`. -/
  | some {v : SVal} {x : Val} (h : Rep e v x) : Rep e (.some v) (.opt (.some x))

/-- Lists of the same length that denote each other pointwise. -/
inductive Reps (e : Valuation) : List SVal → List Val → Prop where
  /-- Empty lists. -/
  | nil : Reps e [] []
  /-- One more value. -/
  | cons {v : SVal} {x : Val} {vs : List SVal} {xs : List Val} (h : Rep e v x) (t : Reps e vs xs) :
      Reps e (v :: vs) (x :: xs)
end

theorem Reps.length {e : Valuation} : ∀ {vs : List SVal} {xs : List Val}, Reps e vs xs → vs.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => congrArg (· + 1) t.length

theorem Reps.append {e : Valuation} {us : List SVal} {ys : List Val} (h : Reps e us ys) :
    ∀ {vs : List SVal} {xs : List Val}, Reps e vs xs → Reps e (vs ++ us) (xs ++ ys)
  | _, _, .nil => h
  | _, _, .cons a t => .cons a (h.append t)

theorem Reps.reverse {e : Valuation} : ∀ {vs : List SVal} {xs : List Val},
    Reps e vs xs → Reps e vs.reverse xs.reverse
  | _, _, .nil => .nil
  | _, _, .cons a t => by
    rw [List.reverse_cons, List.reverse_cons]
    exact Reps.append (.cons a .nil) t.reverse

theorem Reps.get {e : Valuation} : ∀ {vs : List SVal} {xs : List Val}, Reps e vs xs →
    ∀ {i : Nat} {v : SVal}, vs[i]? = .some v → ∃ x, xs[i]? = .some x ∧ Rep e v x
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons a t, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, a⟩
  | _, _, .cons a t, i+1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact t.get h

/-- Most paths accepted for one declaration. -/
def limit : Nat := 256

/-- The paths of an evaluation, or refusal. -/
abbrev Paths (α : Type) := Option (List (α × State))

/-- Continue on every path. -/
def Paths.seq {α β : Type} (m : Paths α) (f : α → State → Paths β) : Paths β :=
  match m with
  | .none => .none
  | .some xs => match xs.mapM (m := Option) fun r => f r.1 r.2 with
    | .none => .none
    | .some ys => if ys.flatten.length ≤ limit then .some ys.flatten else .none

/-- Libfunc name of a width. -/
def _root_.HairyCairoSpec.Source.SignedOps.Width.name : Width → String
  | .i8 => "i8"
  | .i16 => "i16"
  | .i32 => "i32"
  | .i64 => "i64"
  | .i128 => "i128"

/-- Truth of a comparison from the order of its operands. -/
def holds : Cmp → Ordering → Bool
  | .lt, o => o == .lt
  | .le, o => o != .gt
  | .eq, o => o == .eq
  | .ne, o => o != .eq

private def compare (op : Cmp) (w : Width) (x y : Term) (s : State) : Paths SVal :=
  .some ((ask (.cmp w x y) s).map fun r => (.bool (holds op r.1),
    if op.cost = 0 then r.2 else r.2.charge (w.name ++ "_diff") op.cost 1))

private def checked (sub : Bool) (w : Width) (x y : Term) (s : State) : Paths SVal :=
  .some ((ask (.ovf sub w x y) s).map fun r =>
    (.tuple [.int w (wrapped w r.1 (raw sub x y)), .bool (r.1 != .eq)],
      r.2.charge (w.name ++ if sub then "_overflowing_sub_impl" else "_overflowing_add_impl")
        (advance w r.1) (advance w .eq)))

/-- The parameter an atom may stand for. The caller compares it with `operand`. -/
def parameter : Term → Nat
  | .atom n => n / stride
  | _ => 0

private def convert (w : Width) (i : Nat) (s : State) : Paths SVal :=
  .some ((ask (.cast w i) s).map fun r =>
    (if r.1 = .eq then .some (.int w (operand i)) else .none,
      r.2.charge (w.name ++ "_try_from_felt252") (consumption w (r.1 = .eq)) 3))

mutual
/-- All paths of an expression in a symbolic environment. -/
def sym (env : List SVal) : Expr → State → Paths SVal
  | .lit .felt n, s => .some [(.felt (.lit (Felt.ofInt n)), s)]
  | .lit (.int (.i w)) n, s =>
    if -(w.half : Int) ≤ n ∧ n < w.half then .some [(.int w (.lit (Felt.ofInt n)), s)] else .none
  | .lit .bool n, s =>
    if n = 0 then .some [(.bool false, s)] else if n = 1 then .some [(.bool true, s)] else .none
  | .lit _ _, _ => .none
  | .var i, s => env[i]?.map fun v => [(v, s)]
  | .tuple xs, s => (symList env xs s).seq fun vs s => .some [(.tuple vs, s)]
  | .add x y, s => (sym env x s).seq fun a s => (sym env y s).seq fun b s =>
    match a, b with
    | .felt a, .felt b => .some [(.felt (a.add b), s)]
    | _, _ => .none
  | .cmp op x y, s => (sym env x s).seq fun a s => (sym env y s).seq fun b s =>
    match a, b with
    | .int w a, .int v b => if w = v then compare op w a b s else .none
    | _, _ => .none
  | .cond c t f, s => (sym env c s).seq fun c s =>
    match c with
    | .bool true => sym env t s
    | .bool false => sym env f s
    | _ => .none
  | .ovf sub x y, s => (sym env x s).seq fun a s => (sym env y s).seq fun b s =>
    match a, b with
    | .int w a, .int v b => if w = v then checked sub w a b s else .none
    | _, _ => .none
  | .wide x y, s => (sym env x s).seq fun a s => (sym env y s).seq fun b s =>
    match a, b with
    | .int w a, .int v b => if w = v then w.double.map fun u => [(.int u (.times a b), s)] else .none
    | _, _ => .none
  | .into x, s => (sym env x s).seq fun a s =>
    match a with
    | .int _ a => .some [(.felt a, s)]
    | _ => .none
  | .tryInto (.i w) x, s => (sym env x s).seq fun a s =>
    match a with
    | .felt a => if a = operand (parameter a) then convert w (parameter a) s else .none
    | _ => .none
  | .tryInto (.u _) _, _ => .none
  | .opt x t f, s => (sym env x s).seq fun a s =>
    match a with
    | .some v => sym (v :: env) t s
    | .none => sym env f s
    | _ => .none
  | .call _ _, _ => .none
  | .bind n x body, s => (sym env x s).seq fun a s =>
    match n, a with
    | 0, v => sym (v :: env) body s
    | n+1, .tuple vs => if vs.length = n+1 then sym (vs.reverse ++ env) body s else .none
    | _, _ => .none

/-- All paths of a list of expressions, left to right. -/
def symList (env : List SVal) : Exprs → State → Paths (List SVal)
  | .nil, s => .some [([], s)]
  | .cons x xs, s => (sym env x s).seq fun v s => (symList env xs s).seq fun vs s => .some [(v :: vs, s)]
end

/-- One listed path agrees with a source evaluation. -/
def Covers {α β : Type} (e : Valuation) (R : α → β → Prop) (s : State) (out : List (α × State))
    (r : Option (β × Nat)) : Prop :=
  ∃ x k a t, r = .some (x, k) ∧ (a, t) ∈ out ∧ R a x ∧ t.Holds e ∧ t.used = s.used + k

private theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .some y
  | [], _, _, _, h => by simp at h
  | x :: xs, ys, h, a, mem => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hz, rfl⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨z, hz, eq⟩ := mapM_mem hz a mem
      exact ⟨z, by simp [hz], eq⟩

private theorem seq_inv {α β : Type} {m : Paths α} {f : α → State → Paths β} {out : List (β × State)}
    (h : m.seq f = .some out) : ∃ xs, m = .some xs ∧
      ∀ a t, (a, t) ∈ xs → ∃ ys, f a t = .some ys ∧ ∀ y ∈ ys, y ∈ out := by
  unfold Paths.seq at h
  cases m with
  | none => cases h
  | some xs =>
    refine ⟨xs, rfl, fun a t mem => ?_⟩
    simp only at h
    cases hm : xs.mapM (m := Option) (fun r => f r.1 r.2) with
    | none => simp [hm] at h
    | some ys =>
      simp only [hm] at h
      split at h
      · cases h
        obtain ⟨y, hy, eq⟩ := mapM_mem hm (a, t) mem
        exact ⟨y, eq, fun z hz => List.mem_flatten.mpr ⟨y, hy, hz⟩⟩
      · cases h

section Sound

variable {e : Valuation}

private theorem word {w : Width} {t : Term} {n : Int} (range : InRange w.half n) (eq : t.eval e = Felt.ofInt n) :
    asInt (t.eval e) = n := by
  have := w.bounds
  unfold InRange at range
  rw [eq, asInt_ofInt (by omega) (by omega)]

private theorem holds_test (op : Cmp) (a b : Int) : holds op (order a b) = op.test a b := by
  unfold order
  repeat' split
  all_goals cases op <;> simp only [Cmp.test] <;>
    first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm

private theorem compare_sound (op : Cmp) {w : Width} {x y : Term} {a b : Int} {s : State} (h : s.Holds e)
    (ha : InRange w.half a) (hb : InRange w.half b) (ea : x.eval e = Felt.ofInt a) (eb : y.eval e = Felt.ofInt b)
    {out : List (SVal × State)} (run : compare op w x y s = .some out) :
    Covers e (Rep e) s out (.some (.bool (op.test a b), op.cost)) := by
  cases run
  have typed : (Key.cmp w x y).Typed e := by simp only [Key.Typed, word ha ea, word hb eb]; exact ⟨ha, hb⟩
  obtain ⟨t, mem, ht, used⟩ := ask_sound h (.cmp w x y) typed
  have ans : (Key.cmp w x y).answer e = order a b := by simp only [Key.answer, word ha ea, word hb eb]
  rw [ans] at mem
  refine ⟨_, _, _, _, rfl, List.mem_map.mpr ⟨_, mem, rfl⟩, ?_, ?_, ?_⟩
  · simp only [holds_test]; exact .bool _
  · split
    · exact ht
    · exact ht
  · split
    · next z => rw [used, z, Nat.add_zero]
    · simp only [State.charge, used]

private theorem checked_sound (sub : Bool) {w : Width} {x y : Term} {a b : Int} {s : State} (h : s.Holds e)
    (ha : InRange w.half a) (hb : InRange w.half b) (ea : x.eval e = Felt.ofInt a) (eb : y.eval e = Felt.ofInt b)
    {out : List (SVal × State)} (run : checked sub w x y s = .some out) :
    Covers e (Rep e) s out (.some (.tuple [.int (.i w) (overflowing sub w.half a b).2,
      .bool ((overflowing sub w.half a b).1 != .eq)], advance w (overflowing sub w.half a b).1)) := by
  cases run
  have typed : (Key.ovf sub w x y).Typed e := by simp only [Key.Typed, word ha ea, word hb eb]; exact ⟨ha, hb⟩
  obtain ⟨t, mem, ht, used⟩ := ask_sound h (.ovf sub w x y) typed
  have ans : (Key.ovf sub w x y).answer e = (overflowing sub w.half a b).1 := by
    simp only [Key.answer, word ha ea, word hb eb]
  rw [ans] at mem
  refine ⟨_, _, _, _, rfl, List.mem_map.mpr ⟨_, mem, rfl⟩, ?_, ht, ?_⟩
  · refine .tuple (.cons (.int (overflowing_bounds sub (by have := w.bounds; omega) a b) ?_) (.cons (.bool _) .nil))
    have z : (raw sub x y).eval e = Felt.ofInt (arithmetic sub a b) := by
      rw [raw_eval, word ha ea, word hb eb]
    rw [overflowing_eq sub ha hb]
    simp only
    split
    · simp only [wrapped, Term.eval_add, z, num_eval, encode_add]
      exact congrArg _ (by omega)
    · split
      · simp only [wrapped, Term.eval, z, num_eval, encode_sub]
        exact congrArg _ (by omega)
      · exact z
  · simp only [State.charge, used]

private theorem convert_sound {w : Width} {i : Nat} {x : Felt} {s : State} (h : s.Holds e)
    (ex : (operand i).eval e = x) {out : List (SVal × State)} (run : convert w i s = .some out) :
    Covers e (Rep e) s out (.some (.opt ((converted w x).map (.int (.i w))), consumption w (fits w x))) := by
  cases run
  obtain ⟨t, mem, ht, used⟩ := ask_sound h (.cast w i) trivial
  have ans : (Key.cast w i).answer e = if fits w x then .eq else .lt := by simp only [Key.answer, ex]
  rw [ans] at mem
  refine ⟨_, _, _, _, rfl, List.mem_map.mpr ⟨_, mem, rfl⟩, ?_, ht, ?_⟩
  · cases ok : fits w x with
    | true =>
      have r : -(w.half : Int) ≤ centered x ∧ centered x < w.half := of_decide_eq_true ok
      simp only [ite_true, converted, narrow, r, and_self, Option.map_some]
      exact .some (.int r (by rw [ex, centered_exact]))
    | false =>
      have r : ¬ (-(w.half : Int) ≤ centered x ∧ centered x < w.half) := of_decide_eq_false ok
      simp only [Bool.false_eq_true, ite_false, reduceCtorEq, converted, narrow, r, Option.map_none]
      exact .none
  · simp only [State.charge, used]
    cases fits w x <;> simp

mutual
/-- The law: every operation of the body is covered on every input. -/
theorem sym_sound (fs : List Fn) : ∀ (x : Expr) {env : List SVal} {xs : List Val} {s : State}
    {out : List (SVal × State)}, sym env x s = .some out → Reps e env xs → s.Holds e →
    Covers e (Rep e) s out (eval fs xs x)
  | .lit .felt n, _, _, s, _, run, _, h => by
    cases run
    exact ⟨_, 0, _, _, rfl, List.mem_singleton.mpr rfl, .felt _, h, rfl⟩
  | .lit (.int (.i w)) n, _, _, s, _, run, _, h => by
    simp only [sym] at run
    split at run
    · next r =>
      cases run
      have r' : (Core.Int.Word.i w).lo ≤ n ∧ n < (Core.Int.Word.i w).hi := r
      exact ⟨_, 0, _, _, by simp only [eval, Core.Int.literal, r', and_self, ite_true, Option.map_some],
        List.mem_singleton.mpr rfl, .int r rfl, h, rfl⟩
    · cases run
  | .lit .bool n, _, _, s, _, run, _, h => by
    simp only [sym] at run
    split at run
    · next z => cases run; subst z; exact ⟨_, 0, _, _, rfl, List.mem_singleton.mpr rfl, .bool _, h, rfl⟩
    · split at run
      · next z => cases run; subst z; exact ⟨_, 0, _, _, rfl, List.mem_singleton.mpr rfl, .bool _, h, rfl⟩
      · cases run
  | .lit (.int (.u _)) _, _, _, _, _, run, _, _ => by simp [sym] at run
  | .lit (.tuple _) _, _, _, _, _, run, _, _ => by simp [sym] at run
  | .lit (.option _) _, _, _, _, _, run, _, _ => by simp [sym] at run
  | .var i, env, _, s, _, run, he, h => by
    simp only [sym] at run
    cases hv : env[i]? with
    | none => simp [hv] at run
    | some v =>
      simp only [hv, Option.map_some, Option.some.injEq] at run
      subst run
      obtain ⟨x, hx, rep⟩ := he.get hv
      exact ⟨_, 0, _, _, by simp only [eval, hx, Option.map_some], List.mem_singleton.mpr rfl, rep, h, rfl⟩
  | .tuple ys, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := symList_sound fs ys r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    cases r₂
    exact ⟨_, k, _, _, by rw [eval, ev]; rfl, sub _ (List.mem_singleton.mpr rfl), .tuple rep, ht, used⟩
  | .add x y, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    obtain ⟨o₃, r₃, k₃⟩ := seq_inv r₂
    obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs y r₃ he ht
    obtain ⟨o₄, r₄, sub'⟩ := k₃ _ _ mem'
    cases rep <;> cases rep' <;> try (simp at r₄; done)
    cases r₄
    refine ⟨_, k + k', _, _, by rw [eval, ev, ev']; rfl, sub _ (sub' _ (List.mem_singleton.mpr rfl)), ?_, ht',
      by omega⟩
    rw [← Term.eval_add]
    exact .felt _
  | .cmp op x y, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    obtain ⟨o₃, r₃, k₃⟩ := seq_inv r₂
    obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs y r₃ he ht
    obtain ⟨o₄, r₄, sub'⟩ := k₃ _ _ mem'
    cases rep <;> cases rep' <;> try (simp at r₄; done)
    next w a n ra ea w' b m rb eb =>
    simp only at r₄
    split at r₄
    · next same =>
      subst same
      obtain ⟨z, l, c, u, ez, mz, rz, hu, uz⟩ := compare_sound op ht' ra rb ea eb r₄
      cases ez
      exact ⟨_, k + k' + op.cost, _, _, by rw [eval, ev, ev']; simp, sub _ (sub' _ mz), rz, hu, by omega⟩
    · cases r₄
  | .cond c x y, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs c r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    cases rep <;> try (simp at r₂; done)
    next b =>
    cases b
    · obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs y r₂ he ht
      exact ⟨_, k + k', _, _, by rw [eval, ev]; simp [ev'], sub _ mem', rep', ht', by omega⟩
    · obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs x r₂ he ht
      exact ⟨_, k + k', _, _, by rw [eval, ev]; simp [ev'], sub _ mem', rep', ht', by omega⟩
  | .ovf q x y, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    obtain ⟨o₃, r₃, k₃⟩ := seq_inv r₂
    obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs y r₃ he ht
    obtain ⟨o₄, r₄, sub'⟩ := k₃ _ _ mem'
    cases rep <;> cases rep' <;> try (simp at r₄; done)
    next w a n ra ea w' b m rb eb =>
    simp only at r₄
    split at r₄
    · next same =>
      subst same
      obtain ⟨z, l, c, u, ez, mz, rz, hu, uz⟩ := checked_sound q ht' ra rb ea eb r₄
      cases ez
      exact ⟨_, k + k' + advance w (overflowing q w.half n m).1, _, _,
        by rw [eval, ev, ev']; simp [Core.Int.Word.overflowing], sub _ (sub' _ mz), rz, hu, by omega⟩
    · cases r₄
  | .wide x y, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    obtain ⟨o₃, r₃, k₃⟩ := seq_inv r₂
    obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs y r₃ he ht
    obtain ⟨o₄, r₄, sub'⟩ := k₃ _ _ mem'
    cases rep <;> cases rep' <;> try (simp at r₄; done)
    next w a n ra ea w' b m rb eb =>
    simp only at r₄
    split at r₄
    · next same =>
      subst same
      cases d : w.double with
      | none => simp [d] at r₄
      | some u =>
        simp only [d, Option.map_some, Option.some.injEq] at r₄
        subst r₄
        refine ⟨_, k + k', _, _, by rw [eval, ev, ev']; simp [Core.Int.Word.double, d],
          sub _ (sub' _ (List.mem_singleton.mpr rfl)), .int (product_bounds ?_ ra rb) ?_, ht', by omega⟩
        · cases w <;> simp only [Width.double, Option.some.injEq, reduceCtorEq] at d <;> subst d <;> decide
        · simp only [Term.eval]
          rw [asInt_mul, word ra ea, word rb eb]
          rfl
    · cases r₄
  | .into x, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    cases rep <;> try (simp at r₂; done)
    next w a n ra ea =>
    cases r₂
    refine ⟨_, k, _, _, by rw [eval, ev]; rfl, sub _ (List.mem_singleton.mpr rfl), ?_, ht, used⟩
    rw [← ea]
    exact .felt _
  | .tryInto (.i w) x, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    cases rep <;> try (simp at r₂; done)
    next a =>
    simp only at r₂
    split at r₂
    · next param =>
      obtain ⟨z, l, c, u, ez, mz, rz, hu, uz⟩ := convert_sound ht (congrArg (Term.eval e) param).symm r₂
      cases ez
      exact ⟨_, k + consumption w (fits w (a.eval e)), _, _, by rw [eval, ev]; simp [Core.Int.Word.convert],
        sub _ mz, rz, hu, by omega⟩
    · cases r₂
  | .tryInto (.u _) _, _, _, _, _, run, _, _ => by simp [sym] at run
  | .opt x y z, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    cases rep <;> try (simp at r₂; done)
    · obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs z r₂ he ht
      exact ⟨_, k + k', _, _, by rw [eval, ev]; simp [ev'], sub _ mem', rep', ht', by omega⟩
    · next rep =>
      obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs y r₂ (.cons rep he) ht
      exact ⟨_, k + k', _, _, by rw [eval, ev]; simp [ev'], sub _ mem', rep', ht', by omega⟩
  | .call _ _, _, _, _, _, run, _, _ => by simp [sym] at run
  | .bind n x body, _, _, s, _, run, he, h => by
    simp only [sym] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    match n with
    | 0 =>
      obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := sym_sound fs body r₂ (.cons rep he) ht
      exact ⟨_, k + k', _, _, by rw [eval, ev]; simp [ev'], sub _ mem', rep', ht', by omega⟩
    | n+1 =>
      cases rep <;> try (simp at r₂; done)
      next vs xs reps =>
      simp only at r₂
      split at r₂
      · next len =>
        obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ :=
          sym_sound fs body r₂ (Reps.append he reps.reverse) ht
        have len' : xs.length = n + 1 := by rw [← reps.length, len]
        exact ⟨_, k + k', _, _, by rw [eval, ev]; simp [len', ev'], sub _ mem', rep', ht', by omega⟩
      · cases r₂

/-- The law for lists of expressions. -/
theorem symList_sound (fs : List Fn) : ∀ (ys : Exprs) {env : List SVal} {xs : List Val} {s : State}
    {out : List (List SVal × State)}, symList env ys s = .some out → Reps e env xs → s.Holds e →
    Covers e (Reps e) s out (evalList fs xs ys)
  | .nil, _, _, s, _, run, _, h => by
    cases run
    exact ⟨_, 0, _, _, rfl, List.mem_singleton.mpr rfl, .nil, h, rfl⟩
  | .cons x ys, _, _, s, _, run, he, h => by
    simp only [symList] at run
    obtain ⟨o₁, r₁, k₁⟩ := seq_inv run
    obtain ⟨v, k, a, t, ev, mem, rep, ht, used⟩ := sym_sound fs x r₁ he h
    obtain ⟨o₂, r₂, sub⟩ := k₁ _ _ mem
    obtain ⟨o₃, r₃, k₃⟩ := seq_inv r₂
    obtain ⟨v', k', b, t', ev', mem', rep', ht', used'⟩ := symList_sound fs ys r₃ he ht
    obtain ⟨o₄, r₄, sub'⟩ := k₃ _ _ mem'
    cases r₄
    exact ⟨_, k + k', _, _, by rw [evalList, ev, ev']; rfl, sub _ (sub' _ (List.mem_singleton.mpr rfl)),
      .cons rep rep', ht', by omega⟩
end

end Sound

/-! ## Declarations -/

/-- One path of a declaration: its result cells and its state. -/
structure Path where
  /-- Flat result cells. -/
  cells : List Term
  /-- Answers and range consumption. -/
  state : State

/-- Symbolic parameters from position `i`. Unsigned parameters are refused. -/
def params : Nat → List Ty → Option (List SVal)
  | _, [] => .some []
  | i, .felt :: ts => (params (i+1) ts).map (.felt (operand i) :: ·)
  | i, .int (.i w) :: ts => (params (i+1) ts).map (.int w (operand i) :: ·)
  | _, _ => .none

/-- The cell of a flat value. -/
def cell : SVal → Option Term
  | .felt t | .int _ t => .some t
  | .bool b => .some (if b then .lit 1 else .lit 0)
  | _ => .none

/-- The cells of a flat value or a tuple of flat values. -/
def cells : SVal → Option (List Term)
  | .tuple vs => vs.mapM cell
  | v => (cell v).map fun t => [t]

/-- All paths of a declaration. -/
def paths (d : Core.Int.Function) : Option (List Path) := do
  let env ← params 0 d.params
  let out ← sym env.reverse d.body {}
  out.mapM fun r => (cells r.1).map fun ts => ⟨ts, r.2⟩

/-- Field encoding of a flat argument. -/
def encode : Val → Felt
  | .felt x => x
  | .int _ n => Felt.ofInt n
  | _ => 0

private theorem params_rep {e : Valuation} : ∀ {ts : List Ty} {i : Nat} {vs : List SVal} {xs : List Val},
    params i ts = .some vs → Core.Int.Typed xs ts →
    (∀ j (h : j < xs.length), (operand (i + j)).eval e = encode xs[j]) → Reps e vs xs
  | [], _, _, [], h, _, _ => by cases h; exact .nil
  | [], _, _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, _, [], _, h, _ => h.elim
  | t :: ts, i, vs, x :: xs, h, ⟨tx, txs⟩, en => by
    have first := en 0 (by simp)
    have rest : ∀ j (h : j < xs.length), (operand (i + 1 + j)).eval e = encode xs[j] := by
      intro j hj
      have := en (j+1) (by simp; omega)
      rwa [show i + (j+1) = i + 1 + j by omega] at this
    simp only [Nat.add_zero, List.getElem_cons_zero] at first
    match t, x, tx with
    | .felt, .felt y, _ =>
      simp only [params, Option.map_eq_some_iff] at h
      obtain ⟨us, hu, rfl⟩ := h
      refine .cons ?_ (params_rep hu txs rest)
      simp only [encode] at first
      rw [← first]
      exact .felt _
    | .int (.i w), .int _ n, ⟨rfl, r⟩ =>
      simp only [params, Option.map_eq_some_iff] at h
      obtain ⟨us, hu, rfl⟩ := h
      exact .cons (.int r first) (params_rep hu txs rest)
    | .int (.u _), _, _ => simp [params] at h

private theorem cell_eval {e : Valuation} {v : SVal} {x : Val} {t : Term} (h : Rep e v x) (c : cell v = .some t) :
    x.cells = [t.eval e] := by
  cases h <;> simp only [cell, Option.some.injEq, reduceCtorEq] at c <;> subst c
  · simp [Val.cells]
  · next eq => simp [Val.cells, eq]
  · next b => cases b <;> simp [Val.cells, Term.eval]

private theorem list_cells {e : Valuation} : ∀ {vs : List SVal} {xs : List Val} {ts : List Term},
    Reps e vs xs → vs.mapM cell = .some ts → (xs.map Val.cells).flatten = ts.map (Term.eval e)
  | _, _, _, .nil, h => by cases h; rfl
  | _, _, _, .cons a t, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    simp only [List.map_cons, List.flatten_cons, cell_eval a hc, list_cells t hcs, List.singleton_append]

private theorem cells_eval {e : Valuation} {v : SVal} {x : Val} {ts : List Term} (h : Rep e v x)
    (c : cells v = .some ts) : x.cells = ts.map (Term.eval e) := by
  cases h with
  | tuple r =>
    have := list_cells r c
    simpa [Val.cells] using this
  | felt t => cases c; simp [Val.cells]
  | int r eq => cases c; simp [Val.cells, eq]
  | bool b => cases c; cases b <;> simp [Val.cells, Term.eval]
  | none => simp [cells, cell] at c
  | some r => simp [cells, cell] at c

/-- For every typed input the source value is defined, and one listed path has
valid conditions, the same cells and the same range consumption. -/
theorem paths_sound {d : Core.Int.Function} {ps : List Path} (h : paths d = .some ps) (fs : List Fn)
    {xs : List Val} (typed : Core.Int.Typed xs d.params) :
    ∃ v q, q ∈ ps ∧ eval fs xs.reverse d.body = .some (v, q.state.used) ∧
      Valid q.state.facts (valuation (xs.map encode)) ∧
      v.cells = q.cells.map (Term.eval (valuation (xs.map encode))) := by
  simp only [paths, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨env, hp, out, run, conv⟩ := h
  have rep : Reps (valuation (xs.map encode)) env xs := by
    refine params_rep hp typed fun j hj => ?_
    rw [valuation_operand, Nat.zero_add]
    simp [List.getD_eq_getElem?_getD, hj]
  obtain ⟨v, k, a, t, ev, mem, ra, ht, used⟩ := sym_sound fs d.body run rep.reverse (by simp [State.Holds])
  obtain ⟨q, hq, eq⟩ := mapM_mem conv _ mem
  simp only [Option.map_eq_some_iff] at eq
  obtain ⟨ts, ht', rfl⟩ := eq
  refine ⟨v, _, hq, ?_, State.valid (valuation_split _) ht, cells_eval ra ht'⟩
  simp only [Nat.zero_add] at used
  rw [ev, used]

end HairyCairoChecker.Source.IntPaths
