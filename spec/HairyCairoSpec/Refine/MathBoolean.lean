import HairyCairoSpec.Math.Boolean
import HairyCairoSpec.Refine.AutomaticRules
import HairyCairoSpec.Refine.CanRun
import HairyCairoSpec.Refine.Libfuncs.Boolean

/-! # Boolean truth tables, Sierra relations and execution of the actual fragments -/

namespace HairyCairoSpec.Refine.MathBoolean

open Math.Boolean MathUnsigned Sierra Casm TypedFlow

/-- Canonical, individually typed input cells. -/
def inputs (k : Op) (x y : Bool) : List Sierra.Value :=
  (operands k x y).map fun n => [Felt.ofNat' n]

/-- All five operations have one fallthrough branch and one result cell. -/
def answer (k : Op) (x y : Bool) : Answer := ⟨0, [[Felt.ofNat' (value k x y)]]⟩

/-- Look for an exact row. In particular, a nonzero field cell other than
one is inadmissible, even when the lowering itself is a passthrough. -/
def predict (k : Op) (xs : List Sierra.Value) : Option Answer := do
  let (x, y) ← [(false, false), (false, true), (true, false), (true, true)].find? fun (x, y) =>
    decide (xs = inputs k x y)
  return answer k x y

/-- The domain and result are exactly the independent truth table. -/
theorem predict_iff (k : Op) (xs : List Sierra.Value) (a : Answer) :
    predict k xs = some a ↔ ∃ x y, xs = inputs k x y ∧ a = answer k x y := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, found, eq⟩ := Option.bind_eq_some_iff.mp h
    have row := List.find?_some found
    exact ⟨x, y, of_decide_eq_true row, (Option.some.inj eq).symm⟩
  · rintro ⟨x, y, rfl, rfl⟩
    cases k <;> cases x <;> cases y <;> rfl

/-- Sierra semantics corresponding to each mathematical operation. -/
def sem : Op → LibfuncSem
  | .conj => boolBinary .conj
  | .disj => boolBinary .disj
  | .xor => boolBinary .xor
  | .negate => boolNot
  | .toField => passthrough

/-- The type id belongs to the nominal Boolean, including when the result is a field. -/
def argumentTypes (k : Op) (n : Nat) : List Ty :=
  (operands k false false).map fun _ => Ty.mk (some n) [.bit]

/-- Only the field conversion changes the result type. -/
def resultType (k : Op) (n : Nat) : Ty :=
  if k = .toField then scalar .field else Ty.mk (some n) [.bit]

theorem typed (k : Op) (n : Nat) (x y : Bool) : Typed (argumentTypes k n) (inputs k x y) := by
  have good (b : Bool) : Good [.bit] [Felt.ofNat' b.toNat] :=
    .cons (by cases b <;> decide) .nil
  cases k <;> first
    | exact .cons (good x) .nil
    | exact .cons (good x) (.cons (good y) .nil)

private theorem takeTag {n : Nat} {ts : List Ty} {xs : List Sierra.Value}
    (h : Typed (Ty.mk (some n) [.bit] :: ts) xs) :
    ∃ b : Bool, ∃ rest, xs = [Felt.ofNat' b.toNat] :: rest ∧ Typed ts rest := by
  cases h with
  | cons hv ht =>
    cases hv with
    | cons hb he =>
      cases he
      rcases hb with rfl | rfl
      · exact ⟨false, _, rfl, ht⟩
      · exact ⟨true, _, rfl, ht⟩

/-- Every typed input has a row, including both possibilities for each tag. -/
theorem total {k : Op} {n : Nat} {xs : List Sierra.Value}
    (h : Typed (argumentTypes k n) xs) : ∃ x y, xs = inputs k x y := by
  cases k
  all_goals
    obtain ⟨x, _, rfl, rest⟩ := takeTag (n := n) h
    first
    | obtain ⟨y, _, rfl, done⟩ := takeTag (n := n) rest
      cases done
      exact ⟨x, y, rfl⟩
    | cases rest
      exact ⟨x, false, rfl⟩

private def rule (k : Op) (n : Nat) : Rule (fun _ => sem k) :=
  match k with
  | .conj => combine n .conj
  | .disj => combine n .disj
  | .xor => combine n .xor
  | .negate => negate n
  | .toField => bitToField n

/-- The typed Sierra relation admits precisely this result. The branch,
field embedding and truth table are compared on every input combination. -/
theorem exact_result (k : Op) (x y : Bool) :
    Exact (sem k) (inputs k x y) (answer k x y) := by
  have args : (rule k 0).inputs = argumentTypes k 0 := by cases k <;> rfl
  have eval : (rule k 0).eval (inputs k x y) = ((answer k x y).branch, (answer k x y).outputs) := by
    cases k <;> cases x <;> cases y <;> rfl
  obtain ⟨_, _, _, valid⟩ := (rule k 0).valid _ (args.symm ▸ typed k 0 x y)
  rw [eval] at valid
  obtain ⟨pre, det, out⟩ := valid ⟨fun _ => none, 0⟩
  exact ⟨pre, by cases k <;> exact Nat.zero_lt_one, out, det⟩

/-- The typed relation and the independent prediction agree in both directions. -/
theorem typed_iff (k : Op) (n : Nat) (xs : List Sierra.Value) (a : Answer) :
    predict k xs = some a ↔ Typed (argumentTypes k n) xs ∧ (sem k).rel a.branch xs a.outputs := by
  rw [predict_iff]
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨typed k n x y, (exact_result k x y).valid⟩
  · rintro ⟨args, rel⟩
    obtain ⟨x, y, rfl⟩ := total args
    obtain ⟨b, ys⟩ := ((exact_result k x y).iff _ _).mp rel
    exact ⟨x, y, rfl, congr (congrArg Answer.mk b) ys⟩

open LocalWitness

/-- The same concrete builders used by registry dispatch. -/
def builder : Op → List RefExpr → Option Compiled
  | .conj => boolBinaryImpl .conj
  | .disj => boolBinaryImpl .disj
  | .xor => boolBinaryImpl .xor
  | .negate => boolNotImpl
  | .toField => passthroughImpl

/-- FP-relative argument slots in the plain scalar frame. -/
def refs (k : Op) := unary.take (operands k false false).length

-- Code at PC 0, inputs at addresses 10 and 11, at most two temporaries.
private def frame (c : Compiled) (cells : List Felt) : Memory := fun i =>
  some (if i < 10 then Felt.ofInt ((wordsOf c.code)[i]?.getD 0) else cells[i-10]?.getD 0)

private theorem construct {rs : List RefExpr} {xs : List Sierra.Value} {c : Compiled}
    (cells : List Felt) (run : CanRun (frame c cells) plain c.size 0 0 c.code)
    (args : evalRefs (frame c cells) plain rs = some xs := by rfl)
    (noRC : c.rcBase = none := by rfl)
    (short : decide (c.code.length ≤ 5) = true := by rfl)
    (valid : c.code.all Instr.valid = true := by rfl)
    (outside : c.branches.all (·.exit.leaves c.size) = true := by rfl) : ConstructedAt plain c rs xs := by
  have small : c.size ≤ 10 := Nat.le_trans (codeSize_le _) (Nat.mul_le_mul_left 2 (of_decide_eq_true short))
  have loaded : Loaded (frame c cells) plain.pc (wordsOf c.code) := by
    intro i hi
    have : i < 10 := by rw [wordsOf_length] at hi; exact Nat.lt_of_lt_of_le hi small
    simp [frame, plain, this, List.getElem?_eq_getElem hi]
  obtain ⟨t, n, run, exited⟩ := run ⟨Nat.zero_add _, valid, loaded, fun _ => rfl, by decide, by
    change 0 + c.size < _; omega⟩
  exact ⟨_, t, n, run, exited, fun _ pre => ⟨loaded, by decide, by decide, Exit.leaves_all outside, args,
    pre, by simp [RcHyp, noRC], fun _ => rfl⟩⟩

private theorem disjunction (x y : Felt) :
    ∃ c, boolBinaryImpl .disj unary = some c ∧ ConstructedAt plain c unary [[x], [y]] :=
  ⟨_, rfl, construct [x, y, x + y, x * y] <| .last
    [plus (tmp 0) ⟨.fp, 0⟩ (.deref ⟨.fp, 1⟩), times (tmp 1) ⟨.fp, 0⟩ (.deref ⟨.fp, 1⟩)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩⟩

private theorem difference (x y : Felt) :
    ∃ c, boolBinaryImpl .xor unary = some c ∧ ConstructedAt plain c unary [[x], [y]] :=
  ⟨_, rfl, construct [x, y, x - y] <| .last [diff (tmp 0) ⟨.fp, 0⟩ (.deref ⟨.fp, 1⟩)]
    ⟨⟨x, rfl, congrArg some (CairoPrime.sub_add x y)⟩, trivial⟩⟩

private theorem negation (x : Felt) :
    ∃ c, boolNotImpl (unary.take 1) = some c ∧ ConstructedAt plain c (unary.take 1) [[x]] :=
  ⟨_, rfl, construct [x, 0, 1] <| .last [⟨tmp 0, .imm 1, true⟩] ⟨⟨1, rfl, rfl⟩, trivial⟩⟩

/-- Concrete traces of the actual fragments. Conjunction and field embedding
are deferred expressions, with zero instructions before reading the result. -/
theorem constructed (k : Op) (x y : Bool) :
    ∃ c, builder k (refs k) = some c ∧ ConstructedAt plain c (refs k) (inputs k x y) := by
  let a := Felt.ofNat' x.toNat
  let b := Felt.ofNat' y.toNat
  cases k with
  | conj => exact ScalarWitness.field_constructed .mul (by decide) a b
  | disj => exact disjunction a b
  | xor => exact difference a b
  | negate => exact negation a
  | toField => exact ScalarWitness.passthrough_constructed a

end HairyCairoSpec.Refine.MathBoolean
