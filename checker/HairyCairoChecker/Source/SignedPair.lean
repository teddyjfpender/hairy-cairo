import HairyCairoChecker.Source.SymbolicTrace
import HairyCairoSpec.Source.SignedOps
import HairyCairoSpec.Refine.Libfuncs.Overflow

/-! # One symbolic checker for all five signed comparison entries

A shape records only comparison trichotomy and the side of each overflow.
The verifier checks the actual decoded program for the finite shape list.
The integer laws assign a shape and prove all range, equality and branch
facts for every input. Neither hints nor a sample valuation prove a run.
-/

namespace HairyCairoChecker.Source.SignedPair

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoSpec.Source.SignedOps HairyCairoSpec.Math.Signed
open SymbolicTrace V1

/-- The three choices determining every possible branch in a signed pair. -/
structure Shape where
  /-- Operand ordering. -/
  cmp : Ordering
  /-- Overflow direction of addition. -/
  add : Ordering
  /-- Overflow direction of subtraction. -/
  sub : Ordering
  deriving DecidableEq, Repr

/-- All branches are checked, including shapes that some widths may not need. -/
def shapes : List Shape :=
  let os := [Ordering.lt,.eq,.gt]
  os.flatMap fun c => os.flatMap fun a => os.map fun b => ⟨c,a,b⟩

theorem covered (s : Shape) : s ∈ shapes := by
  rcases s with ⟨c,a,b⟩
  cases c <;> cases a <;> cases b <;> decide

variable {w : Width}

/-- The complete control decision, computed on unencoded integers. -/
def select (u : Pair w) : Shape :=
  ⟨if u.a < u.b then .lt else if u.a = u.b then .eq else .gt,
    (u.wrap false).1,(u.wrap true).1⟩

/-- Legal words enter as two independently valued symbols. -/
def valuation (u : Pair w) : Valuation := fun i => if i = 0 then Felt.ofInt u.a else Felt.ofInt u.b

/-- The two ordinary comparison operands. -/
def left : Term := .atom 0
/-- Right comparison operand. -/
def right : Term := .atom 1
/-- Integer constant embedded in the Cairo field. -/
def num (n : Nat) : Term := .lit (Felt.ofInt n)
/-- Difference or sum before modular wrapping. -/
def op (sub : Bool) : Term := if sub then .minus left right else left.add right

/-- The user result of the selected overflow alternative. -/
def wrapped (w : Width) (side : Ordering) (z : Term) : Term :=
  match side with
  | .lt => z.add (num (2*w.half))
  | .gt => .minus z (num (2*w.half))
  | .eq => z

/-- Concrete builtin columns required by an overflow alternative. -/
def overColumns (w : Width) (side : Ordering) (z : Term) : List Term :=
  match side with
  | .lt => [z.add (num (2^128 + w.half))]
  | .gt => [.minus z (num w.half)]
  | .eq => [z.add (num w.half)] ++
    if w = .i128 then [] else [z.add (num (2^128 - w.half))]

/-- Six expression slots and the overflow flag. -/
def over (w : Width) (side : Ordering) (z : Term) (rc : Nat) : List Term :=
  let a := match side with
    | .lt => [num 0,num 0,z.add (num (2^128+w.half))]
    | .gt => [num 0,num 1,.minus z (num w.half)]
    | .eq => [num 1,z.add (num w.half),if w = .i128 then num 0 else z.add (num (2^128-w.half))]
  [z] ++ a ++ [num (rc + advance w side),wrapped w side z,if side = .eq then num 0 else num 1]

/-- The unsigned range column for the selected signed comparison. -/
def diffColumn (x y : Term) (less : Bool) : Term :=
  let d := Term.minus x y
  if less then d.add (num (2^128)) else d

/-- The comparison flag, raw difference, correction slot, next pointer and weight. -/
def diff (x y : Term) (less : Bool) (rc : Nat) (weight : Term) : List Term :=
  [if less then num 0 else num 1,.minus x y,
    if less then diffColumn x y less else num 0,num (rc+1),weight]

/-- The obligations consumed by RC reads and equality tests. -/
def facts (w : Width) (s : Shape) : List Fact :=
  [if s.cmp = .eq then Fact.same (op true) (.lit 0) else .nonzero (op true),
    .small (diffColumn left right (s.cmp == .lt))] ++
    (if w = .i128 then [.small (diffColumn right left (s.cmp == .gt))] else []) ++
    (overColumns w s.add (op false)).map Fact.small ++
    (overColumns w s.sub (op true)).map Fact.small

/-- The unmodified reference and native entries differ in their low-overflow joins. -/
def offset (native : Bool) : Width → Nat
  | .i8 | .i128 => 0
  | .i16 => if native then 139 else 135
  | .i32 => if native then 280 else 272
  | .i64 => if native then 421 else 409

/-- Number of signed machine words in the complete program. -/
def codeSize (native : Bool) (w : Width) : Nat :=
  if w = .i128 then (if native then 253 else 249) else (if native then 850 else 834)

/-- Base address of the checked range region in the standalone entry. -/
def cursor (native : Bool) (w : Width) : Nat :=
  codeSize native w + 6 + if w = .i128 then 38 else if w.wide then 31 else 29

/-- Pointer change including every difference and overflow. -/
def used (w : Width) (s : Shape) : Nat :=
  (if w = .i128 then 2 else 1) + advance w s.add + advance w s.sub

/-- Each of the three-way overflow branches followed by its weighted test. -/
def overSteps (w : Width) : Ordering → Nat
  | .lt => 10 + 2
  | .gt => 9 + 2
  | .eq => (if w = .i128 then 9 else 10) + 3

/-- Exact number of active instructions before RET. -/
def steps (w : Width) (s : Shape) : Nat :=
  overSteps w s.add + overSteps w s.sub +
  if w = .i128 then 22 + 8 else 11 + if w.wide then 8 else 6

private def lt (s : Shape) : Term := if s.cmp = .lt then num 1 else num 0
private def le (s : Shape) : Term := if s.cmp = .gt then num 0 else num 10
private def eq (w : Width) (s : Shape) : Term :=
  if s.cmp = .eq then (if w = .i128 then num 100 else num 1) else num 0
private def ne (s : Shape) : Term := if s.cmp = .eq then num 0 else num 1000
private def o1 (w : Width) (s : Shape) : Term :=
  if s.add = .eq then num 0 else if w = .i128 then num 10000 else num 1
private def o2 (w : Width) (s : Shape) : Term :=
  if s.sub = .eq then num 0 else if w = .i128 then num 20000 else num 2

private def full (s : Shape) (rc : Nat) : List Term :=
  let a := (lt s).add (le s)
  let b := a.add (eq .i128 s)
  let c := b.add (ne s)
  let d := (o1 .i128 s).add (o2 .i128 s)
  let e := c.add d
  let f := e.add (wrapped .i128 s.add (op false))
  [a,b,c,d,e,f,num (rc+used .i128 s),f.add (wrapped .i128 s.sub (op true))]

private def small (w : Width) (s : Shape) (rc : Nat) : List Term :=
  let a := (wrapped w s.add (op false)).add (wrapped w s.sub (op true))
  let b := a.add (lt s)
  let c := b.add (eq w s)
  let d := (o1 w s).add (o2 w s)
  let z := Term.times left right
  [a,b,c] ++ (if w.wide then [z,c.add z] else []) ++
    [d,num (rc+used w s),(if w.wide then c.add z else c).add d]

/-- Symbolic expression denoting the exact stack output, independent of placement. -/
def output (w : Width) (s : Shape) : Term :=
  let a := wrapped w s.add (op false)
  let b := wrapped w s.sub (op true)
  let o := (o1 w s).add (o2 w s)
  if w = .i128 then
    ((((((lt s).add (le s)).add (eq w s)).add (ne s)).add o).add a).add b
  else
    let c := ((a.add b).add (lt s)).add (eq w s)
    (if w.wide then c.add (.times left right) else c).add o

/-- Full allocation, preserving each intermediate value, branch and pointer. -/
def frame (w : Width) (s : Shape) (rc : Nat) : List Term :=
  let diff1 := fun r => diff left right (s.cmp == .lt) r (lt s)
  let diff2 := diff right left (s.cmp == .gt) (rc+1) (le s)
  let pair := fun r => over w s.add (op false) r ++ over w s.sub (op true) (r+advance w s.add)
  let equal := [op true,eq w s]
  let weights := [o1 w s,o2 w s]
  if w = .i128 then
    diff1 rc ++ diff2 ++ equal ++ [op true,ne s] ++ pair (rc+2) ++ weights ++ full s rc
  else
    pair rc ++ diff1 (rc+advance w s.add+advance w s.sub) ++ equal ++ weights ++ small w s rc

/-- Columns laid out in physical consumption order. -/
def columns (w : Width) (s : Shape) : List Term :=
  let o := overColumns w s.add (op false) ++ overColumns w s.sub (op true)
  let d := diffColumn left right (s.cmp == .lt)
  if w = .i128 then [d,diffColumn right left (s.cmp == .gt)] ++ o else o ++ [d]

/-- Complete machine template at one of the two placements of this entry. -/
def plan (native : Bool) (w : Width) (s : Shape) : Plan :=
  let rc := cursor native w
  ⟨[[num rc],[left],[right]],[[num (rc + used w s)],[output w s]],frame w s rc,
    columns w s,facts w s,offset native w,steps w s⟩

open HairyCairoSpec.Sierra (asInt asInt_mul asInt_ofInt)

private theorem bounded {n : Int} (h : 0 ≤ n ∧ n < 2^128) :
    (Felt.ofInt n).val < 2^128 := by
  rw [Felt.val_ofInt_of_nonneg h.1 (by rw [PRIME_eq]; omega)]
  omega

private theorem operation (u : Pair w) (sub : Bool) :
    (op sub).eval (valuation u) = Felt.ofInt (arithmetic sub u.a u.b) := by
  cases sub
  · exact encode_add _ _
  · exact encode_sub _ _

private theorem range_signed {n : Int} (h : InRange w.half n) :
    asInt (Felt.ofInt n) = n := by
  have := w.bounds
  unfold InRange at h
  exact asInt_ofInt (by omega) (by omega)

private theorem valid_cons (x : Fact) (xs : List Fact) (e : Valuation) :
    Valid (x::xs) e ↔ x.Holds e ∧ Valid xs e := by
  simp [Valid]

private theorem valid_nil (e : Valuation) : Valid [] e := by simp [Valid]

private theorem valid_append (xs ys : List Fact) (e : Valuation) :
    Valid (xs ++ ys) e ↔ Valid xs e ∧ Valid ys e := by
  simp [Valid,or_imp,forall_and]

private theorem wrapping (u : Pair w) (sub : Bool) :
    Valid ((overColumns w (u.wrap sub).1 (op sub)).map Fact.small) (valuation u) ∧
    (wrapped w (u.wrap sub).1 (op sub)).eval (valuation u) = Felt.ofInt (u.wrap sub).2 := by
  have size := w.bounds
  have ha := u.left
  have hb := u.right
  unfold InRange at ha hb
  have lim : -(2 * (w.half : Int)) ≤ arithmetic sub u.a u.b ∧
      arithmetic sub u.a u.b < 2 * w.half := by
    unfold arithmetic
    split <;> omega
  simp only [Pair.wrap,overflowing_eq sub u.left u.right]
  split
  · simp only [overColumns,List.map_cons,List.map_nil,valid_cons,valid_nil,Fact.Holds,
      wrapped,Term.eval_add,num,Term.eval,operation,encode_add,and_true]
    exact ⟨bounded (by omega),congrArg Felt.ofInt (by omega)⟩
  · split
    · simp only [overColumns,List.map_cons,List.map_nil,valid_cons,valid_nil,Fact.Holds,
        wrapped,num,Term.eval,operation,encode_sub,and_true]
      exact ⟨bounded (by omega),congrArg Felt.ofInt (by omega)⟩
    · refine ⟨?_,operation u sub⟩
      simp only [overColumns]
      split <;> simp only [List.append_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        valid_cons,valid_nil,Fact.Holds,Term.eval_add,num,Term.eval,operation,encode_add,and_true]
      · exact bounded (by omega)
      · exact ⟨bounded (by omega),bounded (by omega)⟩

private theorem diff_ok {x y : Term} {e : Valuation} {a b : Int}
    (hx : x.eval e = Felt.ofInt a) (hy : y.eval e = Felt.ofInt b)
    (ha : InRange w.half a) (hb : InRange w.half b) :
    ((diffColumn x y (decide (a < b))).eval e).val < 2^128 := by
  have := w.bounds
  unfold InRange at ha hb
  unfold diffColumn
  split <;> simp only [Term.eval_add,num,Term.eval,hx,hy,encode_sub,encode_add] <;>
    apply bounded <;> simp_all only [decide_eq_true_eq] <;> omega

private theorem ordering (u : Pair w) :
    ((select u).cmp = .lt ↔ u.a < u.b) ∧ ((select u).cmp = .eq ↔ u.a = u.b) ∧
      ((select u).cmp = .gt ↔ u.b < u.a) := by
  unfold select
  split <;> first | (split <;> simp <;> omega) | (simp <;> omega)

private theorem zero_iff (u : Pair w) :
    (op true).eval (valuation u) = 0 ↔ u.a = u.b := by
  have ha := u.left
  have hb := u.right
  have := w.bounds
  unfold InRange at ha hb
  rw [operation]
  change Felt.ofInt (u.a-u.b) = 0 ↔ _
  constructor
  · intro eq
    have h := congrArg asInt eq
    rw [asInt_ofInt (by omega) (by omega),show asInt 0 = 0 by rfl] at h
    omega
  · intro eq
    rw [eq,Int.sub_self]
    rfl

/-- Every side condition consumed by the decoded path holds at the selected
shape. This includes both signs of both overflows and every equality test. -/
theorem valid (u : Pair w) : Valid (facts w (select u)) (valuation u) := by
  obtain ⟨less,equal,more⟩ := ordering u
  simp only [facts,valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,(wrapping u false).1⟩,(wrapping u true).1⟩
  · split
    · exact (zero_iff u).mpr (equal.mp ‹_›)
    · rename_i h
      exact fun e => h (equal.mpr ((zero_iff u).mp e))
  · have dec : ((select u).cmp == .lt) = decide (u.a < u.b) := by
      apply Bool.eq_iff_iff.mpr; simp [less]
    rw [dec]
    exact diff_ok rfl rfl u.left u.right
  · split
    · have dec : ((select u).cmp == .gt) = decide (u.b < u.a) := by
        apply Bool.eq_iff_iff.mpr; simp [more]
      rw [dec,valid_cons]
      exact ⟨diff_ok rfl rfl u.right u.left,valid_nil _⟩
    · exact valid_nil _

private theorem mul (u : Pair w) :
    (Term.times left right).eval (valuation u) = Felt.ofInt (product u.a u.b) := by
  change Felt.ofInt u.a * Felt.ofInt u.b = _
  rw [asInt_mul,range_signed u.left,range_signed u.right]
  rfl

private theorem weights (u : Pair w) :
    (lt (select u)).eval (valuation u) = (if u.a < u.b then 1 else 0) ∧
    (le (select u)).eval (valuation u) = (if u.a ≤ u.b then 10 else 0) ∧
    (eq w (select u)).eval (valuation u) =
      (if u.a = u.b then (if w = .i128 then 100 else 1) else 0) ∧
    (ne (select u)).eval (valuation u) = (if u.a ≠ u.b then 1000 else 0) ∧
    (o1 w (select u)).eval (valuation u) =
      (if (u.wrap false).1 ≠ .eq then (if w = .i128 then 10000 else 1) else 0) ∧
    (o2 w (select u)).eval (valuation u) =
      (if (u.wrap true).1 ≠ .eq then (if w = .i128 then 20000 else 2) else 0) := by
  obtain ⟨less,equal,more⟩ := ordering u
  have add : (select u).add = (u.wrap false).1 := rfl
  have sub : (select u).sub = (u.wrap true).1 := rfl
  simp only [lt,le,eq,ne,o1,o2,less,equal,more,add,sub,ne_eq,ite_not,← Int.not_le]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals repeat' split
  all_goals first | rfl | contradiction | omega

/-- The encoded result equals the independent integer operation and source
weighting, including full-width comparison and the optional wide product. -/
theorem score (u : Pair w) :
    (output w (select u)).eval (valuation u) = u.score := by
  obtain ⟨a,b,c,d,e,f⟩ := weights u
  have s : (wrapped w (select u).add (op false)).eval (valuation u) =
      Felt.ofInt (u.wrap false).2 := (wrapping u false).2
  have t : (wrapped w (select u).sub (op true)).eval (valuation u) =
      Felt.ofInt (u.wrap true).2 := (wrapping u true).2
  unfold output Pair.score
  by_cases full : w = .i128
  · subst w
    simp only [ite_true,Term.eval_add,a,b,c,d,e,f,s,t]
  · by_cases wide : w.wide <;>
      simp [full,wide,Term.eval_add,a,c,e,f,s,t,mul]

open HairyCairoSpec.Refine.TypedFlow (scalar)

/-- Exact semantic input domains determined by the source width. -/
def domains (w : Width) := [scalar .rc,scalar (.signed w.bits),scalar (.signed w.bits)]

/-- The canonical ABI embeds signed operands in the field, never as unsigned limbs. -/
def args (native : Bool) (u : Pair w) : List Sierra.Value :=
  [[Felt.ofNat' (cursor native w)],[Felt.ofInt u.a],[Felt.ofInt u.b]]

/-- The visible source value together with the exact consumed range pointer. -/
def result (native : Bool) (u : Pair w) : List Sierra.Value :=
  [[Felt.ofNat' (cursor native w + u.used)],[u.score]]

/-- One concretization, with depth and branch decisions determined by the legal input. -/
def image (native : Bool) (c : V1.Casm) (u : Pair w) : Array Felt :=
  ((plan native w (select u)).image c).render (valuation u)

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}
  {f : SFunc} {native : Bool}

/-- Discharge the actual semantic precondition for arbitrary signed operands. -/
theorem admissible (sig : Automatic.inputDomains p f = some (domains w))
    (nat : Bool) (u : Pair w) : Automatic.Admissible p f (args nat u) := by
  have width : w.bits ≤ 128 := by cases w <;> decide
  have ok := HairyCairoSpec.Refine.TypedFlow.signed_iff width
  exact ⟨_,sig,.cons (.cons trivial .nil)
    (.cons (.cons ((ok _).mpr ⟨u.a,u.left.1,u.left.2,rfl⟩) .nil)
      (.cons (.cons ((ok _).mpr ⟨u.b,u.right.1,u.right.2,rfl⟩) .nil) .nil))⟩

/-- One witness per control shape, with an exact signed-domain entry. -/
structure Bound (nat : Bool) (width : Width) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : Report) (f : SFunc) : Prop where
  /-- Full artifact size fixes the physical pointer origin. -/
  size : c.bytecode.size = codeSize nat width
  /-- Any other integer width or encoding is rejected. -/
  inputs : Automatic.inputDomains p f = some (domains width)
  /-- Pointer followed by the field score. -/
  outputs : Automatic.outputDomains p f = some [scalar .rc,scalar .field]
  /-- Complete symbolic validation, with every shape represented. -/
  all : ∀ s ∈ shapes, Checked (plan nat width s) p c cert md r f

/-- The finite checker supplies a proof on the entire signed input domain. -/
def verify (nat : Bool) (width : Width) (fn : SFunc) (accepted : Automatic.check p c cert md = .ok r) :
    Except String (PLift (Bound nat width p c cert md r fn)) := do
  let ⟨size⟩ ← ProgramProof.verify (c.bytecode.size = codeSize nat width) "signed code size"
  let ⟨ins⟩ ← ProgramProof.verify (Automatic.inputDomains p fn = some (domains width))
    "signed argument type"
  let ⟨outs⟩ ← ProgramProof.verify (Automatic.outputDomains p fn = some [scalar .rc,scalar .field])
    "signed result type"
  let ⟨all⟩ ← ProgramProof.each (fun s => Checked (plan nat width s) p c cert md r fn)
    (fun s => SymbolicTrace.verify (plan nat width s) fn accepted) shapes
  return ⟨size,ins,outs,all⟩

/-- Every permitted input, including signed endpoints, gives the independent
source result and a decoded execution through the outer return. -/
theorem Bound.run (b : Bound native w p c cert md r f) (u : Pair w) :
    ∃ t, Automatic.Execution p c cert md f (args native u) (image native c u)
      (steps w (select u)) (result native u) r (offset native w) t := by
  have ha : values (valuation u) (plan native w (select u)).args = args native u := by
    simp [plan,values,args,left,right,num,Term.eval,valuation,Felt.ofInt_natCast]
  have hv : values (valuation u) (plan native w (select u)).result = result native u := by
    have consumption : used w (select u) = u.used := rfl
    simp [plan,values,result,num,Term.eval,consumption,score]
    rw [← Int.natCast_add,Felt.ofInt_natCast]
  have checked := (b.all _ (covered (select u))).run (valuation u) (valid u)
  rw [ha,hv] at checked
  exact checked (admissible b.inputs native u)

end HairyCairoChecker.Source.SignedPair
