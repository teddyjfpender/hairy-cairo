import HairyCairoSpec.SourceSierra.WideOperation

/-!
# Corelib operations on symbolic values

`apply` runs one operation of the reference semantics on symbolic values. It gives the value, the
exact panic data, a fact that must be decided first, or a refusal. `apply_sound` compares it with
`Prim.eval`, so the table here cannot disagree with the specification. Bitwise operations are
refused. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Cairo

variable {w : World} {fs : List Fact}

/-! ## The table -/

/-- The felts of an array. -/
def feltTerms : List SV → Option (List Term)
  | [] => some []
  | .felt t :: vs => (feltTerms vs).map (t :: ·)
  | _ :: _ => none

theorem feltTerms_sound : ∀ {vs : List SV} {d : List Term}, feltTerms vs = some d →
    feltList (SV.dens w vs) = some (words w d)
  | [], _, e => by cases e; rfl
  | v :: vs, d, e => by
    cases v <;> simp only [feltTerms, reduceCtorEq, Option.map_eq_some_iff] at e
    obtain ⟨d, e, rfl⟩ := e
    simp only [SV.dens, SV.den, feltList, feltTerms_sound e, Option.map_some, words, List.map_cons]

/-- `Option::Some`. -/
abbrev SV.some_ (v : SV) : SV := .enm 0 v
/-- `Option::None`. -/
abbrev SV.none_ : SV := .enm 1 .unit

/-- The meaning on symbolic operands of the signature. -/
def SV.row (fs : List Fact) (hints : List Division) : Prim → List SV → SReply
  | .wide o, vs => wideRow fs hints o vs
  | .ar o t, [.int _ a, .int _ b] => checkedReply fs o t (arTerm o a b)
  | .div t, [.int _ a, .int _ b] => (equal fs b (.num 0)).pick (.panic [message "Division by 0"])
      (dividedReply fs hints t a b fun q _ => .int t q)
  | .rem t, [.int _ a, .int _ b] => (equal fs b (.num 0)).pick (.panic [message "Division by 0"])
      (dividedReply fs hints t a b fun _ r => .int t r)
  | .divRem t, [.int _ a, .int _ b] =>
      dividedReply fs hints t a b fun q r => .tup [.int t q, .int t r]
  | .neg t, [.int _ a] =>
      let no := .panic [message (t.name ++ "_neg Underflow")]
      ranged fs t (.neg a) (.value (.int t (.neg a))) no no
  | .overflowing o t, [.int _ a, .int _ b] =>
      overflowingReply fs hints t (arTerm o a b)
  | .wrapping o t, [.int _ a, .int _ b] => wrappedReply fs hints t (arTerm o a b)
  | .wideMul t, [.int _ a, .int _ b] => match t.double with
      | some w => .value (.int w (.mul a b))
      | none => .refuse "no wider type"
  | .cmp .lt _, [.int _ a, .int _ b] =>
      (sign fs (.sub (.sub b a) (.num 1))).pick (.value (.bool true)) (.value (.bool false))
  | .cmp .le _, [.int _ a, .int _ b] =>
      (sign fs (.sub b a)).pick (.value (.bool true)) (.value (.bool false))
  | .cmp .gt _, [.int _ a, .int _ b] =>
      (sign fs (.sub (.sub a b) (.num 1))).pick (.value (.bool true)) (.value (.bool false))
  | .cmp .ge _, [.int _ a, .int _ b] =>
      (sign fs (.sub a b)).pick (.value (.bool true)) (.value (.bool false))
  | .feltAr o, [.felt a, .felt b] => .value (.felt (arTerm o a b))
  | .feltDiv, [.felt a, .felt b] => quotientReply fs hints a b
  | .feltNeg, [.felt a] => .value (.felt (.sub (.num 0) a))
  | .eq _, [a, b] => match equalValues fs a b with
      | some t => t.pick (.value (.bool true)) (.value (.bool false))
      | none => .refuse "this equality"
  | .not, [.enm k _] => .value (.bool (k == 0))
  | .boolOp o, [.enm k _, .enm l _] => .value (.bool (o.eval (k == 1) (l == 1)))
  | .into _ b, [.int _ x] => .value (.int b x)
  | .tryInto _ b, [.int _ x] => ranged fs b x (.value (.some_ (.int b x))) (.value .none_)
      (.value .none_)
  | .toFelt _, [.int _ x] => .value (.felt x)
  | .boolToFelt, [.enm k _] => .value (.felt (.num (if k = 0 then 0 else 1)))
  | .ofFelt t, [.felt x] => ofFeltReply fs t x
  | .toNonZero _, [v] => match zeroTest fs v with
      | some t => t.pick (.value .none_) (.value (.some_ v))
      | none => .refuse "this test for zero"
  | .ofNonZero _, [v] => .value v
  | .expect _, [.enm 0 v, .felt _] => .value v
  | .expect _, [.enm _ _, .felt e] => .panic [e]
  | .unwrapOr _, [.enm 0 v, _] => .value v
  | .unwrapOr _, [.enm _ _, d] => .value d
  | .assert, [.enm k _, .felt e] => if k = 0 then .panic [e] else .value .unit
  | .variant _ k, [v] => .value (.enm k v)
  | .proj _ k, [.tup vs] => match vs[k]? with | some v => .value v | none => .refuse "no such field"
  | .desnap _, [v] => .value v
  | .array _ _, vs => .value (.arr vs)
  | .append _, [v, .arr vs] => .value (.arr (vs ++ [v]))
  | .panic, [.arr vs] => match feltTerms vs with | some d => .panic d | none => .refuse "panic data"
  | _, _ => .refuse "this operation"

/-- One operation. The operands must have the types of the signature. -/
def SV.apply (fs : List Fact) (hints : List Division) (p : Prim) (vs : List SV) : SReply :=
  match p.sig with
  | some (ts, _) => if SV.hasAll fs ts vs then SV.row fs hints p vs else .refuse "operand types"
  | none => .refuse "no signature"

theorem bool_den (b : Bool) : (SV.bool b).den w = .bool b := rfl

/-- Computes one row of both tables. -/
local macro "one_row" : tactic => `(tactic| (unfold SV.row Prim.row; dsimp only [SV.dens, SV.den]))

/-- The rows agree with the specification. The proof has one short case for each operation. -/
theorem SV.row_of (h : Holds w fs) (hints : List Division) (p : Prim) (vs : List SV) {ts : List Ty}
    {out : Ty} (s : p.sig = some (ts, out)) (typed : Ty.hasAll ts (SV.dens w vs) = true) :
    (SV.row fs hints p vs).Of w (p.row (SV.dens w vs)) := by
  cases p
  case wide o => exact wideRow_of h hints o vs s typed
  case array => rfl
  all_goals
    signature s
    replace typed := SV.forms_of typed
    operand_forms typed
  case ar o t a _ b _ =>
    have := checkedReply_of h o t (arTerm o a b); rwa [arTerm_eval] at this
  case div | rem =>
    one_row
    refine Test.pick_of (equal_sound h _ _) (fun e => ?_) fun e => ?_ <;>
      simp only [Term.eval] at e
    · simp only [SReply.Of, message_eval, dividedChecked, e, ite_true]
    · simp only [dividedChecked, e, ite_false]
      exact dividedReply_of h fun _ _ => rfl
  case divRem => one_row; exact dividedReply_of h fun _ _ => rfl
  case neg =>
    one_row
    refine ranged_or h (fun q => ?_) fun q => ?_ <;> simp only [Term.eval] at q
    · simp only [SReply.Of, checked, q, ite_true, den, Term.eval]
    · simp only [SReply.Of, checked, q, message_eval]; rfl
  case overflowing o t _ a _ b _ =>
    have := overflowingReply_of h (hints := hints) (t := t) (r := arTerm o a b)
    rwa [arTerm_eval] at this
  case wrapping o t _ a _ b _ =>
    have := wrappedReply_of h (hints := hints) (t := t) (r := arTerm o a b)
    rwa [arTerm_eval] at this
  case wideMul d _ _ _ _ => one_row; simp only [d, SReply.Of, den, Term.eval]
  case cmp c _ _ _ _ _ =>
    cases c <;> one_row <;> refine Test.pick_of (sign_sound h _) (fun e => ?_) fun e => ?_ <;>
      simp only [Term.eval] at e <;>
      simp only [SReply.Of, bool_den, Cmp.eval, Reply.value.injEq] <;>
      congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  case feltAr => one_row; simp only [SReply.Of, den, arTerm_felt]
  case feltDiv a b => exact quotientReply_of h hints a b
  case feltNeg => one_row; simp only [SReply.Of, den, Term.eval, ofInt_sub]; rfl
  case eq =>
    one_row
    split
    · next e =>
      refine Test.pick_of (equalValues_sound h e) (fun e => ?_) fun e => ?_ <;>
        simp only [SReply.Of, bool_den, e, decide_true, decide_false]
    · trivial
  case tryInto =>
    one_row
    refine ranged_or h (fun q => ?_) fun q => ?_
    · simp only [SReply.Of, q, ite_true, den]
    · simp only [SReply.Of, q, Bool.false_eq_true, ite_false]; rfl
  case boolToFelt => one_row; simp only [SReply.Of, den, Term.eval]; split <;> rfl
  case ofFelt t x => exact ofFeltReply_of h t x
  case toNonZero =>
    one_row
    split
    · next e =>
      refine Test.pick_of (zeroTest_sound h e) (fun e => ?_) fun e => ?_ <;>
        simp only [SReply.Of, e] <;> rfl
    · trivial
  case expect k _ _ | unwrapOr k _ _ _ => cases k <;> rfl
  case assert => one_row; split <;> rfl
  case proj =>
    one_row
    split
    · next e => simp only [SV.dens_get e]; rfl
    · trivial
  case append => one_row; simp only [SReply.Of, den, dens_eq, List.map_append, List.map_cons, List.map_nil]
  case panic =>
    one_row
    split
    · next e => simp only [feltTerms_sound e]; rfl
    · trivial
  all_goals first | rfl | trivial

theorem SV.apply_of (h : Holds w fs) (hints : List Division) (p : Prim) (vs : List SV) :
    (SV.apply fs hints p vs).Of w (p.eval (SV.dens w vs)) := by
  unfold SV.apply Prim.eval
  cases e : p.sig with
  | none => trivial
  | some s =>
    simp only
    split
    · next q => rw [SV.hasAll_sound h q]; exact SV.row_of h hints p vs e (SV.hasAll_sound h q)
    · trivial

/-! ## Controls -/

private def x : Term := .var 0
private def y : Term := .var 1
private def word : List Fact :=
  [.nonneg x, .nonneg (.sub (.num (2 ^ 32 - 1)) x), .nonneg y, .nonneg (.sub (.num (2 ^ 32 - 1)) y)]

/-- A difference is open. With the comparison it is a value, and against it exactly a panic. -/
example : (SV.apply word [] (.ar .sub u32) [.int u32 x, .int u32 y] matches .ask _) = true ∧
    (SV.apply (.nonneg (.sub x y) :: word) [] (.ar .sub u32) [.int u32 x, .int u32 y] matches
      .value (.int _ _)) = true ∧
    (SV.apply (.nonneg (.sub (.sub y x) (.num 1)) :: word) [] (.ar .sub u32)
      [.int u32 x, .int u32 y] matches .panic [_]) = true := by decide +kernel

private def i8 : IntTy := ⟨true, .w8⟩
private def byte : List Fact :=
  [.nonneg (.add x (.num 128)), .nonneg (.sub (.num (-1)) x), .nonneg y,
    .nonneg (.sub (.num 1) y), .nonneg (.sub (.neg x) (.add (.mul (.var 2) (.num 2)) y)),
    .nonneg (.sub (.add (.mul (.var 2) (.num 2)) y) (.neg x))]

/-- Division rounds to zero: Sierra divides `-x` by 2, and the quotient of `x` is the negative one.
The rounded-down quotient of a constant is refused. Negation of the least value is open. -/
example : (SV.apply byte [⟨.num 2, .var 2, y, .neg x⟩] (.div i8)
      [.int i8 x, .int i8 (.num 2)] matches .value (.int _ (.neg (.var 2)))) = true ∧
    divides [] (.num (-7)) (.num 2) (.num (-3), .num (-1)) = true ∧
    divides [] (.num (-7)) (.num 2) (.num (-4), .num 1) = false ∧
    (SV.apply [] [] (.div i8) [.int i8 (.num (-128)), .int i8 (.num (-1))] matches
      .panic _) = true ∧
    (SV.apply byte [] (.neg i8) [.int i8 x] matches .ask _) = true := by decide +kernel

/-- `9 / 4` is the variable that Sierra computed if it divides too, and the number 2 if it does not. -/
example : (findDivision [.nonneg y, .nonneg (.sub (.num 3) y),
        .nonneg (.sub (.num 9) (.add (.mul (.var 2) (.num 4)) y)),
        .nonneg (.sub (.add (.mul (.var 2) (.num 4)) y) (.num 9))] [⟨.num 4, .var 2, y, .num 9⟩]
      (.num 9) (.num 4) matches some (.var 2, _)) = true ∧
    (findDivision [] [] (.num 9) (.num 4) matches some (.num 2, .num 1)) = true := by decide +kernel

/-- A felt gives an integer only with a fact that names it. A fact about another range is refused.
-/
example : (SV.apply [.same (.sub x y), .nonneg y, .nonneg (.sub (.num 255) y)] [] (.ofFelt u32)
      [.felt x] matches .value (.enm 0 (.int _ (.var 1)))) = true ∧
    (SV.apply [.same (.sub x y), .nonneg y] [] (.ofFelt u32) [.felt x] matches .refuse _) = true ∧
    (SV.apply [.same (.sub x y), .nonneg y, .nonneg (.sub (.num 255) y)] [] (.ofFelt i8)
      [.felt x] matches .ask _) = true := by decide +kernel

/-- A quotient without a hint is refused, and so is an operand of the wrong type. -/
example : (SV.apply word [] (.div u32) [.int u32 x, .int u32 (.num 7)] matches .refuse _) = true ∧
    (SV.apply word [] (.ar .add u32) [.int u32 x, .felt y] matches .refuse _) = true := by
  decide +kernel

end HairyCairoSpec.SourceSierra
