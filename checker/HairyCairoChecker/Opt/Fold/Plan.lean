import HairyCairoChecker.Opt.Fold.Ledger
import HairyCairoChecker.Opt.Fold.Lift
import HairyCairoChecker.Opt.Fold.Sort
import HairyCairoChecker.Opt.Fold.SecondOrder
import HairyCairoSpec.Opt.Sort
import HairyCairoSpec.Opt.Recurrence
import HairyCairoSpec.Opt.WideFold

/-! # Admission conditions for the guarded fold rules

Each rule consumes the full transition, initialization, projection, and
list of arithmetic obligations. Matching only the final expression would
allow a discarded operation to panic before returning that value. -/

namespace HairyCairoChecker.Opt.Fold

open Lean (Json toJson)

/-- A leaf of the transition available at the entry of main. -/
inductive Input where
  /-- ABI index. -/
  | param (i : Nat)
  /-- Nonnegative integer. -/
  | constant (n : Nat)
  deriving Repr

private def input (l : Loop) (w : Nat) (v : E) : Except String Input := do
  match v with
  | .lit n =>
    unless n < 2^w do throw "constant does not fit"
    return .constant n
  | .arg i =>
    let some bits := l.inputs[i-1]? | throw "missing parameter"
    unless i > 0 && bits ≤ w do throw "parameter too wide"
    return .param i
  | _ => throw "coefficient is not a constant or parameter"

/-- Sum of scaled squares, paired division sums, or a modular transition. -/
inductive Rule where
  /-- Replace a pure binary call tree with a rolling pair of field elements. -/
  | secondOrder (d : SecondOrder.Coefficients)
  /-- Dense transfers into a private dictionary, with a visible gas refund. -/
  | ledger (rounds funds rate fee : Nat)
  /-- Replace a nonempty repeated adjacent sweep, preserving order and multiplicity. -/
  | merge (sweepEntry : Nat) (scalar : String)
  /-- Sum of checked products with two-limb accumulation. -/
  | wide (low high factor : Nat)
  /-- Checked quadratic sum. -/
  | square (step base : Input) (bias scale : Nat)
  /-- Paired sums of quotients and remainders. -/
  | division (step base : Input) (modulus : Nat)
  /-- Repeated affine map modulo a constant. -/
  | recurrence (seed : Input) (a b modulus : Nat)
  deriving Repr

/-- Everything a lowering needs to construct the guarded main entry. -/
structure Plan where
  /-- Function name. -/
  name : String
  /-- Entry in the Sierra program. -/
  entry : Nat
  /-- Number of parameters including range check. -/
  params : Nat
  /-- ABI index of the iteration count or the upper array cursor. -/
  count : Nat
  /-- Admitted operation and its parameters. -/
  rule : Rule
  deriving Repr

private def exact (got expected : List Bound) : Except String Unit := do
  unless got == expected do throw "unmatched arithmetic check"

private def linear (l : Loop) (w : Nat) (x : E) : Except String (Input × Input × E × E) := do
  let .add prod base := x | throw "expected linear expression"
  let .mul step .idx := prod | throw "expected index multiple"
  return (← input l w step, ← input l w base, step, base)

private def square (l : Loop) (k : Nat) (term : E) : Except String Rule := do
  let .mul t (.lit scale) := term | throw "expected scaled term"
  let .add sq (.lit bias) := t | throw "expected biased term"
  let .mul x y := sq | throw "expected square"
  unless x == y && bias < 2^32 && 0 < scale && scale < 2^64 do throw "invalid square or bounds"
  let (step,base,a,_) ← linear l 64 x
  unless l.initial == [.lit 0] && l.empty.isNone && l.pre.isEmpty do throw "nonzero initial sum"
  exact l.checks [(128,.add (.slot k) term), (128,term), (64,t), (64,sq), (64,x), (64,.mul a .idx)]
  return .square step base bias scale

private def division (l : Loop) (i j : Nat) (x : E) (m : Nat) : Except String Rule := do
  let (step,base,a,b) ← linear l 32 x
  unless 0 < m && m < 2^32 do throw "invalid modulus"
  let checks := fun index => [(32,E.add (.mul a index) b), (32,.mul a index)]
  exact l.checks ([(32,.add (.slot j) (.rem x m)), (32,.add (.slot i) (.quo x m))] ++ checks .idx)
  match l.empty with
  | none =>
    unless l.initial == [.lit 0,.lit 0] && l.pre.isEmpty do throw "initial sums differ"
  | some zs =>
    let x₀ := E.add (.mul a (.lit 0)) b
    unless zs == [.lit 0,.lit 0] && l.initial == [.quo x₀ m,.rem x₀ m] do
      throw "peeled division differs"
    exact l.pre (checks (.lit 0))
  return .division step base m

private def recurrence (l : Loop) (k : Nat) (x : E) (m : Nat) : Except String Rule := do
  let .add (.mul (.slot i) (.lit a)) (.lit b) := x | throw "expected affine map"
  unless k == i && 1 < m && m < 2^32 && a < 2^32 && a*(m-1)+b < 2^32 do
    throw "unproved modular bound"
  exact l.checks [(32,x), (32,.mul (.slot k) (.lit a))]
  unless l.pre.isEmpty do throw "unexpected modular initialization checks"
  let [seed] := l.empty.getD l.initial | throw "missing seed"
  if l.empty.isSome then
    let .lit s := seed | throw "nonconstant peeled seed"
    unless s < m && l.initial == [.lit ((s*a+b)%m)] do throw "peeled transition differs"
  return .recurrence (← input l 32 seed) a b m

private def recognize (l : Loop) : Except String Rule := do
  let some bits := l.inputs[l.count-1]? | throw "missing count"
  match l.slots, l.next with
  | [i], [.add (.slot j) t] =>
    unless i == j && bits ≤ 64 do throw "square range or accumulator"
    square l i t
  | [i,j], [.add (.slot a) (.quo x m), .add (.slot b) (.rem y d)] =>
    unless i == a && j == b && x == y && m == d && bits ≤ 32 do throw "division range or operands"
    division l i j x m
  | [i], [.rem x m] =>
    unless bits ≤ 32 do throw "modular range too large"
    recurrence l i x m
  | _, _ => throw "no supported transition"

private def numeric (s : Json) : Except String Plan := do
  match lift s with
  | .ok l => return ⟨l.name, l.entry, l.inputs.length + 1, l.count, ← recognize l⟩
  | .error reason =>
    match liftWide s with
    | .ok l => return ⟨l.name, l.entry, l.params, l.count, .wide l.low l.high l.factor⟩
    | .error other => throw s!"{reason} / {other}"

/-- Attempt numeric, array, dictionary and pure recursive algorithms. -/
def plan (s : Json) : Except String Plan := do
  match numeric s with
  | .ok p => return p
  | .error reason =>
    match Sort.recognize s with
    | .ok (name,entry,inner,scalar) => return ⟨name,entry,3,2,.merge inner scalar⟩
    | .error other =>
      match Ledger.recognize s with
      | .ok l => return ⟨l.name,l.entry,6,l.keys,.ledger l.rounds l.funds l.rate l.fee⟩
      | .error last =>
        match SecondOrder.recognize s with
        | .ok (name,entry,d) => return ⟨name,entry,1,0,.secondOrder d⟩
        | .error term => throw s!"{reason} / {other} / {last} / {term}"

private def field : Input → Json
  | .param i => Json.mkObj [("param",toJson i)]
  | .constant n => Json.mkObj [("constant",toJson n)]

/-- Canonical certificate. The proposal is checked by re-derivation. -/
def Plan.json (p : Plan) : Json :=
  let rule := match p.rule with
    -- Canonical decimal strings survive JSON implementations limited to 64-bit numbers.
    | .secondOrder d => [("kind",Json.str "second_order"), ("first",Json.str (toString d.first.val)),
                         ("second",Json.str (toString d.second.val)), ("recent",Json.str (toString d.a.val)),
                         ("older",Json.str (toString d.b.val)), ("bias",Json.str (toString d.c.val))]
    | .ledger t s a b => [("kind",Json.str "ledger"),("rounds",toJson t),("funds",toJson s),
                          ("rate",toJson a),("fee",toJson b)]
    | .merge inner scalar => [("kind",Json.str "merge"), ("sweep_entry",toJson inner),
                               ("element",Json.str scalar)]
    | .wide a b c => [("kind",Json.str "wide"), ("low",toJson a), ("high",toJson b),
                      ("factor",toJson c)]
    | .square a b c d => [("kind",Json.str "square"), ("step",field a), ("base",field b),
                          ("bias",toJson c), ("scale",toJson d)]
    | .division a b m => [("kind",Json.str "division"), ("step",field a), ("base",field b),
                          ("modulus",toJson m)]
    | .recurrence x a b m => [("kind",Json.str "recurrence"), ("seed",field x),
                              ("a",toJson a), ("b",toJson b), ("modulus",toJson m)]
  Json.mkObj ([("format",Json.str "hc-cert/casm-fold/v1"), ("function",Json.str p.name),
              ("entry",toJson p.entry), ("params",toJson p.params), ("count",toJson p.count)] ++ rule)

end HairyCairoChecker.Opt.Fold
