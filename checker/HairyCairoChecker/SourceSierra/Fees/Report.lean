import HairyCairoChecker.SourceSierra.Fees.Claim
import HairyCairoChecker.SourceSierra.Report

/-!
# Issue an exact receipt for one requested fee policy

Read the supplied Sierra once with its own declaration IDs, including
Scarb's sparse IDs. Pin the typed operation at every site in addition to
its input and output cells and branch targets. A source check on the same
bytes is part of the proof.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open HairyCairoSpec
open CairoFee128 (Policy)
open Lean (Json)

private def badSource := "expected one entry taking five u128 values and returning three u128 values"

/-- Combine the actual source validator with the instruction and ABI checks. -/
def verify (k : Policy) (src : ByteArray) (p : V1.Sierra) (roles : List (Nat × Role))
    (ids : (declarations k).Resolved p) :
    Except String (PLift (Exact k src p)) :=
  match read : Cairo.read src with
  | .ok [d] =>
    if sig : signature d then
      if ordered : d.body.same (formula k) = true then
        match first : p.funcs[0]? with
        | none => .error "missing Sierra entry"
        | some f =>
          if shape : layout p f then
            if ok : recognizes k p = true then
              (check p {} .family src [(0,0)] roles).map fun ⟨_, valid⟩ =>
                ⟨exact_result valid ⟨d,read,sig,Cairo.Expr.eq_of_same ordered⟩ ids first shape ok⟩
            else .error "expected the requested u128 fee instructions and exact panic words"
          else .error "unexpected fee entry, range-check parameter or panic result"
      else .error "expected the exact source fee formula in the requested arithmetic order"
    else .error badSource
  | _ => .error badSource

/-- The original parsed program, its resolved identifiers and the policy proof. -/
def Original (k : Policy) (src : ByteArray) (sierra : Json) : Prop :=
  Transfer.wireFor sierra 23 = .ok () ∧
  ∃ p, V1.Sierra.parse sierra = .ok p ∧ Exact k src p

/-- Check both original inputs. No rewriting of sparse IDs or other compiler
output is needed to apply the theorem. -/
def inspect (k : Policy) (src : ByteArray) (sierra : Json) : Except String (PLift (Original k src sierra)) :=
  match version : Transfer.wireFor sierra 23 with
  | .error e => .error e
  | .ok () =>
    match parsed : V1.Sierra.parse sierra with
    | .error e => .error e
    | .ok p =>
      if ids : (declarations k).Resolved p then do
        let (table,roles) ← suggested src sierra
        unless table == [(0,0)] do throw "expected the sole source entry at Sierra function zero"
        let ⟨proof⟩ ← verify k src p roles ids
        return ⟨version,p,parsed,proof⟩
      else if !Transfer.fallthrough p then
        .error "OBL-SIERRA-FORMAT: expected Fallthrough for the next fee statement"
      else .error "OBL-SIERRA-FORMAT: expected the requested fee declarations with unique, resolved IDs"

/-- The receipt spells out the order as well as the requested policy. -/
def receipt (k : Policy) : Json :=
  let (name,ops) := match k with
    | .split => ("recorded-split-fee",["payer-amount","amount-fee","recipient+net","collector+fee"])
    | .surcharge => ("recorded-surcharge-fee",["amount+fee","payer-gross","recipient+amount","collector+fee"])
  Json.mkObj [
    ("result", .str "accepted"),
    ("claim", .str "HairyCairoChecker.V1.SourceSierra.Fees.Exact"),
    ("policy", .str name),
    ("table", .arr #[.arr #[.num 0,.num 0]]),
    ("runs", .str "a recorded run exists for every input and all recorded returns agree"),
    ("inputs", Lean.toJson ["payer","recipient","collector","amount","fee"]),
    ("outputs", Lean.toJson ["payer","recipient","collector"]),
    ("operations", Lean.toJson ops),
    ("first_failure", .bool true),
    ("debit_panic", .arr #[.str (toString Transfer.debit.val)]),
    ("credit_panic", .arr #[.str (toString Transfer.credit.val)])]

/-- The exact policy must be requested by the consumer. -/
def accept (k : Policy) (src : ByteArray) (sierra : Json) : Except String Json :=
  (inspect k src sierra).map fun _ => receipt k

/-- Receipt identity and the proof for the original program follow from acceptance. -/
theorem accept_original {k : Policy} {src : ByteArray} {sierra result : Json}
    (ok : accept k src sierra = .ok result) : result = receipt k ∧ Original k src sierra := by
  unfold accept at ok
  cases h : inspect k src sierra with
  | ok proof => rw [h] at ok; cases ok; exact ⟨rfl,proof.down⟩
  | error e => rw [h] at ok; cases ok

/-- Apply the checked policy to the consumer's own reading of the original JSON. -/
theorem accept_exact {k : Policy} {src : ByteArray} {sierra result : Json} {p : V1.Sierra}
    (ok : accept k src sierra = .ok result) (read : V1.Sierra.parse sierra = .ok p) :
    (declarations k).Resolved p ∧ Exact k src p := by
  obtain ⟨_,_,_,parsed,verified⟩ := accept_original ok
  obtain rfl := Except.ok.inj (parsed.symm.trans read)
  exact ⟨verified.resolved,verified⟩

end HairyCairoChecker.V1.SourceSierra.Fees
