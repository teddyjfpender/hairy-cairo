import HairyCairoChecker.SourceSierra.Transfer.Claim
import HairyCairoChecker.SourceSierra.Transfer.Declarations
import HairyCairoChecker.SourceSierra.Report

/-!
# A separate, opt-in source-to-Sierra receipt

The checked parameters are the source bytes and the parsed Sierra program.
Function names are paired independently, as for the ordinary source claim.
The ordinary policy and all CASM checks are unchanged.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open HairyCairoSpec
open Lean (Json)

/-- The required source type. -/
private def badSource := "expected one entry taking three u128 values and returning a pair of u128 values"

/-- Check the actual program and create the transfer proof. There is no CASM input. -/
def verify (src : ByteArray) (p : V1.Sierra) (roles : List (Nat × Role)) :
    Except String (PLift (Exact src p)) :=
  match read : Cairo.read src with
  | .ok [d] =>
    if sig : signature d then
      match first : p.funcs[0]? with
      | none => .error "missing Sierra entry"
      | some f =>
        if shape : layout p f then
          if ok : recognizes p {} = true then
            (check p {} .family src [(0,0)] roles).map fun ⟨_, valid⟩ =>
              ⟨exact_result valid ⟨d, read, sig⟩ first shape ok⟩
          else .error "expected the debit-first u128 transfer instructions and exact panic words"
        else .error "unexpected transfer entry, range-check parameter or panic result"
    else .error badSource
  | _ => .error badSource

/-- A successful check certifies the full statement for these inputs. -/
theorem verify_sound {src : ByteArray} {p : V1.Sierra} {roles : List (Nat × Role)}
    (ok : (verify src p roles).isOk = true) : Exact src p :=
  match verify src p roles, ok with
  | .ok ⟨h⟩, _ => h

/-- The parsed program is the same program that the proof uses. -/
def Checked (src : ByteArray) (sierra : Json) : Prop :=
  ∃ p, V1.Sierra.parse sierra = .ok p ∧ Exact src p

/-- The original JSON passed the version and metadata checks. Its actual
declarations resolve in the program for which we proved all outcomes. -/
def Original (src : ByteArray) (sierra : Json) : Prop :=
  wire sierra = .ok () ∧
    ∃ p, V1.Sierra.parse sierra = .ok p ∧ Resolved p ∧ Exact src p

/-- Read the file once, preserving declaration IDs. No canonical image or
extra table from another compiler is an input to this check. -/
def inspect (src : ByteArray) (sierra : Json) : Except String (PLift (Original src sierra)) :=
  match version : wire sierra with
  | .error e => .error e
  | .ok () =>
    match parsed : V1.Sierra.parse sierra with
    | .error e => .error e
    | .ok p =>
      if ids : Resolved p then do
        let (table, roles) ← suggested src sierra
        unless table == [(0,0)] do throw "expected the sole source entry at Sierra function zero"
        let ⟨proof⟩ ← verify src p roles
        return ⟨version, p, parsed, ids, proof⟩
      else if !fallthrough p then
        .error "OBL-SIERRA-FORMAT: expected Fallthrough for the next transfer statement"
      else .error "OBL-SIERRA-FORMAT: expected the transfer declarations with unique, resolved IDs"

/-- Apply the result to a consumer's own reading of the same JSON. -/
theorem Original.program {src : ByteArray} {sierra : Json} {p : V1.Sierra}
    (ok : Original src sierra) (read : V1.Sierra.parse sierra = .ok p) : Resolved p ∧ Exact src p := by
  obtain ⟨_,q,parsed,verified⟩ := ok
  obtain rfl := Except.ok.inj (parsed.symm.trans read)
  exact verified

/-- Forget the extra representation facts, keeping the parsed program and outcome theorem. -/
theorem Original.checked {src : ByteArray} {sierra : Json}
    (ok : Original src sierra) : Checked src sierra := by
  obtain ⟨_,p,parsed,_,proof⟩ := ok
  exact ⟨p,parsed,proof⟩

/-- Pair the functions, read Sierra and check the proof for these inputs. -/
def issue (src : ByteArray) (sierra : Json) : Except String (PLift (Checked src sierra)) :=
  (inspect src sierra).map fun h => ⟨h.down.checked⟩

/-- The receipt names the memory policy, order and exact words of the two paths. -/
def accept (src : ByteArray) (sierra : Json) : Except String Json := do
  let ⟨_⟩ ← issue src sierra
  return Json.mkObj [
    ("result", .str "accepted"),
    ("claim", .str "HairyCairoChecker.V1.SourceSierra.Transfer.Exact"),
    ("policy", .str "recorded-transfer-words"),
    ("table", .arr #[.arr #[.num 0, .num 0]]),
    ("runs", .str "a recorded run exists for every input and all recorded returns agree"),
    ("debit_first", .bool true),
    ("debit_panic", .arr #[.str (toString debit.val)]),
    ("credit_panic", .arr #[.str (toString credit.val)])]

/-- A successful receipt covers this original program, including sparse IDs. -/
theorem accept_original {src : ByteArray} {sierra receipt : Json}
    (ok : accept src sierra = .ok receipt) : Original src sierra := by
  cases h : inspect src sierra with
  | ok proof => exact proof.down
  | error e => unfold accept issue at ok; rw [h] at ok; cases ok

/-- Returning a receipt requires the transfer proof for the parsed Sierra and source. -/
theorem accept_sound {src : ByteArray} {sierra receipt : Json}
    (ok : accept src sierra = .ok receipt) : Checked src sierra :=
  (accept_original ok).checked

end HairyCairoChecker.V1.SourceSierra.Transfer
