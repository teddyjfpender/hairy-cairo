import HairyCairoChecker.Source.SignedPair
import HairyCairoSpec.Source.SignedCast

/-! # One symbolic law for full-width signed conversion from felt252, with any literal fallback

`i128_try_from_felt252` has exactly two control shapes. On success one range
cell holds the shifted operand. On failure the producer's linear split of the
rejected offset is replaced by two witness atoms: the quotient and remainder
computed here from the operand. The law proves every equation, range and
branch fact of the failure path, so the never-taken trap after the final
nonzero test cannot be reached. Neither hints nor a sample prove a run.

The entry offset is read from the certificate and the range cursor is the
route-independent `SignedPair.cursor`.
-/

namespace HairyCairoChecker.Source.SignedConv

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoSpec.Source.SignedOps
open SymbolicTrace V1

/-- Half of the target interval, also the canonicalizing shift. -/
def shift : Nat := 2^127

/-- Length of the full signed 128-bit interval. -/
def len : Nat := 2^128

/-- Largest quotient the producer's split may choose. -/
def bound : Nat := 2^128 - 2

/-- Quotient scale of the linear split. -/
def scale : Nat := (PRIME - len) / bound

/-- Permitted remainder length of the linear split. -/
def rest : Nat := (PRIME - len) % bound

/-- Offset moving a permitted remainder to the top of the 128-bit range. -/
def lift : Nat := 2^128 - rest

/-- The trap value tested by the final branch of the failure path. -/
def top : Nat := 2^128 - 1

/-- Field operand. -/
def operand : Term := .atom 0
/-- Quotient witness of the failure path. -/
def quotient : Term := .atom 1
/-- Remainder witness of the failure path. -/
def remainder : Term := .atom 2
/-- Natural constant in the field. -/
def num (n : Nat) : Term := .lit (Felt.ofNat' n)

/-- Exact source decision: the shifted operand is a 128-bit natural. -/
def accepts (x : Felt) : Bool := decide ((x + Felt.ofNat' shift).val < len)

/-- Witness split of a rejected offset `v`, following the producer's rule. -/
def split (v : Nat) : Nat × Nat :=
  if bound * scale ≤ v then (bound, v - bound * scale) else (v / scale, v % scale)

/-- Atom 0 is the operand. Atoms 1 and 2 are the split of `x - shift`. -/
def valuation (x : Felt) : Valuation := fun i =>
  if i = 0 then x
  else
    let w := split (x - Felt.ofNat' shift).val
    if i = 1 then Felt.ofNat' w.1 else Felt.ofNat' w.2

/-- Stack frame of either shape at range cursor `rc`. -/
def frame (ok : Bool) (rc : Nat) (k : Felt) : List Term :=
  if ok then
    [num 1, operand.add (num shift), num 0, num 0, num 0, num 0, num 0, num (rc + 1), operand]
  else
    [num 0, .minus operand (num shift), quotient, remainder, .times quotient (num scale),
      remainder.add (num lift), .minus quotient (num top), num (rc + 3), .lit k]

/-- Range columns in consumption order. The statement reserves three cells on
both branches; on success the two unconsumed cells are checked zeros. -/
def columns (ok : Bool) : List Term :=
  if ok then [operand.add (num shift), num 0, num 0]
  else [remainder, remainder.add (num lift), quotient]

/-- Explicit side conditions consumed by the decoded path. -/
def facts (ok : Bool) : List Fact :=
  if ok then [.small (operand.add (num shift))]
  else [.same ((Term.times quotient (num scale)).add remainder) (.minus operand (num shift)),
    .nonzero (.minus quotient (num top)), .small remainder, .small (remainder.add (num lift)),
    .small quotient]

/-- Range cells consumed by either shape. -/
def used (ok : Bool) : Nat := if ok then 1 else 3

/-- Instructions preceding the outer RET. -/
def steps (ok : Bool) : Nat := if ok then 6 else 12

/-- Source result of the conversion entry, with the literal fallback `k`. -/
def value (ok : Bool) (k : Felt) : Term := if ok then operand else .lit k

/-- Complete template at the certified entry offset `o`. -/
def plan (c : V1.Casm) (o : Nat) (ok : Bool) (k : Felt) : Plan :=
  let rc := SignedPair.cursor
  let body := frame ok rc k
  ⟨[[num rc],[operand]],[[num (rc + used ok)],[value ok k]],body,columns ok,facts ok,o,steps ok,
    rc - (c.bytecode.size + 5 + body.length)⟩

private theorem valid_cons (x : Fact) (xs : List Fact) (e : Valuation) :
    Valid (x::xs) e ↔ x.Holds e ∧ Valid xs e := by
  simp [Valid]

private theorem valid_nil (e : Valuation) : Valid [] e := by simp [Valid]

private theorem prime_big : 2^252 > PRIME ∧ PRIME > 2^251 := by
  rw [PRIME_eq]; decide

private theorem room : 0 < scale ∧ scale ≤ rest ∧ rest < 2^128 ∧ bound * scale + rest = PRIME - len := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Nat.div_add_mod (PRIME - len) bound

/-- Rejection bounds the shifted offset below `PRIME - len`. -/
private theorem rejected {x : Felt} (h : accepts x = false) :
    shift ≤ x.val ∧ (x - Felt.ofNat' shift).val = x.val - shift ∧ x.val - shift < PRIME - len := by
  have hp := prime_big
  have hx := x.isLt
  have hs : (Felt.ofNat' shift).val = shift := by
    rw [Felt.val_ofNat']; exact Nat.mod_eq_of_lt (by unfold shift; omega)
  simp only [accepts, decide_eq_false_iff_not, Nat.not_lt] at h
  rw [Felt.val_add, hs] at h
  unfold shift len at *
  by_cases wrap : x.val + 2^127 < PRIME
  · rw [Nat.mod_eq_of_lt wrap] at h
    refine ⟨by omega, ?_, by omega⟩
    rw [Felt.val_sub, hs]
    rw [show PRIME - 2^127 + x.val = PRIME + (x.val - 2^127) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show x.val + 2^127 = (x.val + 2^127 - PRIME) + PRIME by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem split_spec {v : Nat} (h : v < PRIME - len) :
    (split v).1 ≤ bound ∧ (split v).2 < rest ∧ (split v).1 * scale + (split v).2 = v := by
  obtain ⟨pos, le, _, total⟩ := room
  by_cases last : bound * scale ≤ v
  · simp only [split, last, ite_true]
    exact ⟨Nat.le_refl _, by omega, by omega⟩
  · simp only [split, last, ite_false]
    refine ⟨Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mpr (by omega)),
      Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) le, ?_⟩
    rw [Nat.mul_comm, Nat.div_add_mod]

private theorem small_val {n : Nat} (h : n < 2^128) : (Felt.ofNat' n).val = n := by
  have := prime_big
  rw [Felt.val_ofNat']; exact Nat.mod_eq_of_lt (by omega)

private theorem scale_small : scale < 2^128 := by decide

/-- Every side condition of the selected shape holds at the operand's valuation. -/
theorem valid (x : Felt) : Valid (facts (accepts x)) (valuation x) := by
  have hp := prime_big
  cases ok : accepts x with
  | true =>
    simp only [facts, ite_true, valid_cons, valid_nil, and_true, Fact.Holds, Term.eval_add]
    simp only [accepts, decide_eq_true_eq] at ok
    simpa [Term.eval, num, valuation, operand, len] using ok
  | false =>
    obtain ⟨_, hv, lt⟩ := rejected ok
    obtain ⟨pos, le, r128, _⟩ := room
    simp only [facts, Bool.false_eq_true, ite_false, valid_cons, valid_nil, and_true, Fact.Holds,
      Term.eval_add, Term.eval, num, quotient, remainder, operand, valuation]
    simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, ite_true, ite_false]
    rw [hv]
    have spec := split_spec lt
    generalize split (x.val - shift) = w at spec ⊢
    obtain ⟨q, r⟩ := w
    simp only at spec ⊢
    obtain ⟨hq, hr, sum⟩ := spec
    have lq : q < 2^128 := by unfold bound at hq; omega
    have rq : r < 2^128 := by omega
    refine ⟨?_, ?_, by rw [small_val rq]; exact rq, ?_, by rw [small_val lq]; exact lq⟩
    · apply Fin.ext
      rw [hv, Felt.val_add, Felt.val_mul, small_val lq, small_val rq, small_val scale_small,
        Nat.mod_eq_of_lt (by unfold len at lt; omega : q * scale < PRIME), sum]
      exact Nat.mod_eq_of_lt (by omega)
    · intro zero
      have h := congrArg Fin.val zero
      rw [Felt.val_sub, small_val lq, small_val (by unfold top; omega : top < 2^128)] at h
      unfold bound at hq
      unfold top at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      change PRIME - (2^128 - 1) + q = 0 at h
      omega
    · have hl : lift < 2^128 := by unfold lift; omega
      rw [Felt.val_add, small_val rq, small_val hl, Nat.mod_eq_of_lt (by unfold lift; omega)]
      unfold lift
      omega

open HairyCairoSpec.Refine.TypedFlow (scalar)

/-- Exact semantic input domains of the conversion entry. -/
def domains := [scalar .rc, scalar .field]

/-- Arguments at the route-independent range cursor. -/
def args (x : Felt) : List Sierra.Value := [[Felt.ofNat' SignedPair.cursor],[x]]

/-- The advanced range pointer and the source value with fallback `k`. -/
def result (x k : Felt) : List Sierra.Value :=
  [[Felt.ofNat' (SignedPair.cursor + consumption .i128 (fits .i128 x))],[choose .i128 x k]]

/-- One concretization at the selected shape. -/
def image (c : V1.Casm) (o : Nat) (x k : Felt) : Array Felt :=
  ((plan c o (accepts x) k).image c).render (valuation x)

/-- The checked decision coincides with the source interval test. -/
theorem accepts_iff (x : Felt) : accepts x = fits .i128 x := by
  have hp := prime_big
  have hx := x.isLt
  have hs : (Felt.ofNat' shift).val = shift := by
    rw [Felt.val_ofNat']; exact Nat.mod_eq_of_lt (by unfold shift; omega)
  have half : Width.i128.half = 2^127 := by decide
  unfold accepts fits centered
  rw [Felt.val_add, hs, half]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold shift len
  by_cases big : 2 * x.val < PRIME
  · simp only [big, ite_true]
    rw [Nat.mod_eq_of_lt (by omega : x.val + 2^127 < PRIME)]
    omega
  · simp only [big, ite_false]
    by_cases wrap : x.val + 2^127 < PRIME
    · rw [Nat.mod_eq_of_lt wrap]; omega
    · rw [show x.val + 2^127 = (x.val + 2^127 - PRIME) + PRIME by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}
  {f : SFunc} {o : Nat} {k : Felt}

/-- Discharge the semantic precondition for every field operand. -/
theorem admissible (sig : Automatic.inputDomains p f = some domains) (x : Felt) :
    Automatic.Admissible p f (args x) :=
  ⟨_,sig,.cons (.cons trivial .nil) (.cons (.cons trivial .nil) .nil)⟩

/-- Both shapes are replayed at the certified entry offset `o`. -/
structure Bound (o : Nat) (k : Felt) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (r : Report) (f : SFunc) : Prop where
  /-- A range pointer and a field operand. -/
  inputs : Automatic.inputDomains p f = some domains
  /-- Pointer followed by the field result. -/
  outputs : Automatic.outputDomains p f = some [scalar .rc, scalar .field]
  /-- Complete symbolic validation of both shapes. -/
  all : ∀ ok : Bool, Checked (plan c o ok k) p c cert md r f

/-- The finite checker supplies a proof on the entire field domain. -/
def verify (fn : SFunc) (k : Felt) (accepted : Automatic.check p c cert md = .ok r) :
    Except String (Σ' o : Nat, Bound o k p c cert md r fn) := do
  let some ⟨o,_⟩ := Automatic.entryOf p cert fn | throw "conversion entry"
  let ⟨ins⟩ ← ProgramProof.verify (Automatic.inputDomains p fn = some domains)
    "conversion argument type"
  let ⟨outs⟩ ← ProgramProof.verify
    (Automatic.outputDomains p fn = some [scalar .rc, scalar .field]) "conversion result type"
  let ⟨yes⟩ ← SymbolicTrace.verify (plan c o true k) fn accepted
  let ⟨no⟩ ← SymbolicTrace.verify (plan c o false k) fn accepted
  return ⟨o,ins,outs,fun ok => by cases ok <;> assumption⟩

private theorem runs (b : Bound o k p c cert md r f) (x : Felt) (ok : Bool) (hk : accepts x = ok) :
    ∃ t, Automatic.Execution p c cert md f (args x) (((plan c o ok k).image c).render (valuation x))
      (steps ok) (result x k) r o t := by
  have ha : values (valuation x) (plan c o ok k).args = args x := by
    simp [plan, values, args, operand, num, Term.eval, valuation]
  have hv : values (valuation x) (plan c o ok k).result = result x k := by
    unfold result
    rw [choose_eq, ← accepts_iff, hk]
    cases ok <;>
      simp [plan, values, used, value, consumption, operand, valuation, num, Term.eval] <;> rfl
  have facts_eq : (plan c o ok k).facts = facts ok := rfl
  have checked := (b.all ok).run (valuation x) (by rw [facts_eq, ← hk]; exact valid x)
  obtain ⟨t, run⟩ := checked (ha ▸ admissible b.inputs x)
  generalize values (valuation x) (plan c o ok k).args = A at ha run
  generalize values (valuation x) (plan c o ok k).result = B at hv run
  subst ha hv
  exact ⟨t, run⟩

/-- Every field operand, including both interval endpoints, gives the source
result and a decoded execution through the outer return. -/
theorem Bound.run (b : Bound o k p c cert md r f) (x : Felt) :
    ∃ t, Automatic.Execution p c cert md f (args x) (image c o x k)
      (steps (accepts x)) (result x k) r o t :=
  runs b x _ rfl

end HairyCairoChecker.Source.SignedConv
