import HairyCairoChecker.Source.SignedPair
import HairyCairoChecker.Source.SignedSplit

/-! # One symbolic law for full-width signed conversion from felt252, with any literal fallback

`i128_try_from_felt252` has exactly two control shapes. On success one range
cell holds the shifted operand. On failure the producer's linear split of the
rejected offset is replaced by two witness atoms: the quotient and remainder
that `SignedSplit` computes from the operand. `SignedSplit` proves every
equation, range and branch fact of the failure path, so the never-taken trap
after the final nonzero test cannot be reached. Neither hints nor a sample
prove a run.

The entry offset is read from the certificate and the range cursor is the
route-independent `SignedPair.cursor`.
-/

namespace HairyCairoChecker.Source.SignedConv

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoSpec.Source.SignedOps
open SymbolicTrace V1

/-- Half of the target interval, also the canonicalizing shift. -/
def shift : Nat := Width.i128.half

/-- Field operand. -/
def operand : Term := .atom 0
/-- Quotient witness of the failure path. -/
def quotient : Term := .atom 1
/-- Remainder witness of the failure path. -/
def remainder : Term := .atom 2
/-- Natural constant in the field. -/
def num (n : Nat) : Term := .lit (Felt.ofNat' n)

/-- The source interval test. -/
def accepts (x : Felt) : Bool := fits .i128 x

/-- Atom 0 is the operand. Atoms 1 and 2 are the split of `x - shift`. -/
def valuation (x : Felt) : Valuation := fun i =>
  if i = 0 then x
  else if i = 1 then (SignedSplit.witness .i128 x).1 else (SignedSplit.witness .i128 x).2

/-- Stack frame of either shape at range cursor `rc`. -/
def frame (ok : Bool) (rc : Nat) (k : Felt) : List Term :=
  if ok then
    [num 1, operand.add (num shift), num 0, num 0, num 0, num 0, num 0, num (rc + 1), operand]
  else
    [num 0, .minus operand (num shift), quotient, remainder, .times quotient (num (SignedSplit.scale .i128)),
      remainder.add (num (SignedSplit.lift .i128)), .minus quotient (num SignedSplit.top), num (rc + 3), .lit k]

/-- Range columns in consumption order. The statement reserves three cells on
both branches; on success the two unconsumed cells are checked zeros. -/
def columns (ok : Bool) : List Term :=
  if ok then [operand.add (num shift), num 0, num 0]
  else [remainder, remainder.add (num (SignedSplit.lift .i128)), quotient]

/-- Explicit side conditions consumed by the decoded path. -/
def facts (ok : Bool) : List Fact :=
  if ok then [.small (operand.add (num shift))]
  else [.same ((Term.times quotient (num (SignedSplit.scale .i128))).add remainder) (.minus operand (num shift)),
    .nonzero (.minus quotient (num SignedSplit.top)), .small remainder, .small (remainder.add (num (SignedSplit.lift .i128))),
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

/-- Every side condition of the selected shape holds at the operand's valuation. -/
theorem valid (x : Felt) : Valid (facts (accepts x)) (valuation x) := by
  cases ok : accepts x with
  | true =>
    simp only [facts, ite_true, valid_cons, valid_nil, and_true, Fact.Holds, Term.eval_add]
    simpa [Term.eval, num, valuation, operand, shift] using (SignedSplit.accepted ok).1
  | false =>
    simp only [facts, Bool.false_eq_true, ite_false, valid_cons, valid_nil, and_true, Fact.Holds,
      Term.eval_add, Term.eval, num, quotient, remainder, operand, valuation]
    exact SignedSplit.refused ok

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
    rw [choose_eq, show fits .i128 x = ok from hk]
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
