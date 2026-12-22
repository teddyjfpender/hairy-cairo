import HairyCairoChecker.Source.SignedConv
import HairyCairoSpec.Source.Core.IntLaws

/-! # One symbolic law for a sum of signed conversions from felt252

The source shape is `Core.Int.Law.sums cs`: the operand is converted at each
width of the list `cs`, and the converted values, or the literal of each
failed conversion, are added up. The law is parametrized by the whole list:
its length, the widths, their order and the literals.

Each conversion has two control shapes, so a list of `n` conversions has
`2 ^ n` shapes. The verifier checks all of them, including combinations that
no operand selects. `SignedSplit` proves the side conditions of every block
from the operand alone. The witness atoms belong to a width, not to a
position, because equal widths split the same operand in the same way.

The entry offset is read from the certificate and the range cursor is the
route-independent `SignedPair.cursor`.
-/

namespace HairyCairoChecker.Source.SignedSums

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoSpec.Source.SignedOps
open HairyCairoSpec.Source.Core.Int (total spent)
open SymbolicTrace V1
open SignedConv (operand num)

/-- One conversion with its fallback and its selected branch. -/
structure Block where
  /-- Target width. -/
  w : Width
  /-- Literal added when the conversion fails. -/
  k : Felt
  /-- The conversion succeeds. -/
  ok : Bool

/-- The blocks selected by an operand. -/
def blocks (x : Felt) (cs : List (Width × Int)) : List Block :=
  cs.map fun c => ⟨c.1, Felt.ofInt c.2, fits c.1 x⟩

/-- Every combination of branches. -/
def shapes : List (Width × Int) → List (List Block)
  | [] => [[]]
  | c :: cs => (shapes cs).flatMap fun bs =>
      [⟨c.1, Felt.ofInt c.2, true⟩ :: bs, ⟨c.1, Felt.ofInt c.2, false⟩ :: bs]

theorem covered (x : Felt) : ∀ cs, blocks x cs ∈ shapes cs
  | [] => by simp [blocks, shapes]
  | c :: cs => by
    refine List.mem_flatMap.mpr ⟨blocks x cs, covered x cs, ?_⟩
    simp only [blocks, List.map_cons]
    cases fits c.1 x <;> simp

/-- Position of a width among the witness atoms. -/
def index : Width → Nat
  | .i8 => 0
  | .i16 => 1
  | .i32 => 2
  | .i64 => 3
  | .i128 => 4

/-- Quotient witness of a failed conversion. -/
def quotient (w : Width) : Term := .atom (2 * index w + 1)
/-- Remainder witness of a failed conversion. -/
def remainder (w : Width) : Term := .atom (2 * index w + 2)

/-- Atom 0 is the operand. The others are the splits at each width. -/
def valuation (x : Felt) : Valuation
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

/-- Range cells consumed by one conversion. -/
def Block.used (b : Block) : Nat := consumption b.w b.ok

/-- Shifted operand, the single range cell of a full-width success. -/
def low (w : Width) : Term := operand.add (num w.half)

/-- Upper bound cell of a narrower success. -/
def high (w : Width) : Term := operand.add (num (2^128 - w.half))

/-- The ten cells of one conversion: branch flag, seven cells of evidence and
the advanced pointer, then the option as its tag and payload. -/
def Block.frame (b : Block) (rc : Nat) : List Term :=
  if b.ok then
    [num 1, low b.w, if b.w = .i128 then num 0 else high b.w, num 0, num 0, num 0, num 0,
      num (rc + b.used), num 0, operand]
  else
    [num 0, .minus operand (num b.w.half), quotient b.w, remainder b.w,
      .times (quotient b.w) (num (SignedSplit.scale b.w)), (remainder b.w).add (num (SignedSplit.lift b.w)),
      .minus (quotient b.w) (num SignedSplit.top), num (rc + b.used), num 1, num 0]

/-- Range columns of one conversion, in consumption order. -/
def Block.columns (b : Block) : List Term :=
  if b.ok then low b.w :: if b.w = .i128 then [] else [high b.w]
  else [remainder b.w, (remainder b.w).add (num (SignedSplit.lift b.w)), quotient b.w]

/-- Side conditions of one conversion. -/
def Block.facts (b : Block) : List Fact :=
  if b.ok then b.columns.map .small
  else [.same ((Term.times (quotient b.w) (num (SignedSplit.scale b.w))).add (remainder b.w))
      (.minus operand (num b.w.half)), .nonzero (.minus (quotient b.w) (num SignedSplit.top))] ++
    b.columns.map .small

/-- The summand contributed by one conversion. -/
def Block.value (b : Block) : Term := if b.ok then operand else .lit b.k

/-- Range cells consumed by all conversions. -/
def used (bs : List Block) : Nat := (bs.map Block.used).sum

private def converts : Nat → List Block → List Term
  | _, [] => []
  | rc, b :: bs => b.frame rc ++ converts (rc + b.used) bs

/-- The running sum. The first summand is not added to the source's zero. -/
def add : Option Term → Block → Term
  | none, b => b.value
  | some t, b => t.add b.value

/-- One cell per update, with the returned pointer before the last. -/
def updates (rc : Term) : Option Term → List Block → List Term
  | _, [] => []
  | t, [b] => [rc, add t b]
  | t, b :: bs => add t b :: updates rc (some (add t b)) bs

/-- The final sum. -/
def output : Option Term → List Block → Term
  | none, [] => .lit 0
  | some t, [] => t
  | t, b :: bs => output (some (add t b)) bs

/-- The complete stack frame at range cursor `rc`. -/
def frame (rc : Nat) (bs : List Block) : List Term :=
  converts rc bs ++ updates (num (rc + used bs)) none bs

/-- Every statement reserves three range cells on both branches. Cells that
the last conversion does not consume are checked zeros. -/
def columns (bs : List Block) : List Term :=
  bs.flatMap Block.columns ++ match bs.getLast? with
    | some b => List.replicate (3 - b.used) (num 0)
    | none => []

/-- Instructions of the updates. Only a success before the last jumps over the
literal, and the last update also returns the pointer. -/
def updateSteps : List Block → Nat
  | [] => 0
  | [_] => 3
  | b :: bs => (if b.ok then 3 else 2) + updateSteps bs

/-- Instructions preceding the outer RET. -/
def steps (bs : List Block) : Nat :=
  (bs.map fun b => if b.ok then (if b.w = .i128 then 8 else 10) else 13).sum + updateSteps bs

/-- Complete template at the certified entry offset `o`. -/
def plan (c : V1.Casm) (o : Nat) (bs : List Block) : Plan :=
  let rc := SignedPair.cursor
  let body := frame rc bs
  ⟨[[num rc], [operand]], [[num (rc + used bs)], [output none bs]], body, columns bs,
    bs.flatMap Block.facts, o, steps bs, rc - (c.bytecode.size + 5 + body.length)⟩

private theorem valuation_witness (x : Felt) (w : Width) :
    ((quotient w).eval (valuation x), (remainder w).eval (valuation x)) = SignedSplit.witness w x := by
  cases w <;> rfl

private theorem block_valid (x : Felt) (w : Width) (k : Felt) :
    Valid (Block.facts ⟨w, k, fits w x⟩) (valuation x) := by
  have q : (quotient w).eval (valuation x) = (SignedSplit.witness w x).1 :=
    congrArg Prod.fst (valuation_witness x w)
  have r : (remainder w).eval (valuation x) = (SignedSplit.witness w x).2 :=
    congrArg Prod.snd (valuation_witness x w)
  have o : operand.eval (valuation x) = x := rfl
  intro f mem
  cases ok : fits w x with
  | true =>
    have h := SignedSplit.accepted ok
    simp only [ok, Block.facts, Block.columns, ite_true] at mem
    split at mem <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    · subst mem
      simpa only [Fact.Holds, low, Term.eval_add, o, num, Term.eval] using h.1
    · rcases mem with rfl | rfl
      · simpa only [Fact.Holds, low, Term.eval_add, o, num, Term.eval] using h.1
      · simpa only [Fact.Holds, high, Term.eval_add, o, num, Term.eval] using h.2
  | false =>
    obtain ⟨sum, trap, hr, hl, hq⟩ := SignedSplit.refused ok
    simp only [ok, Block.facts, Block.columns, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fact.Holds, Term.eval_add, Term.eval, num, q, r, o] <;> assumption

/-- Every side condition of the selected shape holds at the operand's valuation. -/
theorem valid (x : Felt) (cs : List (Width × Int)) :
    Valid ((blocks x cs).flatMap Block.facts) (valuation x) := by
  intro f mem
  obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact block_valid x c.1 (Felt.ofInt c.2) f mem

private theorem value_eval (x : Felt) (w : Width) (k : Felt) :
    (Block.value ⟨w, k, fits w x⟩).eval (valuation x) = choose w x k := by
  rw [choose_eq]
  unfold Block.value
  split <;> rfl

private theorem zero_add (x : Felt) : 0 + x = x := by
  have := x.isLt
  apply Fin.ext
  rw [Felt.val_add]
  simp [Nat.mod_eq_of_lt this]

private theorem output_eval (x : Felt) : ∀ (cs : List (Width × Int)) (t : Option Term),
    (output t (blocks x cs)).eval (valuation x) =
      cs.foldl (fun r c => r + choose c.1 x (Felt.ofInt c.2)) ((t.map (Term.eval (valuation x))).getD 0)
  | [], none => rfl
  | [], some _ => rfl
  | c :: cs, t => by
    have rest := output_eval x cs (some (add t ⟨c.1, Felt.ofInt c.2, fits c.1 x⟩))
    have first : (add t ⟨c.1, Felt.ofInt c.2, fits c.1 x⟩).eval (valuation x) =
        (t.map (Term.eval (valuation x))).getD 0 + choose c.1 x (Felt.ofInt c.2) := by
      cases t with
      | none => simp only [add, value_eval, Option.map_none, Option.getD_none, zero_add]
      | some t => simp only [add, Term.eval_add, value_eval, Option.map_some, Option.getD_some]
    simp only [Option.map_some, Option.getD_some, first] at rest
    simp only [blocks, List.map_cons, List.foldl_cons] at rest ⊢
    cases t <;> exact rest

private theorem used_eq (x : Felt) (cs : List (Width × Int)) : used (blocks x cs) = spent x cs := by
  simp [used, blocks, spent, Block.used, Function.comp_def]

/-- The advanced range pointer and the source sum. -/
def result (x : Felt) (cs : List (Width × Int)) : List Sierra.Value :=
  [[Felt.ofNat' (SignedPair.cursor + spent x cs)], [total x cs]]

/-- One concretization at the selected shape. -/
def image (c : V1.Casm) (o : Nat) (x : Felt) (cs : List (Width × Int)) : Array Felt :=
  ((plan c o (blocks x cs)).image c).render (valuation x)

open HairyCairoSpec.Refine.TypedFlow (scalar)

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}
  {f : SFunc} {o : Nat} {cs : List (Width × Int)}

/-- All shapes are replayed at the certified entry offset `o`. -/
structure Bound (o : Nat) (cs : List (Width × Int)) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : Report) (f : SFunc) : Prop where
  /-- A range pointer and a field operand. -/
  inputs : Automatic.inputDomains p f = some SignedConv.domains
  /-- Pointer followed by the field result. -/
  outputs : Automatic.outputDomains p f = some [scalar .rc, scalar .field]
  /-- Complete symbolic validation of every combination of branches. -/
  all : ∀ bs ∈ shapes cs, Checked (plan c o bs) p c cert md r f

/-- The finite checker supplies a proof on the entire field domain. -/
def verify (fn : SFunc) (cs : List (Width × Int)) (accepted : Automatic.check p c cert md = .ok r) :
    Except String (Σ' o : Nat, Bound o cs p c cert md r fn) := do
  let some ⟨o, _⟩ := Automatic.entryOf p cert fn | throw "conversion entry"
  let ⟨ins⟩ ← ProgramProof.verify (Automatic.inputDomains p fn = some SignedConv.domains)
    "conversion argument type"
  let ⟨outs⟩ ← ProgramProof.verify
    (Automatic.outputDomains p fn = some [scalar .rc, scalar .field]) "conversion result type"
  let ⟨all⟩ ← ProgramProof.each (fun bs => Checked (plan c o bs) p c cert md r fn)
    (fun bs => SymbolicTrace.verify (plan c o bs) fn accepted) (shapes cs)
  return ⟨o, ins, outs, all⟩

/-- Every field operand, including both endpoints of every interval, gives the
source result and a decoded execution through the outer return. -/
theorem Bound.run (b : Bound o cs p c cert md r f) (x : Felt) :
    ∃ t, Automatic.Execution p c cert md f (SignedConv.args x) (image c o x cs)
      (steps (blocks x cs)) (result x cs) r o t := by
  have ha : values (valuation x) (plan c o (blocks x cs)).args = SignedConv.args x := by
    simp [plan, values, SignedConv.args, operand, num, Term.eval, valuation]
  have hv : values (valuation x) (plan c o (blocks x cs)).result = result x cs := by
    have out := output_eval x cs none
    simp only [Option.map_none, Option.getD_none] at out
    simp [plan, values, result, num, Term.eval, used_eq, out, total]
  have checked := (b.all _ (covered x cs)).run (valuation x) (valid x cs)
  rw [ha, hv] at checked
  exact checked (SignedConv.admissible b.inputs x)

end HairyCairoChecker.Source.SignedSums
