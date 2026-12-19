import HairyCairoSpec.Math.WordWitness
import HairyCairoSpec.Refine.MathBounded
import HairyCairoSpec.Refine.Libfuncs.Words

/-! # Exact raw word production and checked settlement

The producer alone is nondeterministic. Every tuple satisfying the modular
equation has a standalone execution. Four actual verifier exits suffice to
recover the unique ordered split. These local frames make no claim about
placement of the verifiers in a caller.
-/

namespace HairyCairoSpec.Refine.MathWordWitness

open HairyCairoSpec.Math.WordWitness Sierra Casm MathUnsigned

variable {x : Felt} {w : Words PRIME} {xs : List Sierra.Value} {a : Answer}

/-- Branch zero returns four separate linear guarantee tokens. -/
def answer (z : Words PRIME) : Answer := ⟨0, [[z.a],[z.b],[z.c],[z.d]]⟩

/-- Canonical mathematical decomposition at the Cairo modulus. -/
def canonical (v : Felt) := Math.WordWitness.split (by decide : 2^128 ≤ PRIME) v

private def radix := Felt.ofInt (2^32)
private def quotient2 (z : Words PRIME) := z.d * radix + z.c
private def quotient1 (z : Words PRIME) := quotient2 z * radix + z.b
private def packed (z : Words PRIME) := quotient1 z * radix + z.a

theorem packed_iff : x = packed w ↔ Raw x w := by
  rw [Fin.ext_iff]
  simp only [Raw, upper, packed, quotient1, quotient2, Felt.val_mul, Felt.val_add,
    show radix.val = 2^32 by decide, Nat.mod_mul_mod, Nat.mod_add_mod]

/-- Parse all and only the permitted input and output shapes. -/
def decode : List Sierra.Value → Answer → Option (Felt × Words PRIME)
  | [[v]], ⟨0, [[a],[b],[c],[d]]⟩ => some (v, ⟨a,b,c,d⟩)
  | _, _ => none

theorem decode_iff : decode xs a = some (x,w) ↔ xs = [[x]] ∧ a = answer w := by
  constructor
  · unfold decode
    split <;> intro h <;> cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Include the actual u128 precondition before testing the equation.
Every residue is allowed as a candidate token. -/
def allows (vals : List Sierra.Value) (out : Answer) : Bool :=
  (decode vals out).any fun (v,z) => decide (v.val < 2^128 ∧ Raw v z)

theorem allows_iff : allows xs a ↔
    ∃ v z, xs = [[v]] ∧ a = answer z ∧ v.val < 2^128 ∧ Raw v z := by
  simp only [allows, Option.any_eq_true, Prod.exists, decode_iff, decide_eq_true_eq, and_assoc]

/-- This equivalence is for the original, unstrengthened Sierra relation. -/
theorem raw_iff : allows xs a ↔ wordWitness.pre xs ∧ wordWitness.rel a.branch xs a.outputs := by
  rw [allows_iff]
  constructor
  · rintro ⟨v,z,rfl,rfl,hv,eq⟩
    exact ⟨⟨v,rfl,hv⟩, rfl, v, z.a, z.b, z.c, z.d, rfl, rfl, packed_iff.mpr eq⟩
  · rintro ⟨⟨v,rfl,hv⟩, br, y, lo, b, c, d, same, cells, eq⟩
    cases same
    exact ⟨v,⟨lo,b,c,d⟩,rfl, by cases a; simp_all [answer],hv,packed_iff.mp eq⟩

/-- The independent answer is exact for the strong relation alone. -/
theorem exact_split (hx : x.val < 2^128) :
    Exact guaranteedWords [[x]] (answer (canonical x)) := by
  obtain ⟨⟨ha,hb,hc,hd⟩, eq⟩ := split_spec (by decide : 2^128 ≤ PRIME) hx
  let z := canonical x
  exact ⟨⟨x,rfl,hx⟩, Nat.zero_lt_one,
    ⟨rfl,x,z.a,z.b,z.c,z.d,rfl,rfl,ha,hb,hc,hd,eq⟩, guaranteedWords_det⟩

/-- Successful verification of this very token by the actual compiled
consumer, with its ordinary range-check hypotheses. -/
def Verified (v : Felt) : Prop :=
  ∃ rs c mem s t n p, verifyU32Impl rs = some c ∧
    c.Setting verifyU32 rs mem s [[p],[v]] ∧
    RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc

theorem verified_iff : Verified x ↔ x.val < 2^32 := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,built,setting,run,exit⟩
    exact MathBounded.verified built setting run exit
  · intro small
    obtain ⟨c,built,mem,t,n,run,exit,ok⟩ := MathBounded.verify_constructed small
    exact ⟨_,c,mem,_,t,n,LocalWitness.pointer,built,ok _ ⟨_,_,rfl⟩,run,exit⟩

/-- All four tokens have a terminating verification precisely for the
unique mathematical split. Verification is never inferred at a use site. -/
theorem settlement (hx : x.val < 2^128) (h : Raw x w) :
    Verified w.a ∧ Verified w.b ∧ Verified w.c ∧ Verified w.d ↔ w = canonical x := by
  simp only [verified_iff]
  exact canonical_iff (by decide) hx h


variable {rs : List RefExpr} {c : Compiled} {mem : Memory} {s t : Registers} {n : Nat}

private def branch : BranchImpl :=
  ⟨.fallthrough,9,7,[[.deref ⟨.ap,-4⟩],[.deref ⟨.ap,-3⟩],[.deref ⟨.ap,-2⟩],[.deref ⟨.ap,-1⟩]]⟩

private theorem layout (h : wordWitnessImpl rs = some c) :
    c.branches = [branch] ∧ c.size = 11 := by
  unfold wordWitnessImpl at h
  split at h <;> try contradiction
  dsimp only [reserved] at h
  split at h <;> cases h
  exact ⟨rfl,rfl⟩

/-- Four distinct addresses in producer order, indexed from the original AP. -/
def Stored (m : Memory) (start : Registers) (z : Words PRIME) : Prop :=
  m (start.ap + 5) = some z.a ∧ m (start.ap + 6) = some z.b ∧
    m (start.ap + 7) = some z.c ∧ m (start.ap + 8) = some z.d

private theorem physical (ap : t.ap = s.ap + 9)
    (outputs : evalRefs mem t branch.outs = some (answer w).outputs) : Stored mem s w := by
  simp [branch,answer,evalRefs,RefExpr.eval,CellExpr.eval,List.mapM_cons,Option.bind_eq_some_iff,
    CellRef.read,CellRef.addr,Registers.base,addr,ap] at outputs
  obtain ⟨⟨i,⟨_,hi⟩,a⟩,⟨j,⟨_,hj⟩,b⟩,⟨k,⟨_,hk⟩,e⟩,⟨l,⟨_,hl⟩,d⟩⟩ := outputs
  unfold Stored
  rw [show s.ap + 5 = i by omega, show s.ap + 6 = j by omega,
    show s.ap + 7 = k by omega, show s.ap + 8 = l by omega]
  exact ⟨a,b,e,d⟩

/-- Full effect, including original operand, result references, physical
token positions, exit registers and exact execution count. -/
def Corresponds (code : Compiled) (m : Memory) (start stop : Registers) (k : Nat)
    (v : Felt) (z : Words PRIME) : Prop :=
  code.Outcome wordWitness m start stop k [[v]] 0 (answer z).outputs ∧
    Stored m start z ∧ stop.pc = start.pc + 11 ∧ stop.ap = start.ap + 9 ∧
    stop.fp = start.fp ∧ k = 7

/-- All implementations and all exiting traces satisfy the raw law. -/
theorem all_exits (built : wordWitnessImpl rs = some c)
    (setting : c.Setting wordWitness rs mem s [[x]])
    (run : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ z, Raw x z ∧ Corresponds c mem s t n x z := by
  obtain ⟨b,ys,o⟩ := wordWitnessImpl_sound built mem s t n _ setting run exit
  have allowed := (raw_iff (a := ⟨b,ys⟩)).mpr
    ⟨setting.typed, by obtain ⟨_,_,_,_,_,_,_,rel⟩ := o; exact rel⟩
  obtain ⟨_,z,h,eq,_,raw⟩ := allows_iff.mp allowed
  cases h
  cases eq
  refine ⟨z,raw,o,?_⟩
  obtain ⟨br,found,pc,ap,fp,time,outputs,_⟩ := o
  obtain ⟨bs,len⟩ := layout built
  rw [bs] at found
  cases found
  exact ⟨physical ap outputs, by simpa [branch,Exit.pc,len] using pc,ap,fp,time⟩


open LocalWitness

/-- Single u128 dereference. No consumer pointer or RC assumption is needed. -/
def refs : List RefExpr := [[.deref ⟨.fp,1⟩]]

private def producer := (wordWitnessImpl refs).get (by decide)

-- Reserve products at 67..69. The quotients are 70 and 71. The candidate
-- tokens occupy 72..75, and the input at 65 is the reconstructed residue.
private def machine (z : Words PRIME) : Memory :=
  image producer.code [packed z,0,quotient1 z * radix,quotient2 z * radix,z.d * radix,
    quotient1 z,quotient2 z,z.a,z.b,z.c,z.d] []

private def final : Registers := ⟨11,76,64⟩

-- Fetch, decode, address calculations and all three register updates reduce
-- on the actual registry bytes. Each equality follows from the chosen cells.
local macro "instruction " i:num " pc " pos:num " at " a:num ", " b:num ", " c:num
    " with " values:term " asserting " proof:term : term =>
  `(Step.mk (w := Felt.ofInt (wordsOf producer.code)[$pos]) (i := producer.code[$i].repr.1)
    (o := $values) (dstA := $a) (op0A := $b) (op1A := $c)
    rfl rfl trivial (by rfl) (by rfl) rfl rfl (by rfl) rfl rfl $proof rfl rfl rfl)

private theorem trace (z : Words PRIME) :
    RunIn (machine z) (InRange start.pc producer.size) 7 start final := by
  refine .step (t := ⟨2,70,64⟩) (by decide) ?_ ?_
  · exact instruction 0 pc 0 at 63,63,1 with ⟨0,0,3,some 3⟩ asserting trivial
  refine .step (t := ⟨4,71,64⟩) (by decide) ?_ ?_
  · exact instruction 1 pc 2 at 67,70,3 with
      ⟨quotient1 z * radix,quotient1 z,radix,some (quotient1 z * radix)⟩ asserting rfl
  refine .step (t := ⟨5,72,64⟩) (by decide) ?_ ?_
  · exact instruction 2 pc 4 at 65,67,72 with
      ⟨packed z,quotient1 z * radix,z.a,some (packed z)⟩ asserting rfl
  refine .step (t := ⟨7,73,64⟩) (by decide) ?_ ?_
  · exact instruction 3 pc 5 at 68,71,6 with
      ⟨quotient2 z * radix,quotient2 z,radix,some (quotient2 z * radix)⟩ asserting rfl
  refine .step (t := ⟨8,74,64⟩) (by decide) ?_ ?_
  · exact instruction 4 pc 7 at 70,68,73 with
      ⟨quotient1 z,quotient2 z * radix,z.b,some (quotient1 z)⟩ asserting rfl
  refine .step (t := ⟨10,75,64⟩) (by decide) ?_ ?_
  · exact instruction 5 pc 8 at 69,75,9 with
      ⟨z.d * radix,z.d,radix,some (z.d * radix)⟩ asserting rfl
  refine .step (by decide) ?_ (.done _)
  exact instruction 6 pc 10 at 71,69,74 with
    ⟨quotient2 z,z.d * radix,z.c,some (quotient2 z)⟩ asserting rfl

/-- A complete standalone execution producing the specified tuple. -/
def Realized (v : Felt) (z : Words PRIME) : Prop :=
  ∃ code m t n, wordWitnessImpl refs = some code ∧ code.Setting wordWitness refs m start [[v]] ∧
    RunIn m (InRange start.pc code.size) n start t ∧ ¬ InRange start.pc code.size t.pc ∧
    Corresponds code m start t n v z

/-- Every raw member has an execution, including those a later consumer rejects. -/
theorem constructed (hx : x.val < 2^128) (eq : Raw x w) : Realized x w := by
  rw [packed_iff.mpr eq] at hx ⊢
  refine ⟨producer,machine w,final,7,rfl,
    ⟨?_,by decide,by decide,by decide,rfl,⟨_,rfl,hx⟩,?_,fun _ => rfl⟩,
    trace w,by decide,⟨branch,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,
    ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi
    have small : i < 64 := Nat.lt_of_lt_of_le hi (by decide)
    simp [machine,image,small,start,List.getElem?_eq_getElem hi]
  · intro cell k h
    cases h
  · exact ⟨rfl,_,w.a,w.b,w.c,w.d,rfl,rfl,rfl⟩

theorem realized_iff : Realized x w ↔ x.val < 2^128 ∧ Raw x w := by
  constructor
  · rintro ⟨_,_,_,_,_,setting,_,_,⟨_,_,_,_,_,_,_,rel⟩,_⟩
    obtain ⟨_,e,hx⟩ := setting.typed
    cases e
    obtain ⟨_,_,_,_,_,_,eq,outputs,law⟩ := rel
    cases eq
    simp only [answer,List.cons.injEq,and_true] at outputs
    obtain ⟨rfl,rfl,rfl,rfl⟩ := outputs
    exact ⟨hx,packed_iff.mp law⟩
  · exact fun h => constructed h.1 h.2

/-- Read one candidate residue in the same order as the physical return slots. -/
def lane (z : Words PRIME) (i : Fin 4) := [z.a,z.b,z.c,z.d][i.val]'i.isLt

-- The first three cases cancel one high word against the preceding residue.
-- The last reconstructs PRIME itself, using PRIME ≡ 1 (mod 2^96).
private def invalid (i : Fin 4) : Words PRIME :=
  let debt := Felt.ofNat' (PRIME - 2^32)
  match i.val with
  | 0 => ⟨debt,1,0,0⟩
  | 1 => ⟨0,debt,1,0⟩
  | 2 => ⟨0,0,debt,1⟩
  | _ => ⟨1,0,0,Felt.ofNat' ((PRIME - 1) / 2^96)⟩

/-- Every one of the four checks is necessary. For any omitted index there
is a returning raw witness that passes exactly the other three checks. -/
theorem each_required (i : Fin 4) :
    ∃ z, Realized 0 z ∧ z ≠ canonical 0 ∧ ∀ j : Fin 4, Verified (lane z j) ↔ j ≠ i := by
  have table : ∀ i : Fin 4, Raw 0 (invalid i) ∧ invalid i ≠ canonical 0 ∧
      ∀ j : Fin 4, (lane (invalid i) j).val < 2^32 ↔ j ≠ i := by decide +kernel
  obtain ⟨eq,ne,slots⟩ := table i
  exact ⟨_,constructed (by decide) eq,ne,fun j => verified_iff.trans (slots j)⟩

/-- Even zero admits a returned, invalid raw witness. The first verifier
would fail, as required. -/
theorem not_unique : ∃ z, Realized 0 z ∧ z ≠ canonical 0 ∧ ¬ Verified z.a := by
  obtain ⟨z,ran,bad,checks⟩ := each_required 0
  exact ⟨z,ran,bad,fun h => (checks 0).mp h rfl⟩

end HairyCairoSpec.Refine.MathWordWitness
