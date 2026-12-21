import HairyCairoSpec.Casm.Step
import HairyCairoSpec.Refine.Field

/-! # Concretization of symbolic CASM steps

The verifier holds a finite image of expressions and an explicit list
of path conditions. Every accepted step specializes to the existing
decoded CPU relation for every valuation satisfying those conditions.
A later source proof must discharge the conditions on its entire input
domain. No result is obtained by sampling valuations or trusting hints.
-/

namespace HairyCairoSpec.Refine.Symbolic

open Casm

/-- A valuation assigns field elements to operand and witness symbols. -/
abbrev Valuation := Nat → Felt

/-- Field expressions in the input and intermediate witness values. -/
inductive Term where
  /-- A fixed field element, including a signed code word after embedding. -/
  | lit (x : Felt)
  /-- An input or intermediate value supplied by the source proof. -/
  | atom (i : Nat)
  /-- Ordinary Cairo addition. -/
  | plus (x y : Term)
  /-- A difference used to discharge a reversed addition assertion. -/
  | minus (x y : Term)
  /-- Ordinary Cairo multiplication. -/
  | times (x y : Term)
  deriving DecidableEq, Repr

/-- Instantiate an expression in the actual Cairo field. -/
def Term.eval (e : Valuation) : Term → Felt
  | .lit x => x
  | .atom i => e i
  | .plus x y => x.eval e + y.eval e
  | .minus x y => x.eval e - y.eval e
  | .times x y => x.eval e * y.eval e

/-- Only checked concrete operands may control register addresses and jumps. -/
def Term.fixed (x : Term) : Option {v : Felt // ∀ e, x.eval e = v} :=
  match x with
  | .lit z => some ⟨z,fun _ => rfl⟩
  | _ => none

/-- Fold static pointer arithmetic and cancel actual reversed subtractions. -/
def Term.add (x y : Term) : Term :=
  match x,y with
  | .lit a,.lit b => .lit (a+b)
  | .minus a b,c => if b = c then a else .plus x y
  | _,_ => .plus x y

theorem Term.eval_add (e : Valuation) (x y : Term) :
    (x.add y).eval e = x.eval e + y.eval e := by
  unfold add
  split
  · rfl
  · split
    · rename_i h
      subst h
      exact (CairoPrime.sub_add _ _).symm
    · rfl
  · rfl

/-- Explicit conditions for unresolved arithmetic, branches and builtin cells. -/
inductive Fact where
  /-- Field equality imposed by an assertion or a zero-test. -/
  | same (x y : Term)
  /-- Nonzero operand of a taken conditional branch. -/
  | nonzero (x : Term)
  /-- This actual column is a 128-bit natural. -/
  | small (x : Term)
  deriving DecidableEq, Repr

/-- No assumptions about a symbolic value are implicit. -/
def Fact.Holds (e : Valuation) : Fact → Prop
  | .same x y => x.eval e = y.eval e
  | .nonzero x => x.eval e ≠ 0
  | .small x => (x.eval e).val < 2^128

/-- A later source proof must prove every fact for its chosen valuation. -/
def Valid (facts : List Fact) (e : Valuation) : Prop :=
  ∀ f ∈ facts, f.Holds e

/-- The immutable image and the list of all remaining semantic conditions. -/
structure Image where
  /-- All actual memory cells, starting at address zero. -/
  cells : Array Term
  /-- Equality, branch and range obligations. -/
  facts : List Fact

/-- Finite frame concretization uses the same order and address zero. -/
def Image.render (m : Image) (e : Valuation) := m.cells.map (Term.eval e)

/-- Memory outside the finite image is total. Symbolic reads are strictly
inside that image, even when the absent value would have been zero. -/
def Image.memory (m : Image) (e : Valuation) : Memory :=
  fun i => some ((m.render e)[i]?.getD 0)

theorem Image.read {m : Image} {i : Nat} {x : Term}
    (h : m.cells[i]? = some x) (e : Valuation) : m.memory e i = some (x.eval e) := by
  simp [memory,render,h]

-- Fully concrete arithmetic can occur inside an otherwise symbolic trace.
-- In particular, hashing an address includes constant limb reconstruction.
private def constantProduct (x y : Term) :
    Option (PLift (∀ e, x.eval e = y.eval e)) :=
  match x,y with
  | .times (.lit a) (.lit b),.lit c =>
    if h : a*b = c then some ⟨fun _ => h⟩ else none
  | _,_ => none

/-- A condition requires exact matching, checked computation or an explicit fact. -/
def Image.equal (m : Image) (x y : Term) :
    Option (PLift (∀ e, Valid m.facts e → x.eval e = y.eval e)) :=
  if h : x = y then some ⟨fun e _ => congrArg (Term.eval e) h⟩
  else if h : Fact.same x y ∈ m.facts then some ⟨fun _ valid => valid _ h⟩
  else if h : Fact.same y x ∈ m.facts then some ⟨fun _ valid => (valid _ h).symm⟩
  else do
    let ⟨eq⟩ ← constantProduct x y
    return ⟨fun e _ => eq e⟩

/-- A complete checked decision for one zero-test. Unresolved tests fail closed. -/
def Image.zero (m : Image) (x : Term) :
    Option {b : Bool // ∀ e, Valid m.facts e → (x.eval e = 0 ↔ b = true)} :=
  if h : Fact.nonzero x ∈ m.facts then
    some ⟨false,fun _ valid => ⟨fun eq => (valid _ h eq).elim,fun bad => by contradiction⟩⟩
  else if h : Fact.same x (.lit 0) ∈ m.facts then
    some ⟨true,fun _ valid => ⟨fun _ => rfl,fun _ => valid _ h⟩⟩
  else do
    let ⟨z,constant⟩ ← x.fixed
    return ⟨decide (z = 0),fun e _ => by rw [constant e,decide_eq_true_eq]⟩

/-- The exact field computation performed by the decoded instruction. -/
def compute (r : Res) (x y : Term) : Option Term :=
  match r with
  | .op1 => some y
  | .add => some (x.add y)
  | .mul => some (.times x y)
  | .unconstrained => none

theorem compute_eval (r : Res) (x y : Term) (e : Valuation) :
    (compute r x y).map (Term.eval e) = computeRes r (x.eval e) (y.eval e) := by
  cases r <;> simp [compute,computeRes,Term.eval,Term.eval_add]

/-- All three symbolic operand values and their derived result. -/
def operands (i : Instruction) (x y z : Term) (e : Valuation) : Operands :=
  ⟨x.eval e,y.eval e,z.eval e,(compute i.res y z).map (Term.eval e)⟩

/-- Resolve addressing using the actual fixed pointer whenever op0 supplies it. -/
def address (i : Instruction) (s : Registers) (y : Term) :
    Option {a : Nat // ∀ e, op1Address i s (y.eval e) = some a} := do
  if h : i.op1Addr = .op0 then
    let ⟨v,hv⟩ ← y.fixed
    let ⟨a,ha⟩ ← (op1Address i s v).attach
    return ⟨a, fun e => by rw [hv e]; exact ha⟩
  else
    let ⟨a,ha⟩ ← (op1Address i s 0).attach
    return ⟨a, fun e => by
      cases hi : i.op1Addr <;> simp [hi,op1Address,op1AddressOf] at h ha ⊢ <;> exact ha⟩

/-- Prove a fixed result for an instruction computing a jump or allocation. -/
def fixedResult (i : Instruction) (x y z : Term) :
    Option {v : Felt // ∀ e, (operands i x y z e).res = some v} := do
  let ⟨r,hr⟩ ← (compute i.res y z).attach
  let ⟨v,hv⟩ ← r.fixed
  return ⟨v,fun e => by simp [operands,hr,hv e]⟩

/-- Verify the assertion, including both link words of a call. -/
def Image.asserts (m : Image) (i : Instruction) (s : Registers) (x y z : Term) :
    Option (PLift (∀ e, Valid m.facts e → opcodeHolds i s (operands i x y z e))) := do
  match h : i.opcode with
  | .assertEq =>
    let ⟨r,hr⟩ ← (compute i.res y z).attach
    let ⟨eq⟩ ← m.equal r x
    return ⟨fun e valid => by simp [opcodeHolds,h,operands,hr,eq e valid]⟩
  | .call =>
    let ⟨dst⟩ ← m.equal x (.lit (Felt.ofNat' s.fp))
    let ⟨op0⟩ ← m.equal y (.lit (Felt.ofNat' (s.pc+i.size)))
    return ⟨fun e valid => by
      simp only [opcodeHolds,h,operands]
      exact ⟨dst e valid,op0 e valid⟩⟩
  | .nop | .ret => return ⟨fun _ _ => by simp [opcodeHolds,h]⟩

/-- Resolve the branch while preserving the concrete instruction's PC update. -/
def Image.pc (m : Image) (i : Instruction) (s : Registers) (x y z : Term) :
    Option {a : Nat // ∀ e, Valid m.facts e → nextPc i s (operands i x y z e) = some a} := do
  match h : i.pcUpdate with
  | .regular => return ⟨s.pc+i.size,fun _ _ => by simp [nextPc,h]⟩
  | .jump =>
    let ⟨w,hw⟩ ← fixedResult i x y z
    return ⟨w.val,fun e _ => by simp [nextPc,h,hw e]⟩
  | .jumpRel =>
    let ⟨w,hw⟩ ← fixedResult i x y z
    return ⟨(s.pc+w.val)%PRIME,fun e _ => by simp [nextPc,h,hw e]⟩
  | .jnz =>
    let ⟨b,hb⟩ ← m.zero x
    let ⟨w,hw⟩ ← z.fixed
    return ⟨if b then s.pc+i.size else (s.pc+w.val)%PRIME,
      fun e valid => by simp [nextPc,h,operands,hb e valid,hw e]⟩

/-- The result is needed only when AP moves by a computed amount. -/
def ap (i : Instruction) (s : Registers) (x y z : Term) :
    Option {a : Nat // ∀ e, nextAp i s (operands i x y z e) = some a} := do
  match h : i.apUpdate with
  | .regular => return ⟨s.ap, fun _ => by simp [nextAp,h]⟩
  | .add1 => return ⟨s.ap+1, fun _ => by simp [nextAp,h]⟩
  | .add2 => return ⟨s.ap+2, fun _ => by simp [nextAp,h]⟩
  | .add =>
    let ⟨w,hw⟩ ← fixedResult i x y z
    return ⟨(s.ap+w.val)%PRIME,fun e => by simp [nextAp,h,hw e]⟩

/-- Returning requires a fixed frame link. -/
def fp (i : Instruction) (s : Registers) (x y z : Term) :
    Option {a : Nat // ∀ e, nextFp i s (operands i x y z e) = a} := do
  match h : i.opcode with
  | .call => return ⟨s.ap+2,fun _ => by simp [nextFp,h]⟩
  | .ret =>
    let ⟨w,hw⟩ ← x.fixed
    return ⟨w.val,fun e => by simp [nextFp,h,operands,hw e]⟩
  | .nop | .assertEq => return ⟨s.fp,fun _ => by simp [nextFp,h]⟩

/-- Verify one decoded base instruction and obtain a single successor
valid for every specialization satisfying the listed facts. -/
def Image.hop (m : Image) (s : Registers) :
    Option {u : Registers // ∀ e, Valid m.facts e → Step (m.memory e) s u} := do
  let ⟨f,hf⟩ ← m.cells[s.pc]?.attach
  let ⟨w,hw⟩ ← f.fixed
  let ⟨i,hi⟩ ← (Casm.decode w.val).attach
  if he : i.opcodeExtension = .stone then
    let ⟨d,hd⟩ ← (addr (s.base i.dstRegister) i.off0.val).attach
    let ⟨a,ha⟩ ← (addr (s.base i.op0Register) i.off1.val).attach
    let ⟨x,hx⟩ ← m.cells[d]?.attach
    let ⟨y,hy⟩ ← m.cells[a]?.attach
    let ⟨b,hb⟩ ← address i s y
    let ⟨z,hz⟩ ← m.cells[b]?.attach
    let ⟨ho⟩ ← m.asserts i s x y z
    let ⟨u,hp⟩ ← m.pc i s x y z
    let ⟨v,hq⟩ ← ap i s x y z
    let ⟨l,hl⟩ ← fp i s x y z
    return ⟨⟨u,v,l⟩,fun e valid =>
      .mk (o := operands i x y z e)
        ((m.read hf e).trans (congrArg some (hw e))) hi
        (by simp [extensionHolds, he]) hd ha (m.read hx e) (m.read hy e)
        (hb e) (m.read hz e) (by simp [vmRes,he,operands,compute_eval])
        (ho e valid) (hp e valid) (hq e) (hl e)⟩
  else none

end HairyCairoSpec.Refine.Symbolic
