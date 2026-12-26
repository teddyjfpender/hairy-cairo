import HairyCairoSpec.Cairo.Equal
import HairyCairoChecker.SourceSierra.Fees.Routes
import HairyCairoChecker.SourceSierra.Transfer.Interface

/-!
# The payment interface

Connect the five user arguments of the source to the corresponding entry in
the Sierra program. The range-check base remains arbitrary. At a return the
result type must expose three user cells inside a corelib panic result.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open CairoFee128 (Request Word Policy)
open Transfer (typeAt cell)

open HairyCairoSpec
open HairyCairoChecker.V1.Target (isRc isGas Input)

private def unsigned : Cairo.IntTy := ⟨false, .w128⟩
private def word : Cairo.Ty := .int unsigned

/-- By-value u128 arguments in the order payer, recipient, collector, amount, fee. -/
def invocation (r : Request) : Cairo.Invocation :=
  ⟨0, [.int unsigned r.payer.val, .int unsigned r.recipient.val, .int unsigned r.collector.val,
    .int unsigned r.amount.val, .int unsigned r.fee.val], [], 0⟩

/-- One source entry with the complete input and result signature. -/
def signature (d : Cairo.Decl) : Prop :=
  d.entry = true ∧ d.args = [word,word,word,word,word] ∧ d.refs = [] ∧ d.out = .tup [word,word,word]

instance (d : Cairo.Decl) : Decidable (signature d) := by
  unfold signature; infer_instance

private def slot (i : Nat) : Cairo.Expr := .place ⟨i,[]⟩
private def add (x y : Nat) : Cairo.Expr := .prim (.ar .add unsigned) [slot x,slot y]
private def sub (x y : Nat) : Cairo.Expr := .prim (.ar .sub unsigned) [slot x,slot y]

/-- The resolved source body. Slots zero through four are the five
arguments. The first let binds slot five and the next binds slot six.
Two failing subtractions can have identical public panic data, so check
the order separately from comparing the public outcomes. -/
def formula : Policy → Cairo.Expr
  | .split =>
    .letE word (sub 0 3) (.letE word (sub 3 4) (.tuple [slot 5,add 1 6,add 2 4]))
  | .surcharge =>
    .letE word (add 3 4) (.tuple [sub 0 5,add 1 3,add 2 4])

/-- The parsed bytes give exactly the requested typed calculation. -/
def File (k : Policy) (src : ByteArray) : Prop :=
  ∃ d, Cairo.read src = .ok [d] ∧ signature d ∧ d.body = formula k

/-- Declaration positions describe this lowering. The type IDs in the
original parameter and result lists can be sparse. -/
def layout (p : V1.Sierra) (f : SFunc) : Prop :=
  f.entry = 0 ∧
  f.params = [(0,typeAt p 10),(1,typeAt p 0),(2,typeAt p 0),(3,typeAt p 0),
    (4,typeAt p 0),(5,typeAt p 0)] ∧
  f.rets = [typeAt p 10,typeAt p 9] ∧
  isRc p (typeAt p 10) = true ∧ isRc p (typeAt p 0) = false ∧ isRc p (typeAt p 9) = false ∧
  isGas p (typeAt p 10) = false ∧ isGas p (typeAt p 9) = false ∧
  valueSize p .family f (typeAt p 9) = some 3

instance (p : V1.Sierra) (f : SFunc) : Decidable (layout p f) := by
  unfold layout; infer_instance

private theorem typed (x : Word) : word.has (.int unsigned x.val) = true := by
  change (true && decide (0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ (2^128 : Nat) - (1 : Int))) = true
  rw [Bool.true_and]
  exact decide_eq_true (by omega)

private theorem place {p : V1.Sierra} {f : SFunc} (shape : layout p f)
    (I : Input p) (same : I.f = f) {rc : Nat} (base : I.rc = rc) {r : Request}
    (args : ((I.f.params.map Prod.snd).zip I.args).filterMap
      (fun x => if isRc p x.1 then none else some x.2) =
        [[cell r.payer],[cell r.recipient],[cell r.collector],[cell r.amount],[cell r.fee]]) :
    I.args = arguments (Felt.ofNat' rc) r := by
  obtain ⟨_, ps, _, range, user, _⟩ := shape
  have first := I.placed 0 (typeAt p 10) (by rw [same,ps]; rfl) range
  have size : I.args.length = 6 := by
    obtain ⟨ins, dom, types⟩ := I.typed
    rw [types.length, Automatic.inputDomains_length dom, same, ps]; rfl
  rw [base] at first
  rw [same,ps] at args
  generalize I.args = vals at args first size ⊢
  rcases vals with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨g,_ | rest⟩⟩⟩⟩⟩⟩ <;> first | cases size | skip
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.filterMap_cons, range, user, Bool.false_eq_true, ite_true, ite_false,
    List.filterMap_nil, List.cons.injEq] at args
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := args
  rw [Option.some.inj first]; rfl

/-- The inputs of the checked source and of the actual Sierra invocation agree. -/
theorem linked {p : V1.Sierra} {f : SFunc} {src : ByteArray} {k : Policy} (file : File k src)
    (fn : p.funcs[0]? = some f) (shape : layout p f) (L : Link p src [(0,0)])
    (rc : Fin (2^63)) (r : Request) :
    ∃ j : Call src, j.1.val = invocation r ∧ j.2.val = rc.val ∧ (L.place j).f = f ∧
      (L.place j).args = arguments (Felt.ofNat' rc.val) r := by
  obtain ⟨d, read, ⟨entry, params, refs, _⟩, _⟩ := file
  have legal : Cairo.Program.admits [d] .unmetered (invocation r) = true := by
    apply admits_iff.mpr
    refine ⟨d,rfl,entry,?_,?_,rfl⟩
    · rw [params]
      simp only [invocation, Cairo.Ty.hasAll, typed, Bool.true_and]
    · rw [refs]; rfl
  let j : Call src := ⟨⟨invocation r, [d], read, legal⟩, rc.val, rc.isLt⟩
  obtain ⟨k, pos, atK⟩ := L.entry j
  have zero : k = 0 := Option.some.inj pos.symm
  rw [zero,fn] at atK
  have same := Option.some.inj atK.symm
  refine ⟨j,rfl,rfl,same,place shape (L.place j) same (L.base j) ?_⟩
  rw [L.args]
  have known : declOf src j.1.val = d := by
    change declOf src (invocation r) = d
    rw [declOf,read]; rfl
  rw [known,userArgs,params,refs]
  change [[Felt.ofInt r.payer.val],[Felt.ofInt r.recipient.val],[Felt.ofInt r.collector.val],
    [Felt.ofInt r.amount.val],[Felt.ofInt r.fee.val]] = _
  simp only [Felt.ofInt_natCast,cell]

end HairyCairoChecker.V1.SourceSierra.Fees
