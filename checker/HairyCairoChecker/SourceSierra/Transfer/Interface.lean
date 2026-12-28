import HairyCairoChecker.SourceSierra.Transfer.Runs
import HairyCairoChecker.SourceSierra.Check

/-!
# The transfer interface

Connect the three user arguments of the source to the corresponding entry in
the Sierra program. The range-check base remains arbitrary. At a return the
result type must expose two user cells inside a corelib panic result.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open HairyCairoSpec
open HairyCairoChecker.V1.Target (isRc isGas Input)

private def unsigned : Cairo.IntTy := ⟨false, .w128⟩
private def word : Cairo.Ty := .int unsigned

/-- By-value u128 arguments in the order payer, payee, amount. -/
def invocation (x y z : Word) : Cairo.Invocation :=
  ⟨0, [.int unsigned x.val, .int unsigned y.val, .int unsigned z.val], [], 0⟩

/-- One source entry with the complete input and result signature. -/
def signature (d : Cairo.Decl) : Prop :=
  d.entry = true ∧ d.args = [word,word,word] ∧ d.refs = [] ∧ d.out = .tup [word,word]

instance (d : Cairo.Decl) : Decidable (signature d) := by
  unfold signature; infer_instance

/-- The parsed bytes consist of one declaration. -/
def File (src : ByteArray) : Prop :=
  ∃ d, Cairo.read src = .ok [d] ∧ signature d

/-- The supplied Sierra ID at a declaration position. The representation
check establishes the number of declarations before using this layout. -/
def typeAt (p : V1.Sierra) (i : Nat) : Nat :=
  ((p.types[i]?).map Prod.fst).getD 0

/-- Declaration positions describe this lowering. The type IDs in the
original parameter and result lists can be sparse. -/
def layout (p : V1.Sierra) (f : SFunc) : Prop :=
  f.entry = 0 ∧
  f.params = [(0,typeAt p 10),(1,typeAt p 0),(2,typeAt p 0),(3,typeAt p 0)] ∧
  f.rets = [typeAt p 10,typeAt p 9] ∧
  isRc p (typeAt p 10) = true ∧ isRc p (typeAt p 0) = false ∧ isRc p (typeAt p 9) = false ∧
  isGas p (typeAt p 10) = false ∧ isGas p (typeAt p 9) = false ∧
  valueSize p .family f (typeAt p 9) = some 2

instance (p : V1.Sierra) (f : SFunc) : Decidable (layout p f) := by
  unfold layout; infer_instance

/-- A word is a value of the parameter type. -/
theorem word_typed (x : Word) : Cairo.Ty.has (.int ⟨false, .w128⟩) (.int ⟨false, .w128⟩ x.val) = true := by
  change (true && decide (0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ (2^128 : Nat) - (1 : Int))) = true
  rw [Bool.true_and]
  exact decide_eq_true (by omega)

/-- The call of the only function of a source with one declaration. -/
theorem called {p : V1.Sierra} {f : SFunc} {src : ByteArray} {d : Cairo.Decl} {i : Cairo.Invocation}
    (read : Cairo.read src = .ok [d]) (first : i.entry = 0) (entry : d.entry = true)
    (args : Cairo.Ty.hasAll d.args i.args = true) (refs : Cairo.Ty.hasAll d.refs i.refs = true)
    (gas : i.gas = 0) (fn : p.funcs[0]? = some f) (L : Link p src [(0,0)]) (rc : Fin (2^63)) :
    ∃ j : Call src, j.1.val = i ∧ j.2.val = rc.val ∧ (L.place j).f = f ∧ declOf src j.1.val = d := by
  have legal : Cairo.Program.admits [d] .unmetered i = true :=
    admits_iff.mpr ⟨d,by rw [first]; rfl,entry,args,refs,gas⟩
  let j : Call src := ⟨⟨i, [d], read, legal⟩, rc.val, rc.isLt⟩
  obtain ⟨k, pos, atK⟩ := L.entry j
  rw [show j.1.val.entry = 0 from first] at pos
  cases (show some 0 = some k from pos)
  refine ⟨j,rfl,rfl,(Option.some.inj (fn.symm.trans atK)).symm,?_⟩
  change declOf src i = d
  rw [declOf,read,first]; rfl

private theorem place {p : V1.Sierra} {f : SFunc} (shape : layout p f)
    (I : Input p) (same : I.f = f) {rc : Nat} (base : I.rc = rc) {x y z : Word}
    (args : ((I.f.params.map Prod.snd).zip I.args).filterMap
      (fun x => if isRc p x.1 then none else some x.2) =
        [[cell x], [cell y], [cell z]]) :
    I.args = arguments (Felt.ofNat' rc) x y z := by
  obtain ⟨_, ps, _, range, user, _⟩ := shape
  have first := I.placed 0 (typeAt p 10) (by rw [same,ps]; rfl) range
  have size : I.args.length = 4 := by
    obtain ⟨ins, dom, types⟩ := I.typed
    rw [types.length, Automatic.inputDomains_length dom, same, ps]; rfl
  rw [base] at first
  rw [same,ps] at args
  generalize I.args = vals at args first size ⊢
  rcases vals with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | rest⟩⟩⟩⟩ <;> first | cases size | skip
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.filterMap_cons, range, user, Bool.false_eq_true, ite_true, ite_false,
    List.filterMap_nil, List.cons.injEq] at args
  obtain ⟨rfl,rfl,rfl,_⟩ := args
  rw [Option.some.inj first]; rfl

/-- The inputs of the checked source and of the actual Sierra invocation agree. -/
theorem linked {p : V1.Sierra} {f : SFunc} {src : ByteArray} (file : File src)
    (fn : p.funcs[0]? = some f) (shape : layout p f) (L : Link p src [(0,0)])
    (rc : Fin (2^63)) (x y z : Word) :
    ∃ j : Call src, j.1.val = invocation x y z ∧ j.2.val = rc.val ∧ (L.place j).f = f ∧
      (L.place j).args = arguments (Felt.ofNat' rc.val) x y z := by
  obtain ⟨d, read, entry, params, refs, _⟩ := file
  obtain ⟨j, call, base, same, known⟩ := called (i := invocation x y z) read rfl entry
    (by rw [params]; simp only [invocation, Cairo.Ty.hasAll, word, unsigned, word_typed, Bool.true_and])
    (by rw [refs]; rfl) rfl fn L rc
  refine ⟨j,call,base,same,place shape (L.place j) same ((L.base j).trans base) ?_⟩
  rw [L.args,known,call,userArgs,params,refs]
  change [[Felt.ofInt x.val], [Felt.ofInt y.val], [Felt.ofInt z.val]] = _
  simp only [Felt.ofInt_natCast,cell]

end HairyCairoChecker.V1.SourceSierra.Transfer
