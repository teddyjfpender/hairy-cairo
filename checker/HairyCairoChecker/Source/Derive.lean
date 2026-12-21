import HairyCairoChecker.SierraCasm.Progress
import HairyCairoChecker.Source.Infer
import HairyCairoSpec.Source.FieldProgram

/-! # Replay an arbitrary proposal and eliminate every path premise

Proofs below do not inspect the search algorithm. In particular, a missing arm
cannot be justified by a producer-supplied fact, execution or sample.
-/

namespace HairyCairoChecker.Source.Infer

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.Symbolic HairyCairoChecker.V1
open HairyCairoSpec.Source.FieldProgram (Expr Function)
open SymbolicTrace (Plan values)
open ProgramProof (verify)

private def reduce (m : Image) : (x : Expr) →
    Option {v : Term // ∀ e, Valid m.facts e → x.eval e = v.eval e}
  | .num v => some ⟨.lit v,fun _ _ => rfl⟩
  | .arg i => some ⟨.atom i,fun _ _ => rfl⟩
  | .add x y => do
    let ⟨a,h⟩ ← reduce m x
    let ⟨b,k⟩ ← reduce m y
    return ⟨a.add b,fun e ok => by rw [Expr.eval,h e ok,k e ok,Term.eval_add]⟩
  | .sub x y => do
    let ⟨a,h⟩ ← reduce m x
    let ⟨b,k⟩ ← reduce m y
    return ⟨.minus a b,fun e ok => by rw [Expr.eval,h e ok,k e ok,Term.eval]⟩
  | .mul x y => do
    let ⟨a,h⟩ ← reduce m x
    let ⟨b,k⟩ ← reduce m y
    return ⟨.times a b,fun e ok => by rw [Expr.eval,h e ok,k e ok,Term.eval]⟩
  | .test x y z => do
    let ⟨a,h⟩ ← reduce m x
    let ⟨b,k⟩ ← m.zero a
    if hb : b then
      let ⟨r,hr⟩ ← reduce m y
      return ⟨r,fun e ok => by rw [Expr.eval,h e ok,ite_eq_left ((k e ok).mpr hb),hr e ok]⟩
    else
      let ⟨r,hr⟩ ← reduce m z
      return ⟨r,fun e ok => by rw [Expr.eval,h e ok,ite_eq_right (mt (k e ok).mp hb),hr e ok]⟩

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- Construction includes the outer RET. Soundness quantifies over every
backend run, independently of the constructed memory and its relocation. -/
structure Realizes (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report)
    (f : SFunc) (args vs : List Sierra.Value) : Prop where
  /-- Complete VM execution at these inputs, including checked saved links. -/
  constructed : ∃ image steps offset t, Automatic.Execution p c cert md f args image steps vs r offset t
  /-- Every admissible returning run has the same result and restores the caller frame. -/
  sound : ∀ mem base s t, Automatic.Run p c cert md r f args mem base s t →
    (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s.fp

variable {f : SFunc} {args vs : List Sierra.Value}

/-- The all-path result from the semantic gate applies to the very entry
and input for which the generated memory realizes the source value. -/
theorem Realizes.termination (proof : Realizes p c cert md r f args vs) :
    ∃ o, Semantic.Allowed p f o .deterministic ∧ Terminating p md f args o.render ∧
      Semantic.Machine p c cert md r f args o := by
  obtain ⟨image,_,_,_,run⟩ := proof.constructed
  exact (Semantic.Accepted.deterministic run.accepted).progress (List.of_mem_zip run.entry).1
    (Automatic.evaluate_sound run.evaluated ⟨Automatic.memoryAt image,0⟩).1

/-- Construct one complete machine with a progress guarantee on every prefix,
through the concrete restoring step at the final return. -/
theorem Realizes.progress (proof : Realizes p c cert md r f args vs) :
    ∃ image steps offset t, Automatic.Execution p c cert md f args image steps vs r offset t ∧
      let mem := Automatic.memoryAt image
      let s := Automatic.start c offset args
      let live := (annotOf p c cert md r.envs).Live mem false 1 s.fp
      ∀ m u, RunS mem live m s u → (m = steps ∧ u = t ∧ Step mem u (Automatic.exit t)) ∨
        (m < steps ∧ live u ∧ ∃ v, Step mem u v) := by
  obtain ⟨image,steps,offset,t,run⟩ := proof.constructed
  exact ⟨image,steps,offset,t,run,fun _ _ path => run.progress path⟩

-- Normalize the same elementary identities on both sides. Only a proved
-- equality can change the expression compared at the return boundary.
private def normal : (x : Term) → {v : Term // ∀ e, x.eval e = v.eval e}
  | .atom i => ⟨.atom i,fun _ => rfl⟩
  | .lit v => ⟨.lit v,fun _ => rfl⟩
  | .plus x y =>
    let ⟨a,h⟩ := normal x
    let ⟨b,k⟩ := normal y
    if hz : a = .lit 0 then ⟨b,fun e => by simp [Term.eval,h e,k e,hz]⟩
    else if hz : b = .lit 0 then ⟨a,fun e => by simp [Term.eval,h e,k e,hz]⟩
    else ⟨a.add b,fun e => by rw [Term.eval,h e,k e,Term.eval_add]⟩
  | .minus x y =>
    let ⟨a,h⟩ := normal x
    let ⟨b,k⟩ := normal y
    if hz : b = .lit 0 then ⟨a,fun e => by
      rw [Term.eval,h e,k e,hz,Term.eval]
      simpa [Fin.add_zero] using CairoPrime.sub_add (a.eval e) 0⟩
    else if eq : a = b then ⟨.lit 0,fun e => by simp [Term.eval,h e,k e,eq]⟩
    else ⟨.minus a b,fun e => by rw [Term.eval,h e,k e,Term.eval]⟩
  | .times x y =>
    let ⟨a,h⟩ := normal x
    let ⟨b,k⟩ := normal y
    if hz : a = .lit 0 then ⟨.lit 0,fun e => by simp [Fin.zero_mul,Term.eval,h e,hz]⟩
    else if hz : b = .lit 0 then ⟨.lit 0,fun e => by simp [Fin.mul_zero,Term.eval,k e,hz]⟩
    else if ho : a = .lit 1 then ⟨b,fun e => by simp [Fin.one_mul,Term.eval,h e,ho,k e]⟩
    else if ho : b = .lit 1 then ⟨a,fun e => by simp [Fin.mul_one,Term.eval,k e,ho,h e]⟩
    else ⟨.times a b,fun e => by rw [Term.eval,h e,k e,Term.eval]⟩

private def Agrees (src : Option Expr) (e : Valuation) (vs : List Sierra.Value) : Prop :=
  ∀ x, src = some x → vs = [[x.eval e]]

private def compareSource (m : Image) (out : List (List Term)) (src : Option Expr) :
    Except String (PLift (∀ e, Valid m.facts e → Agrees src e (values e out))) := do
  match hs : src with
  | none => return ⟨by intro _ _ x h; rw [hs] at h; contradiction⟩
  | some x =>
    let some ⟨v,h⟩ := reduce m x | throw "unresolved source branch"
    match ho : out with
    | [[y]] => do
      let ⟨a,ha⟩ := normal v
      let ⟨b,hb⟩ := normal y
      let some ⟨eq⟩ := m.equal a b | throw "source result disagrees with return cell"
      return ⟨by
        intro e ok z hz
        rw [hs] at hz
        cases hz
        rw [ho]
        rw [h e ok,ha e,eq e ok,← hb e]
        rfl⟩
    | _ => throw "expected one scalar return"

private def Complete (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (r : Report) (f : SFunc) (args : List (List Term)) (src : Option Expr) (facts : List Fact) :=
  ∀ e, Valid facts e → Automatic.Admissible p f (values e args) →
    ∃ vs, Realizes p c cert md r f (values e args) vs ∧ Agrees src e vs

private theorem extend {e : Valuation} {fs : List Fact} {x : Fact}
    (h : Valid fs e) (k : x.Holds e) : Valid (x :: fs) e := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | rest
  · exact k
  · exact h y rest

private def replay (accepted : Automatic.check p c cert md = .ok r) (f : SFunc)
    (args : List (List Term)) (widths : List Nat) (o : Nat) (src : Option Expr) :
    (facts : List Fact) → Cover →
    Except String (PLift (Complete p c cert md r f args src facts))
  | facts, .branch x zero nonzero => do
    let ⟨left⟩ ← replay accepted f args widths o src (.same x (.lit 0) :: facts) zero
    let ⟨right⟩ ← replay accepted f args widths o src (.nonzero x :: facts) nonzero
    return ⟨by
      intro e valid adm
      by_cases h : x.eval e = 0
      · exact left e (extend valid h) adm
      · exact right e (extend valid h) adm⟩
  | facts, .leaf frame steps => do
    let out := Sierra.splitBy widths (frame.drop (frame.length - widths.sum))
    let q : Plan := ⟨args,out,frame,[],facts,o,steps⟩
    let ⟨checked⟩ ← SymbolicTrace.verify q f accepted
    let ⟨same⟩ ← compareSource (q.image c) out src
    return ⟨by
      intro e valid adm
      obtain ⟨t,run⟩ := checked.run e valid adm
      exact ⟨_,⟨⟨_,_,_,t,run⟩,fun _ _ _ _ other =>
        Automatic.check_evaluated_sound accepted run.evaluated other⟩,same e valid⟩⟩

private theorem fields (n k : Nat) (e : Valuation) :
    Typed (List.replicate n (scalar .field)) (values e (inputs k (List.replicate n 1))) := by
  induction n generalizing k with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,inputs]
    exact .cons (.cons trivial .nil) (ih (k+1))

/-- Every assignment of field arguments is admitted. No generated constraint
or existential target run appears to the left of this implication. -/
def Preserves (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report)
    (f : SFunc) (fn : Function) : Prop :=
  ∀ e, Realizes p c cert md r f (values e (inputs 0 (List.replicate fn.arity 1))) [[fn.body.eval e]]

/-- Independent replay for an arbitrary source, program, certificate and cover. -/
def checkCover (accepted : Automatic.check p c cert md = .ok r) (f : SFunc)
    (fn : Function) (o : Nat) (tree : Cover) :
    Except String (PLift (Preserves p c cert md r f fn)) := do
  let ⟨ins⟩ ← verify (Automatic.inputDomains p f = some (List.replicate fn.arity (scalar .field)))
    "source parameter domains"
  let ⟨_⟩ ← verify (Automatic.outputDomains p f = some [scalar .field]) "source result domain"
  let args := inputs 0 (List.replicate fn.arity 1)
  let ⟨full⟩ ← replay accepted f args [1] o (some fn.body) [] tree
  return ⟨by
    intro e
    obtain ⟨vs,run,eq⟩ := full e (by simp [Valid]) ⟨_,ins,fields _ _ e⟩
    exact eq _ rfl ▸ run⟩

/-- All bindings are obtained from the consumer's source bytes and the actual
checked entry. Search produces data, replay supplies the proof. -/
def derive (accepted : Automatic.check p c cert md = .ok r) (f : SFunc)
    (bytes : ByteArray) (entry : String) (budget : Budget := {}) :
    Except String {_nodes : Nat // ∃ fn, HairyCairoSpec.Source.FieldProgram.read bytes entry = .ok fn ∧
      Preserves p c cert md r f fn} := do
  let ⟨fn,parsed⟩ ← Automatic.attach (HairyCairoSpec.Source.FieldProgram.read bytes entry)
  let some ⟨o,_⟩ := Automatic.entryOf p cert f | throw "uncertified entry"
  let (tree,n) ← propose c o (inputs 0 (List.replicate fn.arity 1)) budget
  let ⟨proof⟩ ← checkCover accepted f fn o tree
  return ⟨n,fn,parsed,proof⟩

private theorem instantiate (xs : List Sierra.Value) (k : Nat) (e : Valuation)
    (reads : ∀ j, j < xs.flatten.length → e (k+j) = xs.flatten[j]?.getD 0) :
    values e (inputs k (xs.map List.length)) = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,inputs,values,List.map_cons]
    congr 1
    · apply List.ext_getElem
      · simp
      · intro j _ hj
        have h := reads j (by simp; omega)
        simp only [List.flatten_cons,List.getElem?_append_left hj,List.getElem?_eq_getElem hj,
          Option.getD_some] at h
        simp [Term.eval,h]
    · apply ih
      intro j hj
      rw [Nat.add_assoc]
      have h := reads (x.length+j) (by rw [List.flatten_cons,List.length_append]; omega)
      simpa [List.getElem?_append_right] using h

/-- All admitted Sierra arguments, including zero-width and grouped values. -/
def Total (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report)
    (f : SFunc) : Prop :=
  ∀ args, Automatic.Admissible p f args → ∃ vs, Realizes p c cert md r f args vs

/-- Derive an all-input witness family without asserting source provenance. -/
def sierra (accepted : Automatic.check p c cert md = .ok r) (f : SFunc)
    (budget : Budget := {}) : Except String {_nodes : Nat // Total p c cert md r f} := do
  let some ⟨o,_⟩ := Automatic.entryOf p cert f | throw "uncertified entry"
  let some ⟨ins,h⟩ := (Automatic.inputDomains p f).attach | throw "input domains"
  let some outs := Automatic.outputDomains p f | throw "output domains"
  let args := inputs 0 (ins.map (·.cells.length))
  let (tree,n) ← propose c o args budget
  let ⟨full⟩ ← replay accepted f args (outs.map (·.cells.length)) o none [] tree
  return ⟨n,by
    intro xs adm
    obtain ⟨ts,ht,ok⟩ := adm
    cases Option.some.inj (h.symm.trans ht)
    let e : Valuation := fun i => xs.flatten[i]?.getD 0
    have eq : values e args = xs := by
      unfold args
      rw [← ok.sizes]
      exact instantiate xs 0 e (by simp [e])
    have all := full e (by simp [Valid])
    rw [eq] at all
    obtain ⟨vs,run,_⟩ := all ⟨_,h,ok⟩
    exact ⟨vs,run⟩⟩

end HairyCairoChecker.Source.Infer
