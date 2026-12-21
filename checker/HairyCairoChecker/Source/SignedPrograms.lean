import HairyCairoChecker.Source.SignedConv
import HairyCairoChecker.Source.Composite
import HairyCairoChecker.Source.Derived
import HairyCairoSpec.Source.SignedPrograms

/-! # Metered proof of `i128_ops` from generic signed laws

The exact source has three entries: the full-width comparison and arithmetic
(`SignedPair`, all ordered pairs of i128), the conversion from felt252
(`SignedConv`, every field element), and the closed caller. All three are
proved on the submitted artifact; offsets come from the certificate and the
range cursor is route independent. The caller's frame is proposed by
`Composite.compose` from the callee laws and replayed in full.
-/

namespace HairyCairoChecker.Source.SignedPrograms

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic HairyCairoSpec.Source
open HairyCairoSpec.Source.SignedOps HairyCairoSpec.Source.SignedPrograms
open HairyCairoChecker.V1 ProgramProof SymbolicTrace
open HairyCairoSpec.Refine.TypedFlow (scalar)

/-- Every source invocation of the program. -/
inductive Input where
  /-- The comparison entry on an ordered pair of i128 values. -/
  | cmp (u : Pair .i128)
  /-- The conversion entry on a field element. -/
  | conv (x : Felt)
  /-- The closed caller. -/
  | main

/-- Route-independent range cursor of every entry. -/
def cursor : Nat := SignedPair.cursor

/-- Declaration position of each entry. -/
def Input.index : Input → Nat
  | .cmp _ => 0
  | .conv _ => 1
  | .main => 2

/-- Argument cells, including the implicit range pointer. -/
def args : Input → List Sierra.Value
  | .cmp u => SignedPair.args u
  | .conv x => SignedConv.args x
  | .main => [[Felt.ofNat' cursor]]

/-- Complete source result, including the advanced range pointer. -/
def result : Input → List Sierra.Value
  | .cmp u => SignedPair.result u
  | .conv x => SignedConv.result x
  | .main => [[Felt.ofNat' (cursor + used)], values]

/-- Source semantics: the file must be the exact text. -/
def model : Semantics ByteArray Input (List Sierra.Value) where
  admissible raw := raw = i128Text
  possible _ i vs := vs = result i
  honest _ i o := o = some (result i)
  honest_possible h := Option.some.inj h

/-- The Sierra function of an entry. -/
def function (p : V1.Sierra) (i : Input) : SFunc := p.funcs.getD i.index Derived.missing

/-- Certified offset of declaration `j`. -/
def offsetAt (p : V1.Sierra) (cert : Cert) (j : Nat) : Nat :=
  Derived.offset p cert (p.funcs.getD j Derived.missing)

/-- Decode two field cells as an ordered pair of i128 values, if in range. -/
def decode (a b : Felt) : Option (Pair .i128) :=
  let x := centered a
  let y := centered b
  if h : (-(Width.i128.half : Int) ≤ x ∧ x < Width.i128.half) ∧
      (-(Width.i128.half : Int) ≤ y ∧ y < Width.i128.half) then
    some ⟨x, y, h.1, h.2⟩
  else none

/-- The comparison law as a callee of the composer. -/
def cmpCallee (o : Nat) : Composite.Callee := ⟨o, 3, fun xs => do
  let [rc, a, b] := xs | none
  let u ← decode a b
  let s := SignedPair.select u
  let e := SignedPair.valuation u
  let cols := (SignedPair.columns .i128 s).map (Term.eval e)
  return ((SignedPair.frame .i128 s rc.val).map (Term.eval e), cols, cols.length,
    SignedPair.steps .i128 s)⟩

/-- The conversion law as a callee of the composer. -/
def convCallee (o : Nat) : Composite.Callee := ⟨o, 2, fun xs => do
  let [rc, x] := xs | none
  let ok := SignedConv.accepts x
  let e := SignedConv.valuation x
  return ((SignedConv.frame ok rc.val).map (Term.eval e),
    (SignedConv.columns ok).map (Term.eval e), SignedConv.used ok, SignedConv.steps ok)⟩

/-- Untrusted proposal of the caller's plan and its calls. -/
def composed (p : V1.Sierra) (c : V1.Casm) (cert : Cert) :
    Option (Plan × List (Nat × List Felt)) :=
  Composite.compose c (offsetAt p cert 2) cursor [Felt.ofNat' cursor] [1, 7]
    [cmpCallee (offsetAt p cert 0), convCallee (offsetAt p cert 1)]

/-- The caller's plan. -/
def mainPlan (p : V1.Sierra) (c : V1.Casm) (cert : Cert) : Option Plan :=
  (composed p c cert).map Prod.fst

/-- Verifier-owned ABI of the three entries. -/
def Nominal (p : V1.Sierra) : Prop :=
  Automatic.inputDomains p (p.funcs.getD 0 Derived.missing) = some (SignedPair.domains .i128) ∧
  Automatic.outputDomains p (p.funcs.getD 0 Derived.missing) = some [scalar .rc, scalar .field] ∧
  Automatic.inputDomains p (p.funcs.getD 1 Derived.missing) = some SignedConv.domains ∧
  Automatic.outputDomains p (p.funcs.getD 1 Derived.missing) = some [scalar .rc, scalar .field] ∧
  Automatic.inputDomains p (p.funcs.getD 2 Derived.missing) = some [scalar .rc] ∧
  (Automatic.outputDomains p (p.funcs.getD 2 Derived.missing)).map (·.map (·.cells.length)) =
    some [1, 7]

instance (p : V1.Sierra) : Decidable (Nominal p) := by unfold Nominal; infer_instance

/-- The policy is computed from the program, code and certificate only. -/
def policy (p : V1.Sierra) (c : V1.Casm) (cert : Cert) : Policy Input Unit where
  source := model
  args := args
  result := result
  exactResult _ _ := Iff.rfl
  image code i := match i with
    | .cmp u => SignedPair.image code (offsetAt p cert 0) u
    | .conv x => SignedConv.image code (offsetAt p cert 1) x
    | .main => match mainPlan p code cert with
      | some q => (q.image code).render (fun _ => 0)
      | none => #[]
  steps i := match i with
    | .cmp u => SignedPair.steps .i128 (SignedPair.select u)
    | .conv x => SignedConv.steps (SignedConv.accepts x)
    | .main => ((mainPlan p c cert).map (·.steps)).getD 0
  offset i := offsetAt p cert i.index
  function _ i := function p i
  nominal _ := Nominal p

/-- Exact evidence for one artifact. -/
structure Bound (version : Upstream) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) where
  /-- The certificate and independent release evidence agree. -/
  profile : cert.upstream = version ∧ Release version p c
  /-- Report of the complete backend check. -/
  r : Report
  /-- The backend accepted this exact artifact. -/
  accepted : Automatic.check p c cert md = .ok r
  /-- Exactly the three declared functions. -/
  count : p.funcs.length = 3
  /-- Distinct functions have distinct entry statements. -/
  entries : (p.funcs.map SFunc.entry).Nodup
  /-- The three signatures. -/
  nominal : Nominal p
  /-- Every input runs through RET on the policy image with the source result. -/
  execution : ∀ i, (policy p c cert).Ran p c cert md r () i

variable {version : Upstream} {raw : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert}
  {md : Meta}

/-- An admitted source has a defined, total meaning. -/
theorem defined (legal : raw = i128Text) : Defined model raw :=
  ⟨⟨.main⟩, legal, fun _ => ⟨_, rfl⟩, fun _ h => by simp [model] at h⟩

/-- Obligations shared with every metered source policy. -/
theorem Bound.evidence (b : Bound version p c cert md) (legal : raw = i128Text) :
    Evidence (policy p c cert) raw p c cert md b.r () :=
  ⟨defined legal, b.nominal, b.execution⟩

private theorem ofInt_inj {a b : Int} (ha : -(2^127 : Int) ≤ a ∧ a < 2^127)
    (hb : -(2^127 : Int) ≤ b ∧ b < 2^127) (h : Felt.ofInt a = Felt.ofInt b) : a = b := by
  have x := HairyCairoSpec.Sierra.asInt_ofInt (n := a) (by omega) (by omega)
  have y := HairyCairoSpec.Sierra.asInt_ofInt (n := b) (by omega) (by omega)
  rw [← x, ← y, h]

/-- Equal argument cells determine the input. -/
theorem distinct (x y : Input) (eq : (args x).flatten = (args y).flatten) : x = y := by
  have half : (Width.i128.half : Int) = 2^127 := by decide
  cases x <;> cases y <;> simp [args, SignedPair.args, SignedConv.args] at eq ⊢
  · rename_i u v
    obtain ⟨a, b, ha, hb⟩ := u
    obtain ⟨a', b', ha', hb'⟩ := v
    unfold HairyCairoSpec.Math.Signed.InRange at ha hb ha' hb'
    rw [half] at ha hb ha' hb'
    obtain ⟨e1, e2⟩ := eq
    have := ofInt_inj ha ha' e1
    have := ofInt_inj hb hb' e2
    subst a' b'
    rfl
  · exact eq

private theorem getD_of {j : Nat} {f : SFunc} (h : p.funcs[j]? = some f) :
    p.funcs.getD j Derived.missing = f := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Check the release, the backend, the three laws and the caller replay. -/
def validate (version : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (release : Release version p c) : Except String (Bound version p c cert md) := do
  let ⟨_⟩ ← verify (raw = i128Text) "source bytes"
  if pin : cert.upstream = version then
    let ⟨r, accepted⟩ ← Automatic.attach (Automatic.check p c cert md)
    let ⟨count⟩ ← verify (p.funcs.length = 3) "three functions"
    let ⟨entries⟩ ← verify (p.funcs.map SFunc.entry).Nodup "distinct function entries"
    let ⟨nominal⟩ ← verify (Nominal p) "signed signatures"
    match h0 : p.funcs[0]?, h1 : p.funcs[1]?, h2 : p.funcs[2]? with
    | some f0, some f1, some f2 =>
      let ⟨o0, b0⟩ ← SignedPair.verify .i128 f0 accepted
      let ⟨e0⟩ ← verify (o0 = offsetAt p cert 0) "comparison offset"
      let ⟨o1, b1⟩ ← SignedConv.verify f1 accepted
      let ⟨e1⟩ ← verify (o1 = offsetAt p cert 1) "conversion offset"
      match hm : mainPlan p c cert with
      | none => throw "caller composition"
      | some q =>
        let ⟨mc⟩ ← SymbolicTrace.verify q f2 accepted
        let ⟨shape⟩ ← verify (q.facts = [] ∧ values (fun _ => 0) q.args = args .main ∧
          values (fun _ => 0) q.result = result .main ∧ q.offset = offsetAt p cert 2)
          "caller result"
        have g0 := getD_of h0
        have g1 := getD_of h1
        have g2 := getD_of h2
        return ⟨⟨pin, release⟩, r, accepted, count, entries, nominal, by
          intro i
          cases i with
          | cmp u =>
            obtain ⟨t, run⟩ := b0.run u
            refine ⟨t, ?_⟩
            simp only [policy, function, Input.index, g0, ← e0]
            exact run
          | conv x =>
            obtain ⟨t, run⟩ := b1.run x
            refine ⟨t, ?_⟩
            simp only [policy, function, Input.index, g1, ← e1]
            exact run
          | main =>
            have valid : Valid q.facts (fun _ => 0) := by rw [shape.1]; simp [Valid]
            have adm : Automatic.Admissible p f2 (values (fun _ => 0) q.args) := by
              rw [shape.2.1]
              have dom : Automatic.inputDomains p f2 = some [scalar .rc] := g2 ▸ nominal.2.2.2.2.1
              exact ⟨[scalar .rc], dom, .cons (.cons trivial .nil) .nil⟩
            obtain ⟨t, run⟩ := mc.run (fun _ => 0) valid adm
            rw [shape.2.1, shape.2.2.1, shape.2.2.2] at run
            refine ⟨t, ?_⟩
            simp only [policy, function, Input.index, g2, hm, Option.map_some, Option.getD_some]
            exact run⟩
    | _, _, _ => throw "function table"
  else throw "artifact profile"

/-- A reference translation must present the target release. -/
def bind (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) :
    Except String (Bound v p c t md) :=
  if label : c.upstream = some v then validate v raw p c t md (.pinned label)
  else .error "artifact profile"

/-- A native translation needs metered LIR replay for this exact Sierra image. -/
def bindNative (v : Upstream) (raw : ByteArray) (c : V1.Casm) (t : Cert) (md : Meta)
    {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (checked : LirSierra.check l s w lh sh = .ok tr) :
    Except String (Bound v tr.target c t md) :=
  if pin : tr.source.upstream = v ∧ tr.source.metered = true ∧ c.upstream = none then
    validate v raw tr.target c t md (.placed checked rfl pin.1 pin.2.1 pin.2.2)
  else .error "artifact profile"

/-- Alignment solver of this policy: every branch alignment is the certified
one, which the complete kernel check then validates. -/
def solve (v : Upstream) (p : V1.Sierra) (t : Cert) (s m k : Lean.Json) (digest : String) :
    Except String Meta :=
  ProgramProof.aligned (fun i => ((t.stmts[i]?).map (·.align)).getD 0) v p t s m k digest

/-- Untrusted call plan: the statement index, child input and range shift of
every call, in program order, read from the composed caller. -/
def sites (_ : Bound version p c cert md) : List (Nat × Input × Nat) :=
  match composed p c cert with
  | none => []
  | some (_, calls) =>
    let idx := (List.range p.stmts.size).filter fun i => (directCallAt p md i).isSome
    (idx.zip calls).filterMap fun (i, o, xs) => do
      let rc ← xs.head?
      let shift := rc.val - cursor
      if o = offsetAt p cert 0 then
        let [_, a, b'] := xs | none
        return (i, .cmp (← decode a b'), shift)
      else
        let [_, x] := xs | none
        return (i, .conv x, shift)

end HairyCairoChecker.Source.SignedPrograms
