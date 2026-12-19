import HairyCairoChecker.SierraCasm.ChargedRun
import HairyCairoChecker.SierraCasm.ChargedNetwork
import HairyCairoChecker.Math.Redeposit

/-! # Explicit per-entry counter domains

The ordinary semantic gate admits the whole typed domain. A funded
receipt names the smaller domain and the solver wallet for each entry.
Only the counter net of that wallet is passed to the compiled function.
-/

namespace HairyCairoChecker.V1.Funded

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged
open HairyCairoSpec.Math.Charged
open HairyCairoChecker.Source.ProgramProof
open Charged (Goal Result Pricing reserve)

variable {p : Sierra} {c : Casm} {t : Cert} {md : Meta} {r : Report} {rates : Pricing p md}
  {f : SFunc} {args : List Sierra.Value}

/-- Reuse the checked wallet. Token charges would need a separate resource theorem. -/
def fixed (a : HairyCairoChecker.Math.Redeposit.Pricing p md) : Except String (Pricing p md) :=
  if h : md.usages = [] ∧ a.table.usages = md.gas.map (fun x => (x.1,List.replicate 7 0)) then
    .ok ⟨a.table,a.digest,a.settlement,a.checked,a.amounts,h⟩
  else .error "OBL-FUNDED-PRICE: expected a constant cost schedule"

/-- The proof determines whether a tighter refund bound is available. -/
inductive Policy where
  /-- External headroom follows the proved maximum net credit. -/
  | netRefund
  /-- Require room for the entire solved entry wallet. -/
  | entryReserve
  deriving DecidableEq

/-- Published headroom in addition to the live counter. -/
def Policy.required (k : Policy) (wallet : Nat) (g : Goal) : Nat :=
  match k with
  | .netRefund => g.room
  | .entryReserve => wallet

/-- Each accepted signature fixes its nominal result and wallet bounds. -/
def Bounded (rates : Pricing p md) (post : SFunc → Option Goal) (f : SFunc) :=
  ∃ g, post f = some g ∧ (g.room : Int) ≤ reserve rates f ∧ reserve rates f < 2^64

/-- The complete external contract, indexed by the same solver receipt and code. -/
structure Checked (rates : Pricing p md) (c : Casm) (t : Cert) (r : Report) where
  /-- Selected policy. -/
  policy : Policy
  /-- Checked signature at the original entry. -/
  post : SFunc → Option Goal
  /-- Evaluator on this exact program and metadata. -/
  eval : SFunc → List Sierra.Value → Except String Result
  /-- Target profile, or checked metered placed translation. -/
  release : Release t.upstream p c
  /-- Complete kernel proof. -/
  complete : checkComplete p c t md = .ok r
  /-- Every declared entry has an input. -/
  available : p.funcs ≠ [] ∧ ∀ f ∈ p.funcs, ∃ args o, eval f args = .ok o
  /-- No missing signatures. -/
  bounded : ∀ f ∈ p.funcs, Bounded rates post f
  /-- Exact accepted domain for every argument tuple. -/
  domain : ∀ f ∈ p.funcs, ∀ vs, (∃ o, eval f vs = .ok o) ↔
    Automatic.Admissible p f vs ∧ ∃ g, post f = some g ∧
      Admits (policy.required (reserve rates f).toNat g) (counter vs)
  /-- Both directions of the return relation hold in every context. -/
  semantics : ∀ f ∈ p.funcs, ∀ vs o, eval f vs = .ok o →
    p.sizesOf (f.params.map Prod.snd) = .ok (vs.map List.length) ∧
    (∃ g, post f = some g ∧ g.valid (counter vs) o) ∧
    Exact (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) vs) o.render

/-- Successful charged analysis supplies the exact net-refund policy. -/
def ofCharged (release : Release t.upstream p c)
    (h : Charged.check p c t md rates = .ok r) : Checked rates c t r where
  policy := .netRefund
  post := Charged.post p md
  eval := Charged.evaluate rates
  release := release
  complete := Charged.complete h
  available := by
    refine ⟨(Charged.nonvacuous h).1,fun f hf => ?_⟩
    obtain ⟨vs,ok⟩ := (Charged.nonvacuous h).2 f hf
    exact ⟨vs,(Charged.domain h hf).mpr ok⟩
  bounded := fun _ hf => Charged.reserve_bound h hf
  domain := fun _ hf _ => Charged.domain h hf
  semantics := by
    intro f hf vs o eq
    obtain ⟨size,g,z,found,valid,ev,exactness,_⟩ :=
      Charged.progress h hf ((Charged.domain h hf).mp ⟨o,eq⟩)
    cases Except.ok.inj (ev.symm.trans eq)
    exact ⟨size,⟨g,found,valid⟩,exactness⟩

/-- Mutually recursive entries require the entire solved reserve. -/
def ofNetwork (release : Release t.upstream p c)
    (h : Charged.Network.check p c t md rates = .ok r) : Checked rates c t r where
  policy := .entryReserve
  post := Charged.Network.post rates
  eval := Charged.Network.evaluate rates
  release := release
  complete := Charged.Network.complete h
  available := by
    refine ⟨(Charged.Network.nonvacuous h).1,fun f hf => ?_⟩
    obtain ⟨vs,ok⟩ := (Charged.Network.nonvacuous h).2 f hf
    exact ⟨vs,(Charged.Network.domain h hf).mpr ok⟩
  bounded := fun _ hf => Charged.Network.reserve_bound h hf
  domain := by
    intro f hf vs
    obtain ⟨g,found,_⟩ := Charged.Network.reserve_bound h hf
    rw [Charged.Network.domain h hf]
    simp [Charged.Network.Admissible,found,Policy.required]
  semantics := by
    intro f hf vs o eq
    obtain ⟨size,g,z,found,valid,ev,exactness,_⟩ :=
      Charged.Network.progress h hf ((Charged.Network.domain h hf).mp ⟨o,eq⟩)
    cases Except.ok.inj (ev.symm.trans eq)
    exact ⟨size,⟨g,found,valid⟩,exactness⟩

/-- Prefer the tighter verified counter domain when both proofs apply. -/
def check (rates : Pricing p md) (c : Casm) (t : Cert) (release : Release t.upstream p c) :
    Except String (Σ r, Checked rates c t r) := do
  match a : Charged.check p c t md rates with
  | .ok r => return ⟨r,ofCharged release a⟩
  | .error simple =>
    match b : Charged.Network.check p c t md rates with
    | .ok r => return ⟨r,ofNetwork release b⟩
    | .error graph => throw s!"OBL-FUNDED: {simple} / {graph}"

/-- Coordinates and amounts are natural numbers in declaration order. -/
structure Limit where
  /-- Original function ID. -/
  id : Nat
  /-- Sierra statement. -/
  entry : Nat
  /-- Required addition to the counter. -/
  headroom : Nat
  /-- Whole solved entry wallet. -/
  wallet : Nat
  deriving DecidableEq, Lean.ToJson

/-- Project the exact threshold the evaluator uses. Missing signatures are
excluded at every declared index by `Checked.entries_exact`. -/
def Checked.limit (a : Checked rates c t r) (f : SFunc) : Limit :=
  let wallet := (reserve rates f).toNat
  ⟨f.id,f.entry,a.policy.required wallet ((a.post f).getD .payload),wallet⟩

/-- One row for each declared function including terminal helpers. -/
def Checked.entries (a : Checked rates c t r) := p.funcs.map a.limit

/-- The receipt pins declaration order, the exact domain and a sufficient budget.
No extra counter test or hidden filter is allowed. -/
theorem Checked.entries_exact (a : Checked rates c t r) :
    a.entries.length = p.funcs.length ∧ ∀ (i : Nat) (f : SFunc), p.funcs[i]? = some f →
      ∃ g, a.post f = some g ∧ a.entries[i]? = some (a.limit f) ∧
        (a.limit f).id = f.id ∧ (a.limit f).entry = f.entry ∧
        ((a.limit f).wallet : Int) = reserve rates f ∧
        g.room ≤ (a.limit f).headroom ∧ (a.limit f).headroom ≤ (a.limit f).wallet ∧
        (a.limit f).wallet < 2^64 ∧
        ∀ vs, (∃ o, a.eval f vs = .ok o) ↔
          Automatic.Admissible p f vs ∧ Admits (a.limit f).headroom (counter vs) := by
  refine ⟨List.length_map _,fun i f hi => ?_⟩
  have hf := List.mem_of_getElem? hi
  obtain ⟨g,found,lo,hi'⟩ := a.bounded f hf
  refine ⟨g,found,by simp [entries,List.getElem?_map,hi],rfl,rfl,?_,?_,?_,?_,?_⟩
  · simp only [limit]; omega
  · simp [limit,found,Policy.required]; split <;> omega
  · simp [limit,found,Policy.required]; split <;> omega
  · simp only [limit]; omega
  · intro vs
    rw [a.domain f hf vs]
    simp [limit,found]

/-- Every qualifying machine return has this exact grouped result. -/
def Machine (p : Sierra) (c : Casm) (t : Cert) (md : Meta) (r : Report) (f : SFunc)
    (args : List Sierra.Value) (o : Result) : Prop :=
  ∀ mem base s u, Automatic.Run p c t md r f args mem base s u →
    ∃ ptr, (stackRef (o.render ptr).flatten.length).eval mem u = some (o.render ptr).flatten ∧
      u.fp = s.fp

/-- All Sierra executions are safe, all and only the specified answers can
be returned, and all returning machines select one of those answers. -/
theorem Checked.sound (a : Checked rates c t r) (hf : f ∈ p.funcs)
    (typed : Automatic.Admissible p f args)
    (space : Admits (a.limit f).headroom (counter args)) :
    ∃ g o, a.post f = some g ∧ g.valid (counter args) o ∧ a.eval f args = .ok o ∧
      Exact (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) o.render ∧
      Machine p c t md r f args o := by
  obtain ⟨g,found,_⟩ := a.bounded f hf
  obtain ⟨o,ok⟩ := (a.domain f hf args).mpr
    ⟨typed,g,found,by simpa [limit,found] using space⟩
  obtain ⟨size,⟨goal,post,valid⟩,sem⟩ := a.semantics f hf args o ok
  refine ⟨goal,o,post,valid,ok,sem,?_⟩
  intro mem base s u run
  obtain ⟨e,entry,pc⟩ := run.entry
  obtain ⟨enabled,n,hr,ap,rc⟩ := run.trace
  obtain ⟨vs,ret,stack,fp⟩ :=
    check_sound_typed p c t md r a.complete f e entry args size mem base s u n
      run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret run.fp ap rc
      (safeTyping _ _) (sem.safe _)
  obtain ⟨ptr,rfl⟩ := (sem.exact _ _).mp ret
  exact ⟨ptr,stack,fp⟩

/-- An externally supplied wallet pays the reserve before entering the
program. Every user return stays within that original wallet. -/
theorem Checked.funded (a : Checked rates c t r) (hf : f ∈ p.funcs)
    (typed : Automatic.Admissible p f args) {budget : Nat} (small : budget < 2^64)
    (paid : counter args + (a.limit f).wallet = budget) :
    ∃ o, a.eval f args = .ok o ∧
      (∀ x, o = .user x → x.gas.val ≤ budget) ∧
      Exact (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) o.render ∧
      Machine p c t md r f args o := by
  obtain ⟨g,found,low,_⟩ := a.bounded f hf
  have fits : g.room ≤ (a.limit f).wallet := by simp only [limit]; omega
  have room : Admits (a.limit f).headroom (counter args) := by
    simp [limit,found,Policy.required,Admits] at *
    split <;> omega
  obtain ⟨goal,o,eq,valid,ev,sem,machine⟩ := a.sound hf typed room
  cases Option.some.inj (eq.symm.trans found)
  refine ⟨o,ev,?_,sem,machine⟩
  rintro x rfl
  cases g with
  | payload => cases valid
  | user s =>
    have h := (show Allowed s (counter args) x from valid).2.2
    change s.room ≤ (a.limit f).wallet at fits
    omega

/-- The same evaluator family is exact on the checked placed program. -/
theorem Checked.placed {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    {rates : Pricing tr.target md} (a : Checked rates c t r)
    (ok : LirSierra.check l s k lh sh = .ok tr) (hf : f ∈ tr.target.funcs)
    (typed : Automatic.Admissible tr.target f args)
    (space : Admits (a.limit f).headroom (counter args)) :
    let layout := tr.source.layout
    let g := layout.scope f.entry
    let V := Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) args
    ∃ o, a.eval f args = .ok o ∧ Machine tr.target c t md r f args o ∧ ∀ H,
      ¬ Core.Lir.IllTyped (tr.code md) H g (layout.point f.entry) V ∧
      ∀ ys, Core.Lir.Returns (tr.code md) H g (layout.point f.entry) V ys ↔
        ∃ ptr, ys = o.render ptr := by
  obtain ⟨_,o,_,_,ev,sem,machine⟩ := a.sound hf typed space
  refine ⟨o,ev,machine,fun H => ⟨fun bad => sem.safe H ?_,fun ys => ?_⟩⟩
  · simp only [LirSierra.Translation.code,LirSierra.exact_image ok] at bad
    exact Core.Lir.forward_ill bad (Core.Lir.parameters_related _ (f.params.map Prod.fst) args)
  rw [← sem.exact H ys]
  constructor
  · intro run
    simp only [LirSierra.Translation.code,LirSierra.exact_image ok] at run
    exact Core.Lir.forward run (Core.Lir.parameters_related _ (f.params.map Prod.fst) args)
  · exact LirSierra.backward ok (md := md) (params := f.params.map Prod.fst)
      (entry := f.entry) (args := args)

end HairyCairoChecker.V1.Funded
