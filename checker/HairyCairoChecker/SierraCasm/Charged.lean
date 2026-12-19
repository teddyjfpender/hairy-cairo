import HairyCairoChecker.SierraCasm.ChargedVisit
import HairyCairoChecker.SierraCasm.OutcomeRun

/-! # Charged all-entry theorem

This profile makes the external counter restriction explicit. The ordinary
unrestricted automatic typing and outcome policies stay unchanged. Every
internal counter, including the returned one, still has the full 64-bit type.
-/

namespace HairyCairoChecker.V1.Charged

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged
open Math.Charged

/-- An outcome including both resources or a lone panic helper. -/
inductive Result where
  /-- The outer or loop function. -/
  | user (answer : Answer)
  /-- A terminal panic payload. -/
  | payload
  deriving DecidableEq

/-- Only the location of a panic array is left free. -/
def Result.render : Result → Felt → List Sierra.Value
  | .user o => o.render
  | .payload => Outcome.payload.render

/-- A declared result type. -/
inductive Goal where
  /-- The checked signature includes the actual panic type and headroom. -/
  | user (s : Signature)
  /-- Helper returning the nominal panic tuple. -/
  | payload
  deriving DecidableEq

/-- No gas parameter is present on helpers. -/
def Goal.room : Goal → Nat
  | .user s => s.room
  | .payload => 0

/-- Exact outputs with the verified upper bound on a net refund. -/
def Goal.valid (start : Nat) : Goal → Result → Prop
  | .user s, .user o => Allowed s start o
  | .payload, .payload => True
  | _, _ => False

/-- Recover the exact nominal return family and entry allowance. -/
def post (p : Sierra) (md : Meta) (f : SFunc) : Option Goal := do
  let l ← layout p md
  if f.rets == [l.error] then return .payload
  return .user (← signature p l f)

/-- Ordinary semantic typing plus an explicit external counter condition. -/
def Admissible (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value) : Prop :=
  Automatic.Admissible p f args ∧ ∃ goal, post p md f = some goal ∧ Admits goal.room (counter args)

variable {p : Sierra} {md : Meta}

/-- The reserve here is the solver's wallet at this exact entry. -/
def reserve (rates : Pricing p md) (f : SFunc) : Int :=
  rates.settlement.solution.reserve f.entry

private structure Analysis (rates : Pricing p md) (f : SFunc) where
  ins : List Ty
  goal : Goal
  params : Automatic.inputDomains p f = some ins
  rets : post p md f = some goal
  sizes : p.sizesOf (f.params.map Prod.snd) = .ok (ins.map (·.cells.length))
  fund : (goal.room : Int) ≤ reserve rates f ∧ reserve rates f < 2^64
  inhabited : ∃ vs, Typed ins vs ∧ Admits goal.room (counter vs)
  run : List Sierra.Value → Result
  valid : ∀ {vs}, Typed ins vs → Admits goal.room (counter vs) →
    goal.valid (counter vs) (run vs) ∧
      Exact (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) vs) (run vs).render

private def reject {α : Type} (f : SFunc) (reason : String) : Except String α :=
  .error s!"OBL-CHARGED: entry at {f.entry}: {reason}"

private def sizesAt (p : Sierra) (f : SFunc) :
    Except String {sizes // p.sizesOf (f.params.map Prod.snd) = .ok sizes} :=
  match p.sizesOf (f.params.map Prod.snd) with
  | .ok sizes => .ok ⟨sizes,rfl⟩
  | .error _ => reject f "unknown parameter layout"

private def analyse (rates : Pricing p md) (f : SFunc) : Except String (Analysis rates f) := do
  let some l := layout p md | reject f "unsupported charged program"
  let ⟨sizes,hs⟩ ← sizesAt p f
  if f = l.maker then
    let ⟨maker⟩ ← makerAt p md l
    if h : f.entry = l.maker.entry ∧ f.params.map Prod.fst = [0] ∧
        Automatic.inputDomains p f = some [scalar .field] ∧ post p md f = some .payload ∧
        sizes = [1] ∧
        0 ≤ reserve rates f ∧ reserve rates f < 2^64 then
      return ⟨[scalar .field],.payload,h.2.2.1,h.2.2.2.1,hs.trans (congrArg Except.ok h.2.2.2.2.1),h.2.2.2.2.2,
        ⟨[[0]],.cons (.cons trivial .nil) .nil,Nat.two_pow_pos 64⟩,fun _ => .payload,by
          intro vs typed _
          obtain ⟨x,_,rfl,_,hvs⟩ := takeCell typed
          cases hvs
          refine ⟨trivial,Exact.ofFamily (o := .payload) ?_⟩
          rw [h.1,h.2.1]
          exact fun _ => maker.family (v := x) rfl⟩
    else reject f "incorrect maker signature or solver wallet"
  if let some (_,word) := l.wrappers.find? (fun (w,_) => decide (w = f)) then
    let ⟨payload⟩ ← payloadAt p md l f word
    if h : f.params = [] ∧ Automatic.inputDomains p f = some [] ∧ post p md f = some .payload ∧
        sizes = [] ∧
        0 ≤ reserve rates f ∧ reserve rates f < 2^64 then
      return ⟨[],.payload,h.2.1,h.2.2.1,hs.trans (congrArg Except.ok h.2.2.2.1),h.2.2.2.2,
        ⟨[],.nil,Nat.two_pow_pos 64⟩,fun _ => .payload,by
          intro vs typed _
          cases typed
          refine ⟨trivial,Exact.ofFamily (o := .payload) ?_⟩
          rw [h.1]
          exact fun _ => payload.family⟩
    else reject f "incorrect panic signature or solver wallet"
  let ⟨s,program⟩ ← user p md l f
  let _ :: _ :: tail := s.ins | reject f "missing resource arguments"
  if h : f.entry = s.entry ∧ f.params.map Prod.fst = s.ps ∧
      s.ins = scalar .rc :: scalar .gas :: tail ∧
      Automatic.inputDomains p f = some s.ins ∧ post p md f = some (.user s) ∧
      sizes = (s.ins.map (·.cells.length)) ∧
      (s.room : Int) ≤ reserve rates f ∧ reserve rates f < 2^64 then
    return ⟨s.ins,.user s,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1 ▸ hs,h.2.2.2.2.2.2,by
        obtain ⟨xs,typed⟩ := Typed.inhabited tail
        rw [h.2.2.1]
        refine ⟨[0]::[0]::xs,.cons (.cons trivial .nil)
          (.cons (.cons (Nat.two_pow_pos 64) .nil) typed),?_⟩
        change 0 + s.room < 2^64
        obtain ⟨lower,upper⟩ := h.2.2.2.2.2.2
        omega,
      fun vs => .user (program.run vs),by
        intro vs typed enough
        rw [h.1,h.2.1]
        exact program.valid ⟨typed,enough⟩⟩
  else reject f "incorrect charged signature or insufficient solver wallet"

/-- Check all signatures, every statement and the backend certificate. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (rates : Pricing p md) :
    Except String Report :=
  (Automatic.validateWith p c cert md (analyse rates)).map (·.val)

/-- Execute only on well-typed, properly funded external arguments. -/
def evaluate (rates : Pricing p md) (f : SFunc) (vs : List Sierra.Value) : Except String Result :=
  match analyse rates f with
  | .ok a =>
    if Typed a.ins vs ∧ Admits a.goal.room (counter vs) then .ok (a.run vs)
    else reject f "incorrect argument type or missing refund headroom"
  | .error e => .error e

variable {c : Casm} {cert : Cert} {rates : Pricing p md} {r : Report} {f : SFunc}
  {args : List Sierra.Value} {o : Result}

private theorem accepted (h : check p c cert md rates = .ok r) :
    Automatic.Acceptance p c cert md (analyse rates) r :=
  Automatic.evidence (Automatic.validateWith p c cert md (analyse rates)) h

theorem complete (h : check p c cert md rates = .ok r) : checkComplete p c cert md = .ok r :=
  (accepted h).complete

theorem declared_properties (h : check p c cert md rates = .ok r) {n : Nat} {d : Decl}
    (hd : (n,d) ∈ p.types) : Automatic.propertiesMatch p n :=
  (accepted h).consistent _ hd

theorem nonvacuous (h : check p c cert md rates = .ok r) :
    p.funcs ≠ [] ∧ ∀ f ∈ p.funcs, ∃ vs, Admissible p md f vs := by
  refine ⟨(accepted h).nonempty, fun f hf => ?_⟩
  obtain ⟨a,_⟩ := (accepted h).entries f hf
  obtain ⟨vs,ok,space⟩ := a.inhabited
  exact ⟨vs,⟨a.ins,a.params,ok⟩,a.goal,a.rets,space⟩

/-- The full solved entry reserve always covers the required net refund. -/
theorem reserve_bound (h : check p c cert md rates = .ok r) (hf : f ∈ p.funcs) :
    ∃ goal, post p md f = some goal ∧ (goal.room : Int) ≤ reserve rates f ∧
      reserve rates f < 2^64 := by
  obtain ⟨a,_⟩ := (accepted h).entries f hf
  exact ⟨a.goal,a.rets,a.fund⟩

/-- A counter net of the solved reserve suffices for the external guard. -/
theorem of_funded (h : check p c cert md rates = .ok r) (hf : f ∈ p.funcs)
    (typed : Automatic.Admissible p f args)
    (paid : Admits (reserve rates f).toNat (counter args)) :
    Admissible p md f args := by
  obtain ⟨goal,ok,lower,_⟩ := reserve_bound h hf
  exact ⟨typed,goal,ok,funded (by omega) paid⟩

theorem evaluate_sound (h : evaluate rates f args = .ok o) :
    Admissible p md f args ∧
    (∃ goal, post p md f = some goal ∧ goal.valid (counter args) o) ∧
    Exact (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) o.render := by
  unfold evaluate at h
  split at h
  · rename_i a _
    split at h
    · rename_i ok
      cases h
      obtain ⟨good,exactness⟩ := a.valid ok.1 ok.2
      exact ⟨⟨⟨_,a.params,ok.1⟩,_,a.rets,ok.2⟩,⟨_,a.rets,good⟩,exactness⟩
    · cases h
  · cases h

/-- A raw return determines the resources and exact outcome unambiguously. -/
theorem unambiguous {goal : Goal} {start : Nat} {a b : Result} {x y : Felt}
    (left : goal.valid start a) (right : goal.valid start b)
    (eq : a.render x = b.render y) : a = b := by
  cases goal <;> cases a <;> cases b <;> first | contradiction | rfl | skip
  rename_i s a b
  obtain ⟨r,g,v⟩ := a
  obtain ⟨q,t,u⟩ := b
  simp only [Result.render,Answer.render,List.cons.injEq] at eq
  obtain ⟨⟨rfl,_⟩,⟨rfl,_⟩,same⟩ := eq
  have ha : Allowed s start ⟨r,g,v⟩ := left
  have hb : Allowed s start ⟨r,g,u⟩ := right
  have hv := AutomaticOutcome.unambiguous ha.1 hb.1 same
  cases hv
  rfl

/-- All legal external tuples have a safe and exact strict-Sierra outcome
family in every heap context, including all panic cases. -/
theorem progress (h : check p c cert md rates = .ok r) (hf : f ∈ p.funcs)
    (ha : Admissible p md f args) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map Prod.fst) args
    p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length) ∧
    ∃ goal o, post p md f = some goal ∧ goal.valid (counter args) o ∧
      evaluate rates f args = .ok o ∧ Exact P f.entry V o.render ∧
      ∀ H other y, goal.valid (counter args) other → Returns P H f.entry V (other.render y) →
        other = o := by
  obtain ⟨a,ok⟩ := (accepted h).entries f hf
  obtain ⟨⟨ins,hi,typed⟩,goal,post,space⟩ := ha
  rw [a.params] at hi
  rw [a.rets] at post
  cases hi
  cases post
  obtain ⟨good,exactness⟩ := a.valid typed space
  refine ⟨by rw [typed.sizes]; exact a.sizes,a.goal,_,a.rets,good,
    by simp [evaluate,ok,typed,space],exactness,?_⟩
  intro H other y valid run
  obtain ⟨_,same⟩ := (exactness.exact H _).mp run
  exact unambiguous valid good same

/-- The evaluator accepts precisely the guarded domain, including every
terminal helper. -/
theorem domain (h : check p c cert md rates = .ok r) (hf : f ∈ p.funcs) :
    (∃ o, evaluate rates f args = .ok o) ↔ Admissible p md f args := by
  constructor
  · rintro ⟨o,ok⟩
    exact (evaluate_sound ok).1
  · intro ha
    obtain ⟨_,_,o,_,_,ok,_⟩ := progress h hf ha
    exact ⟨o,ok⟩

/-- The existing complete-certificate theorem places the actual machine
return in the same family. No trace existence assumption is hidden. -/
theorem check_sound {mem : Memory} {base : Nat} {s₀ t : Registers}
    (h : check p c cert md rates = .ok r) (ha : Admissible p md f args)
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ o ptr, evaluate rates f args = .ok o ∧
      Returns (strictMeaning p md) ⟨mem,base+c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) args) (o.render ptr) ∧
      (stackRef (o.render ptr).flatten.length).eval mem t = some (o.render ptr).flatten ∧
      t.fp = s₀.fp := by
  obtain ⟨e,hfe,pc⟩ := run.entry
  obtain ⟨enabled,N,hr,ap,rc⟩ := run.trace
  obtain ⟨size,_,o,_,_,eval,proof,_⟩ := progress h (List.of_mem_zip hfe).1 ha
  obtain ⟨vs,ret,stack,fp⟩ :=
    check_sound_typed p c cert md r (complete h) f e hfe args size mem base s₀ t N
      run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret run.fp ap rc
      (safeTyping _ _) (proof.safe _)
  obtain ⟨ptr,rfl⟩ := (proof.exact _ _).mp ret
  exact ⟨o,ptr,eval,ret,stack,fp⟩

end HairyCairoChecker.V1.Charged
