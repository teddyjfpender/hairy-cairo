import HairyCairoChecker.SierraCasm.ChargedNetworkVisit

/-! # Funded recursive graphs

The graph may contain loops, mutual calls and calls followed by arbitrary
checked continuations. Each edge must spend a strictly positive amount
of its counter plus the caller's solved reserve. The external guard uses
the full reserve. No unrestricted policy uses this admission rule.
-/

namespace HairyCairoChecker.V1.Charged.Network

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged
open Math.Charged

variable {p : Sierra} {md : Meta}

/-- Recover the exact nominal return family and entry allowance. -/
def post (rates : Pricing p md) (f : SFunc) : Option Goal := do
  let l ← layout rates
  if f.rets == [l.common.error] then return .payload
  return .user (← signature rates l.common f)

/-- Ordinary semantic typing and explicit payment of the solved reserve. -/
def Admissible (rates : Pricing p md) (f : SFunc) (args : List Sierra.Value) : Prop :=
  Automatic.Admissible p f args ∧ Admits (reserve rates f).toNat (counter args)

private structure Analysis (rates : Pricing p md) (f : SFunc) where
  ins : List Ty
  goal : Goal
  params : Automatic.inputDomains p f = some ins
  rets : post rates f = some goal
  sizes : p.sizesOf (f.params.map Prod.snd) = .ok (ins.map (·.cells.length))
  fund : (goal.room : Int) ≤ reserve rates f ∧ reserve rates f < 2^64
  inhabited : ∃ vs, Typed ins vs ∧ Admits (reserve rates f).toNat (counter vs)
  run : List Sierra.Value → Result
  valid : ∀ {vs}, Typed ins vs → Admits (reserve rates f).toNat (counter vs) →
    goal.valid (counter vs) (run vs) ∧
      Exact (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) vs) (run vs).render

private def reject {α : Type} (f : SFunc) (reason : String) : Except String α :=
  .error s!"OBL-NETWORK: entry at {f.entry}: {reason}"

private def sizesAt (p : Sierra) (f : SFunc) :
    Except String {sizes // p.sizesOf (f.params.map Prod.snd) = .ok sizes} :=
  match p.sizesOf (f.params.map Prod.snd) with
  | .ok sizes => .ok ⟨sizes,rfl⟩
  | .error _ => reject f "unknown parameter layout"

private def analyse (rates : Pricing p md) (f : SFunc) : Except String (Analysis rates f) := do
  let some graph := layout rates | reject f "unsupported charged program"
  let l := graph.common
  let ⟨sizes,hs⟩ ← sizesAt p f
  if f = l.maker then
    let ⟨maker⟩ ← makerAt p md l
    if h : f.entry = l.maker.entry ∧ f.params.map Prod.fst = [0] ∧
        Automatic.inputDomains p f = some [scalar .field] ∧ post rates f = some .payload ∧
        sizes = [1] ∧
        0 ≤ reserve rates f ∧ reserve rates f < 2^64 then
      return ⟨[scalar .field],.payload,h.2.2.1,h.2.2.2.1,hs.trans (congrArg Except.ok h.2.2.2.2.1),h.2.2.2.2.2,
        ⟨[[0]],.cons (.cons trivial .nil) .nil,by
          change 0 + (reserve rates f).toNat < 2^64
          omega⟩,fun _ => .payload,by
          intro vs typed _
          obtain ⟨x,_,rfl,_,hvs⟩ := takeCell typed
          cases hvs
          refine ⟨trivial,Exact.ofFamily (o := .payload) ?_⟩
          rw [h.1,h.2.1]
          exact fun _ => maker.family (v := x) rfl⟩
    else reject f "incorrect maker signature or solver wallet"
  if let some (_,word) := l.wrappers.find? (fun (w,_) => decide (w = f)) then
    let ⟨payload⟩ ← payloadAt p md l f word
    if h : f.params = [] ∧ Automatic.inputDomains p f = some [] ∧ post rates f = some .payload ∧
        sizes = [] ∧
        0 ≤ reserve rates f ∧ reserve rates f < 2^64 then
      return ⟨[],.payload,h.2.1,h.2.2.1,hs.trans (congrArg Except.ok h.2.2.2.1),h.2.2.2.2,
        ⟨[],.nil,by
          change 0 + (reserve rates f).toNat < 2^64
          omega⟩,fun _ => .payload,by
          intro vs typed _
          cases typed
          refine ⟨trivial,Exact.ofFamily (o := .payload) ?_⟩
          rw [h.1]
          exact fun _ => payload.family⟩
    else reject f "incorrect panic signature or solver wallet"
  let some s := signature rates l f | reject f "invalid user signature"
  let bodies ← compile rates graph
  let program ← if h : s ∈ graph.book then pure (bodies.program h)
    else reject f "unlisted recursive signature"
  let _ :: _ :: tail := s.ins | reject f "missing resource arguments"
  if h : f.entry = s.entry ∧ f.params.map Prod.fst = s.ps ∧
      s.ins = scalar .rc :: scalar .gas :: tail ∧
      Automatic.inputDomains p f = some s.ins ∧ post rates f = some (.user s) ∧
      sizes = (s.ins.map (·.cells.length)) ∧
      (s.room : Int) ≤ reserve rates f ∧ reserve rates f < 2^64 then
    return ⟨s.ins,.user s,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1 ▸ hs,h.2.2.2.2.2.2,by
        obtain ⟨xs,typed⟩ := Typed.inhabited tail
        rw [h.2.2.1]
        refine ⟨[0]::[0]::xs,.cons (.cons trivial .nil)
          (.cons (.cons (Nat.two_pow_pos 64) .nil) typed),?_⟩
        change 0 + (reserve rates f).toNat < 2^64
        obtain ⟨lower,upper⟩ := h.2.2.2.2.2.2
        omega,
      fun vs => .user (program.run vs),by
        intro vs typed enough
        rw [h.1,h.2.1]
        exact program.valid ⟨typed,funded (by omega) enough⟩⟩
  else reject f "incorrect charged signature or insufficient solver wallet"

/-- Check all signatures, every statement and the backend certificate. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (rates : Pricing p md) :
    Except String Report :=
  (Automatic.validateWith p c cert md (analyse rates)).map (·.val)

/-- Execute only on well-typed, properly funded external arguments. -/
def evaluate (rates : Pricing p md) (f : SFunc) (vs : List Sierra.Value) : Except String Result :=
  match analyse rates f with
  | .ok a =>
    if Typed a.ins vs ∧ Admits (reserve rates f).toNat (counter vs) then .ok (a.run vs)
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
    p.funcs ≠ [] ∧ ∀ f ∈ p.funcs, ∃ vs, Admissible rates f vs := by
  refine ⟨(accepted h).nonempty, fun f hf => ?_⟩
  obtain ⟨a,_⟩ := (accepted h).entries f hf
  obtain ⟨vs,ok,space⟩ := a.inhabited
  exact ⟨vs,⟨a.ins,a.params,ok⟩,space⟩

/-- The full solved entry reserve always covers the required net refund. -/
theorem reserve_bound (h : check p c cert md rates = .ok r) (hf : f ∈ p.funcs) :
    ∃ goal, post rates f = some goal ∧ (goal.room : Int) ≤ reserve rates f ∧
      reserve rates f < 2^64 := by
  obtain ⟨a,_⟩ := (accepted h).entries f hf
  exact ⟨a.goal,a.rets,a.fund⟩

theorem evaluate_sound (h : evaluate rates f args = .ok o) :
    Admissible rates f args ∧
    (∃ goal, post rates f = some goal ∧ goal.valid (counter args) o) ∧
    Exact (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) o.render := by
  unfold evaluate at h
  split at h
  · rename_i a _
    split at h
    · rename_i ok
      cases h
      obtain ⟨good,exactness⟩ := a.valid ok.1 ok.2
      exact ⟨⟨⟨_,a.params,ok.1⟩,ok.2⟩,⟨_,a.rets,good⟩,exactness⟩
    · cases h
  · cases h

/-- All legal external tuples have a safe and exact strict-Sierra outcome
family in every heap context, including all panic cases. -/
theorem progress (h : check p c cert md rates = .ok r) (hf : f ∈ p.funcs)
    (ha : Admissible rates f args) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map Prod.fst) args
    p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length) ∧
    ∃ goal o, post rates f = some goal ∧ goal.valid (counter args) o ∧
      evaluate rates f args = .ok o ∧ Exact P f.entry V o.render ∧
      ∀ H other y, goal.valid (counter args) other → Returns P H f.entry V (other.render y) →
        other = o := by
  obtain ⟨a,ok⟩ := (accepted h).entries f hf
  obtain ⟨⟨ins,hi,typed⟩,space⟩ := ha
  rw [a.params] at hi
  cases hi
  obtain ⟨good,exactness⟩ := a.valid typed space
  refine ⟨by rw [typed.sizes]; exact a.sizes,a.goal,_,a.rets,good,
    by simp [evaluate,ok,typed,space],exactness,?_⟩
  intro H other y valid run
  obtain ⟨_,same⟩ := (exactness.exact H _).mp run
  exact unambiguous valid good same

/-- The evaluator accepts precisely the guarded domain, including every
terminal helper. -/
theorem domain (h : check p c cert md rates = .ok r) (hf : f ∈ p.funcs) :
    (∃ o, evaluate rates f args = .ok o) ↔ Admissible rates f args := by
  constructor
  · rintro ⟨o,ok⟩
    exact (evaluate_sound ok).1
  · intro ha
    obtain ⟨_,_,o,_,_,ok,_⟩ := progress h hf ha
    exact ⟨o,ok⟩

/-- The existing complete-certificate theorem places the actual machine
return in the same family. No trace existence assumption is hidden. -/
theorem check_sound {mem : Memory} {base : Nat} {s₀ t : Registers}
    (h : check p c cert md rates = .ok r) (ha : Admissible rates f args)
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

end HairyCairoChecker.V1.Charged.Network
