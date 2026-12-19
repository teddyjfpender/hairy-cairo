import HairyCairoSpec.Math.Charged
import HairyCairoSpec.Refine.OutcomeSteps

/-! # Strict return families for finite gas-charged loops

Every nonterminal round must strictly decrease the actual gas input.
The executable fold uses that value for its bound. There is no assumption
that a recursive data computation, on its own, will converge.
-/

namespace HairyCairoSpec.Refine.Charged

open Sierra TypedFlow Math.Charged

/-- Three result groups. Only the third one depends on the panic address. -/
structure Answer where
  /-- Returned range-check pointer. -/
  rc : Felt
  /-- Returned gas wallet. -/
  gas : Felt
  /-- A result with no additional builtin group. -/
  result : Outcome
  deriving DecidableEq

/-- The panic array is the only unconstrained pointer. -/
def Answer.render (o : Answer) (p : Felt) : List Value :=
  [o.rc] :: [o.gas] :: o.result.render p

/-- Exact nominal user-function signature. -/
structure Signature where
  /-- First statement. -/
  entry : Nat
  /-- Ordered parameter names. -/
  ps : List Nat
  /-- Complete parameter domains. -/
  ins : List Ty
  /-- Declared panic-result type. -/
  id : Nat
  /-- Actual nominal success tuple. -/
  data : Ty
  /-- Uniform upper bound for any net refund. -/
  room : Nat
  deriving DecidableEq

/-- The pointer and gas are the first two actual argument groups. -/
def counter (args : List Value) : Nat := (part (args[1]?.getD []) 0).val

/-- A typed call also needs external headroom for its possible refund. -/
def Legal (s : Signature) (args : List Value) :=
  Typed s.ins args ∧ Admits s.room (counter args)

/-- All returns keep a 64-bit gas token and respect the funded upper bound. -/
def Allowed (s : Signature) (start : Nat) (o : Answer) : Prop :=
  (Post.result s.id s.data false).Admit o.result ∧ o.gas.val < 2^64 ∧ o.gas.val ≤ start + s.room

/-- Both safety and equality of the complete relation at all heap contexts. -/
structure Exact (P : Nat → Option PStmt) (i : Nat) (V : Env Value)
    (render : Felt → List Value) : Prop where
  /-- No ill-typed path. -/
  safe : ∀ H, ¬ IllTyped P H i V
  /-- Every raw return arises, and every address choice is realizable. -/
  exact : ∀ H vs, Returns P H i V vs ↔ ∃ ptr, vs = render ptr

variable {P : Nat → Option PStmt} {i : Nat} {V : Env Value} {s : Signature}
  {render : Felt → List Value} {args xs ps : List Nat} {vals : List Value}

/-- Reuse the proved panic helper without altering its family. -/
theorem Exact.ofFamily {o : Outcome} (all : ∀ H, Family P H i V o) :
    Exact P i V (fun ptr => o.render ptr) :=
  ⟨fun H => (all H).safe,fun H => (all H).exact⟩

theorem Exact.invoke {sem : ExecSem} {brs : List (Nat × List Nat)} {b t : Nat} {ys : List Value}
    (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some vals)
    (step : ∀ H, (sem H).pre vals ∧ (sem H).Deterministic ∧ (sem H).rel b vals ys)
    (br : brs[b]? = some (t,xs)) (len : ys.length = xs.length)
    (next : Exact P t ((V.drop args).setAll xs ys) render) : Exact P i V render := by
  constructor
  · intro H bad
    obtain ⟨pre,det,rel⟩ := step H
    cases bad with
    | here code got fail =>
      cases Option.some.inj (code.symm.trans hp)
      cases Option.some.inj (got.symm.trans hv)
      exact fail pre
    | invoke code got _ other branch _ bad =>
      cases Option.some.inj (code.symm.trans hp)
      cases Option.some.inj (got.symm.trans hv)
      obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel other
      cases Option.some.inj (branch.symm.trans br)
      exact next.safe H bad
    | _ => simp [hp] at *
  · intro H vs
    obtain ⟨pre,det,rel⟩ := step H
    rw [← next.exact H]
    constructor
    · intro result
      cases result with
      | invoke code got _ other branch _ done =>
        cases Option.some.inj (code.symm.trans hp)
        cases Option.some.inj (got.symm.trans hv)
        obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel other
        cases Option.some.inj (branch.symm.trans br)
        exact done
      | _ => simp [hp] at *
    · exact .invoke hp hv pre rel br len

/-- One checked call preserves the very same allocation address. -/
theorem Exact.call {entry : Nat} {returned : Felt → List Value}
    (hp : P i = some (.call entry ps args xs)) (hv : V.get args = some vals)
    (callee : Exact P entry (Env.ofList ps vals) returned)
    (len : ∀ p, (returned p).length = xs.length)
    (resume : ∀ H p, Total P H (i+1) ((V.drop args).setAll xs (returned p)) (render p)) :
    Exact P i V render := by
  constructor
  · intro H bad
    cases bad with
    | callIn step get bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact callee.safe H bad
    | callRet step get r _ bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      obtain ⟨p,rfl⟩ := (callee.exact H _).mp r
      exact (resume H p).safe bad
    | _ => simp [hp] at *
  · intro H vs
    constructor
    · intro done
      cases done with
      | call step get r _ result =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (get.symm.trans hv)
        obtain ⟨p,rfl⟩ := (callee.exact H _).mp r
        exact ⟨p,(resume H p).unique result⟩
      | _ => simp [hp] at *
    · rintro ⟨p,rfl⟩
      exact .call hp hv ((callee.exact H _).mpr ⟨p,rfl⟩) (len p) (resume H p).returns

/-- Either a terminal answer or one verified tail call. -/
inductive Exit where
  /-- A success or panic. -/
  | done (o : Answer)
  /-- A strictly cheaper invocation of this very signature. -/
  | again (vs : List Value)

/-- A back edge must supply a typed, strictly smaller gas value and
transport the entire eventual family through its continuation. -/
def Exit.Sound (P : Nat → Option PStmt) (s : Signature) (start i : Nat) (V : Env Value) : Exit → Prop
  | .done o => Allowed s start o ∧ Exact P i V o.render
  | .again vs => Legal s vs ∧ counter vs < start ∧
    ∀ o : Answer, Allowed s (counter vs) o → Exact P s.entry (Env.ofList s.ps vs) o.render →
      Exact P i V o.render

/-- Prepend an instruction or continuation to a verified round. -/
theorem Exit.Sound.before {start j : Nat} {W : Env Value} {e : Exit}
    (done : Exit.Sound P s start j W e)
    (prev : ∀ out, Exact P j W out → Exact P i V out) : Exit.Sound P s start i V e := by
  cases e with
  | done o => exact ⟨done.1,prev _ done.2⟩
  | again vs => exact ⟨done.1,done.2.1,fun o good tail => prev _ (done.2.2 o good tail)⟩

/-- An independent upper bound on the live gas variable at this site.
Positive refunds have no unguarded rule on the full 64-bit token. -/
structure State (s : Signature) (start : Nat) (T : Env Ty) (g : Nat) (d : Int) (V : Env Value) : Prop where
  /-- All original typing obligations. -/
  fit : Fits T V
  /-- Actual entry budget. -/
  funded : Admits s.room start
  /-- The current owner and its upper bound relative to the entry. -/
  live : ∃ x, V.find? g = some [x] ∧ Within start d x.val

/-- Checked finite path, before following the optional terminal tail call. -/
structure Flow (P : Nat → Option PStmt) (s : Signature) (i : Nat) (T : Env Ty) (g : Nat) (d : Int) where
  /-- Compute the next action from actual bindings. -/
  run : Env Value → Exit
  /-- All legal paths must be safe and exact. -/
  valid : ∀ {start V}, State s start T g d V → Exit.Sound P s start i V (run V)

/-- Executable all-input result after all recursive rounds. -/
structure Program (P : Nat → Option PStmt) (s : Signature) where
  /-- Bound to the argument vector, with no external fuel input. -/
  run : List Value → Answer
  /-- Totality, safety, exact relation and bounded output gas. -/
  valid : ∀ {vs}, Legal s vs →
    Allowed s (counter vs) (run vs) ∧ Exact P s.entry (Env.ofList s.ps vs) (run vs).render

private def rounds (ps : List Nat) (go : Env Value → Exit) : Nat → List Value → Answer
  | 0, _ => ⟨0,0,.payload⟩
  | fuel+1, vs => match go (Env.ofList ps vs) with
    | .done o => o
    | .again ws => rounds ps go fuel ws

/-- Fold the round proof over the actual strictly decreasing gas.
Even the zero gas entry must first execute its withdrawal failure path. -/
def close {g : Nat} (flow : Flow P s s.entry (Env.ofList s.ps s.ins) g 0)
    (owner : ∀ vs, Legal s vs → ∃ x, (Env.ofList s.ps vs).find? g = some [x] ∧ x.val = counter vs) :
    Program P s where
  run vs := rounds s.ps flow.run (counter vs+1) vs
  valid := by
    suffices total : ∀ fuel vs, Legal s vs → counter vs < fuel →
        let o := rounds s.ps flow.run fuel vs
        Allowed s (counter vs) o ∧ Exact P s.entry (Env.ofList s.ps vs) o.render from
      fun {vs} legal => total (counter vs + 1) vs legal (Nat.lt_succ_self _)
    intro fuel
    induction fuel with
    | zero => intro vs h low; omega
    | succ n ih =>
      intro vs legal small
      obtain ⟨x,read,eq⟩ := owner vs legal
      have step := flow.valid (start := counter vs) (V := Env.ofList s.ps vs)
        ⟨legal.1.env _,legal.2,⟨x,read,by unfold Within; omega⟩⟩
      rw [rounds]
      cases run : flow.run (Env.ofList s.ps vs) with
      | done o => rw [run] at step; exact step
      | again ws =>
        rw [run] at step
        obtain ⟨h,less,resume⟩ := step
        obtain ⟨ok,tail⟩ := ih ws h (by omega)
        exact ⟨⟨ok.1,ok.2.1,Nat.le_trans ok.2.2 (Nat.add_le_add_right (Nat.le_of_lt less) _)⟩,resume _ ok tail⟩

end HairyCairoSpec.Refine.Charged
