import HairyCairoSpec.Refine.Runner

/-! # Calls and inlined subroutines

A fixed-cost fragment has the original implementation proof. A dynamic
one has a positive accounting obligation in its own relation, checked
on the actual run. Its AP can only advance, and no static AP offset can
be assumed at its successor. The AP bound at every prefix is the same
one the calls theorem already requires for reachable program states.
-/

namespace HairyCairoSpec.Casm

/-- A run whose states, except the last, all satisfy `inside` (a predicate on the whole register
file, so a frame can be told apart by `fp`). -/
inductive RunS (mem : Memory) (inside : Registers → Prop) : Nat → Registers → Registers → Prop where
  /-- Stop here. -/
  | done (s : Registers) : RunS mem inside 0 s s
  /-- Take a step from inside, then continue. -/
  | step {n : Nat} {s t u : Registers} :
      inside s → Step mem s t → RunS mem inside n t u → RunS mem inside (n + 1) s u

namespace RunS

variable {mem : Memory}

/-- A run stays a run under a weaker predicate. -/
theorem mono {inside inside' : Registers → Prop} (hw : ∀ x, inside x → inside' x) :
    ∀ {n : Nat} {s t : Registers}, RunS mem inside n s t → RunS mem inside' n s t
  | _, _, _, .done s => .done s
  | _, _, _, .step hin hs hr => .step (hw _ hin) hs (mono hw hr)

/-- Runs compose. -/
theorem append {inside : Registers → Prop} :
    ∀ {n m : Nat} {s t u : Registers}, RunS mem inside n s t → RunS mem inside m t u →
      RunS mem inside (n + m) s u
  | _, _, _, _, _, .done _, h => by simpa using h
  | _, _, _, _, _, .step hin hs hr, h => by
    have := RunS.step hin hs (append hr h)
    simpa [Nat.add_right_comm] using this

/-- A run whose predicate implies one on the pc is a `RunIn`. -/
theorem toRunIn {inside : Registers → Prop} {P : Nat → Prop} (hw : ∀ x, inside x → P x.pc) :
    ∀ {n : Nat} {s t : Registers}, RunS mem inside n s t → RunIn mem P n s t
  | _, _, _, .done s => .done s
  | _, _, _, .step hin hs hr => .step (hw _ hin) hs (toRunIn hw hr)

/-- **Splitting a run** at the first state that leaves `inner`. -/
theorem split {outer : Registers → Prop} (inner : Registers → Prop) :
    ∀ {n : Nat} {s t : Registers}, RunS mem outer n s t →
      ∃ m w, m ≤ n ∧ RunS mem (fun x => inner x ∧ outer x) m s w ∧
        RunS mem outer (n - m) w t ∧ (¬ inner w ∨ (w = t ∧ m = n))
  | _, _, _, .done s => ⟨0, s, Nat.le_refl _, .done s, .done s, Or.inr ⟨rfl, rfl⟩⟩
  | _, s, t, .step (t := v) (n := k) hin hs hr => by
    by_cases hi : inner s
    · obtain ⟨m, w, hm, hp, hrest, hw⟩ := split inner hr
      refine ⟨m + 1, w, by omega, .step ⟨hi, hin⟩ hs hp, ?_, ?_⟩
      · have : k + 1 - (m + 1) = k - m := by omega
        rw [this]; exact hrest
      · rcases hw with hw | ⟨rfl, rfl⟩
        · exact Or.inl hw
        · exact Or.inr ⟨rfl, rfl⟩
    · exact ⟨0, s, by omega, .done s, by simpa using RunS.step hin hs hr, Or.inl hi⟩

end RunS

end HairyCairoSpec.Casm

namespace HairyCairoSpec.Casm

/-- Strengthen a prefix using a bound on every reachable state. -/
theorem RunS.bounded {mem : Memory} {outer live : Registers → Prop}
    {s t : Registers} {n : Nat} (h : RunS mem outer n s t)
    (sub : ∀ u, outer u → live u)
    (bound : ∀ m v, RunS mem live m s v → v.ap < 2 ^ 64) :
    RunS mem (fun u => outer u ∧ u.ap < 2 ^ 64) n s t := by
  induction h with
  | done => exact .done _
  | step hin step _ ih =>
    refine .step ⟨hin, bound 0 _ (.done _)⟩ step (ih ?_)
    intro k v path
    exact bound (k+1) v (.step (sub _ hin) step path)

end HairyCairoSpec.Casm

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A trace relation over memory, inputs, branch, outputs, step count
and AP growth, in that order. -/
abbrev Accounting := Heap → List Value → Nat → List Value → Nat → Nat → Prop

/-- A dynamic invocation has no static AP promise. -/
def apDelta (account : Option Accounting) (br : BranchImpl) : Option Nat :=
  match account with
  | none => some br.apChange
  | some _ => none

/-- The dynamic proof must explain the actual AP delta and VM steps.
The fixed-count fields of the branch are never used for this case. -/
def Compiled.Dynamic (c : Compiled) (account : Accounting) (sem : ExecSem)
    (ins : List RefExpr) : Prop :=
  ∀ limit mem s t n vs,
    c.Setting (sem ⟨mem, limit⟩) ins mem s vs → s.pc + c.size < 2 ^ 64 → s.fp < 2 ^ 64 →
    RunS mem (fun u => InRange s.pc c.size u.pc ∧ u.ap < 2 ^ 64) n s t →
    ¬ InRange s.pc c.size t.pc →
    ∃ b outs br d, c.branches[b]? = some br ∧ t.pc = br.exit.pc s.pc c.size ∧
      t.ap = s.ap + d ∧ t.fp = s.fp ∧ evalRefs mem t br.outs = some outs ∧
      (sem ⟨mem, limit⟩).rel b vs outs ∧ account mem vs b outs n d

/-- Only dynamic fragments opt into the second proof. -/
def Compiled.Certified (c : Compiled) (account : Option Accounting) (helper : Option RetSite)
    (sem : ExecSem) (ins : List RefExpr) : Prop :=
  match account with
  | none => c.Realizes helper sem ins
  | some cost => helper = none ∧ c.Dynamic cost sem ins

/-- Common consequences of a fixed step theorem or a dynamic trace proof. -/
theorem Compiled.Certified.transfer {c : Compiled} {account : Option Accounting}
    {helper : Option RetSite} {sem : ExecSem} {ins : List RefExpr} {mem : Memory}
    {s t : Registers} {n : Nat} {vals : List Value} {base size offset : Nat}
    {ws : List Int} {enabled : Bool}
    (proof : c.Certified account helper sem ins)
    (place : helper.all (fun r => r.placed size offset ws) = true)
    (start : s.pc = base+offset) (load : Loaded mem base ws)
    (bounded : base + ws.length < 2 ^ 64) (fit : s.pc + c.size < 2 ^ 64)
    (setting : c.Setting (sem ⟨mem, base + ws.length⟩) ins mem s vals)
    (frame : s.fp < 2 ^ 64)
    (after : 0 < c.size → ∀ v, Step mem s v → v.ap < 2 ^ 64)
    (run : RunS mem (fun x => (fragmentPc helper s.pc c.size x.pc ∧
      programPc mem enabled base size (base + ws.length) x.pc) ∧ x.ap < 2 ^ 64) n s t)
    (exit : ¬ fragmentPc helper s.pc c.size t.pc) :
    ∃ b outs br, c.branches[b]? = some br ∧ t.pc = br.exit.pc s.pc c.size ∧
      s.ap ≤ t.ap ∧ (∀ d, apDelta account br = some d → t.ap = s.ap + d) ∧ t.fp = s.fp ∧
      evalRefs mem t br.outs = some outs ∧ (sem ⟨mem, base + ws.length⟩).rel b vals outs := by
  cases account with
  | none =>
    have fixed : c.Realizes helper sem ins := proof
    obtain ⟨b, outs, br, hb, pc, ap, fp, _, output, rel⟩ :=
      fixed.outcome (enabled := enabled) place start load bounded setting frame after
        (run.toRunIn fun _ h => h.1) exit
    exact ⟨b, outs, br, hb, pc, by omega, fun _ eq => by cases eq; exact ap, fp, output, rel⟩
  | some cost =>
    obtain ⟨rfl, dynamic⟩ := proof
    obtain ⟨b, outs, br, d, hb, pc, ap, fp, output, rel, _⟩ :=
      dynamic _ _ _ _ _ _ setting fit frame
        (run.mono fun _ h => ⟨by simpa [fragmentPc] using h.1.1, h.2⟩) (fun h => exit (.inl h))
    exact ⟨b, outs, br, hb, pc, by omega, (fun _ eq => by cases eq), fp, output, rel⟩

end HairyCairoSpec.Refine
