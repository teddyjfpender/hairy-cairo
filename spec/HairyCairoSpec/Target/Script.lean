import HairyCairoSpec.Refine.RcFlow
import HairyCairoSpec.Target.Walk
import HairyCairoSpec.Target.Zones

/-! # The plan of the reference prover

HONEST ONLY. A `Script` says what the prover writes before each statement, as a function of the
values of its arguments. `plan` reads those values from the prover's own memory through the
compiler's references. At a `call` it writes the two link cells. Nowhere else does it write.

`Serves` is the local duty of a script at one invocation: with its cells written, the code runs to
a declared exit, whatever the argument values are. It says nothing about the result, except the
range-check pointer. That the result is right follows from the refinement theorem, which holds for
every memory.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-! ## References and memory growth -/

section Mono
variable {m m' : Memory} {s : Registers}

theorem read_mono (le : m.Le m') {c : CellRef} {v : Felt} (h : c.read m s = some v) :
    c.read m' s = some v := by
  obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a, ha, le _ _ hv⟩

private theorem operand_mono (le : m.Le m') {c : DerefOrImm} {v : Felt} (h : c.eval m s = some v) :
    c.eval m' s = some v := by
  cases c with
  | deref c => exact read_mono le h
  | imm => exact h

private theorem cell_mono (le : m.Le m') {c : CellExpr} {v : Felt} (h : c.eval m s = some v) :
    c.eval m' s = some v := by
  cases c with
  | deref c => exact read_mono le h
  | doubleDeref c k =>
    simp only [CellExpr.eval, Option.bind_eq_some_iff] at *
    obtain ⟨p, hp, a, ha, hv⟩ := h
    exact ⟨p, read_mono le hp, a, ha, le _ _ hv⟩
  | imm => exact h
  | binOp op a b =>
    cases op <;> simp only [CellExpr.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at * <;>
      (obtain ⟨p, hp, a, ha, hv⟩ := h; exact ⟨p, read_mono le hp, a, operand_mono le ha, hv⟩)

private theorem mapM_mono {α β : Type} {f g : α → Option β} (h : ∀ a b, f a = some b → g a = some b) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, e => e
  | x :: xs, ys, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at *
    obtain ⟨y, hy, zs, hz, r⟩ := e
    exact ⟨y, h _ _ hy, zs, mapM_mono h hz, r⟩

theorem refs_mono (le : m.Le m') {rs : List RefExpr} {vs : List Sierra.Value} (h : evalRefs m s rs = some vs) :
    evalRefs m' s rs = some vs :=
  mapM_mono (fun _ _ => mapM_mono fun _ _ => cell_mono le) h

theorem agree_mono (le : m.Le m') {E : Env RefExpr} {V : Env Sierra.Value} (h : Agree m s E V) :
    Agree m' s E V := fun x r e => by
  obtain ⟨v, hv, he⟩ := h x r e
  exact ⟨v, hv, mapM_mono (fun _ _ => cell_mono le) he⟩

theorem loaded_mono (le : m.Le m') {a : Nat} {ws : List Int} (h : Loaded m a ws) : Loaded m' a ws :=
  fun k hk => le _ _ (h k hk)

end Mono

/-! ## The local duty -/

/-- What a script may write at a statement with code `c`. -/
structure Advice.Fits (a : Advice) (c : Compiled) (ap : Nat) : Prop where
  /-- Not more stack than code. -/
  stack : a.stack.length ≤ c.size
  /-- Not more range checks than code. -/
  checks : a.checks.length ≤ c.size
  /-- Not more array cells than code. -/
  heap : a.heap.2.length ≤ c.size
  /-- Every range check is legal. -/
  small : ∀ x ∈ a.checks, x.val < 2 ^ 128
  /-- Range checks only through the pointer. -/
  site : c.rcBase = none → a.checks = []
  /-- A new array starts at its window, and its address is written. -/
  fresh : ∀ p, a.fresh = some p → p = Felt.ofNat' (heapAt ap) ∧ 0 < a.stack.length ∧ a.heap.2 = []

/-- Control leaves through a declared branch, the outputs are set, and the range-check pointer has
passed exactly the cells that were written. -/
def Leaves (c : Compiled) (m : Memory) (s : Registers) (a : Advice) (cur : Nat)
    (G : Nat → List Sierra.Value → Prop) (pc d : Nat) : Prop :=
  ∃ b br outs, c.branches[b]? = some br ∧ pc = br.exit.pc s.pc c.size ∧ d = br.apChange ∧
    a.stack.length ≤ d ∧ evalRefs m ⟨pc, s.ap + d, s.fp⟩ br.outs = some outs ∧
    (c.rcBase.isSome = true → outs.head? = some [Felt.ofNat' (cur + a.checks.length)]) ∧
    (∀ p, a.fresh = some p → outs = [[p, p]]) ∧ G b outs

/-- **The local duty** for argument values that satisfy `pre`. `G` is what the outputs satisfy
beyond the refinement theorem, for operations whose result is only proved by a later statement. -/
structure Serves (c : Compiled) (pre : List Sierra.Value → Prop) (ins : List RefExpr)
    (adv : List Sierra.Value → Nat → Advice) (G : List Sierra.Value → Nat → List Sierra.Value → Prop) : Prop where
  /-- The amounts are right. -/
  fits : ∀ vals ap, pre vals → vals.map List.length = ins.map List.length → ap < 2 ^ 64 →
    (adv vals ap).Fits c ap
  /-- The code runs. -/
  walks : ∀ (m : Memory) (s : Registers) (vals : List Sierra.Value) (cur : Nat),
    evalRefs m s ins = some vals → pre vals → s.ap < 2 ^ 64 → s.pc + c.size < 2 ^ 64 → cur < 2 ^ 64 →
    (∀ cell k, c.rcBase = some (cell, k) → ∃ P : Felt, cell.read m s = some P ∧ P.val + k = cur) →
    (adv vals s.ap).Written m s.ap cur →
    Walk m s (Leaves c m s (adv vals s.ap) cur (G vals)) c.code 0 0 0

/-! ## The plan -/

/-- What the prover does at each statement, with untrusted bookkeeping that `Site` checks. -/
structure Script where
  /-- Cells to write before an invocation, from the argument values and `ap`. -/
  adv : Nat → List Sierra.Value → Nat → Advice
  /-- Where the range-check pointer is. -/
  car : RcCert
  /-- Bound on the steps, the stack and the range checks from a statement to the return. -/
  weight : Nat → Nat
  /-- An array that still has unset cells at its end, and how many. -/
  opens : Nat → Option (Nat × Nat)
  /-- Variables that hold a correct product token. -/
  claims : Nat → List Nat

/-- The statement whose code starts at `pc`. -/
def startAt (A : Annot) (base pc : Nat) : Option Nat :=
  (List.range A.n).find? fun i => base + A.pcOf i == pc && decide (0 < A.size i)

/-- End of the used range checks, read through the pointer of the statement. -/
def cursor (c : Compiled) (m : Memory) (s : Registers) : Option Nat :=
  match c.rcBase with
  | some (cell, k) => (cell.read m s).map (·.val + k)
  | none => some 0

/-- **The plan** for the annotated program at `base`. -/
def plan (A : Annot) (Q : Script) (base : Nat) : Plan := fun m u =>
  match startAt A base u.pc with
  | none => some []
  | some i =>
    match A.stmt i with
    | some (.invoke _ args _) => do
      let E ← A.env i
      let c ← A.comp i
      let ins ← E.get args
      let vals ← evalRefs m u ins
      let cur ← cursor c m u
      pure ((Q.adv i vals u.ap).writes u.ap cur)
    | some (.call ..) => some [(u.ap, Felt.ofNat' u.fp), (u.ap + 1, Felt.ofNat' (u.pc + 2))]
    | _ => some []

section Lookup
variable {A : Annot} {base i pc : Nat}

/-- A statement with code is found at its first word. -/
theorem startAt_self (layout : A.Contiguous) (hi : i < A.n) (pos : 0 < A.size i) :
    startAt A base (base + A.pcOf i) = some i := by
  unfold startAt
  cases h : (List.range A.n).find? fun j => base + A.pcOf j == base + A.pcOf i && decide (0 < A.size j) with
  | none =>
    have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    simp [pos] at this
  | some j =>
    have found := List.find?_some h
    have mem := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at found
    rw [rcSized_eq layout mem hi found.2 pos (by omega)]

/-- Nothing starts inside a statement. -/
theorem startAt_inside (layout : A.Contiguous) (hi : i < A.n) (lo : base + A.pcOf i < pc)
    (up : pc < base + A.pcOf i + A.size i) : startAt A base pc = none := by
  unfold startAt
  refine List.find?_eq_none.mpr fun j hj => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
  intro eq _
  exact pc_between layout hi (List.mem_range.mp hj) (by omega) (by omega)

end Lookup

/-- A rising run in which the plan is silent. -/
theorem Climb.plays {π : Plan} {fin hi lo n : Nat} {m : Memory} {x t : Registers}
    (h : Climb m hi lo n x t) (away : ∀ pc, lo ≤ pc → pc < hi → pc ≠ fin)
    (silent : ∀ y : Registers, lo ≤ y.pc → y.pc < hi → π m y = some []) :
    Plays π fin n ⟨m, x⟩ ⟨m, t⟩ := by
  induction h with
  | done => exact .refl _
  | @step _ _ x y _ a b _ d _ ih =>
    refine .step (τ := ⟨m, y⟩) (away _ a b) ⟨[], silent _ a b, rfl, d⟩ (ih ?_ ?_)
    · exact fun pc h => away pc (by omega)
    · exact fun y h => silent y (by omega)

theorem Plays.append {π : Plan} {fin n k : Nat} {σ τ υ : Config} (h : Plays π fin n σ τ)
    (g : Plays π fin k τ υ) : Plays π fin (n + k) σ υ := by
  induction h with
  | refl => simpa using g
  | step a b _ ih =>
    rw [Nat.add_right_comm]
    exact .step a b (ih g)

end HairyCairoSpec.Target
