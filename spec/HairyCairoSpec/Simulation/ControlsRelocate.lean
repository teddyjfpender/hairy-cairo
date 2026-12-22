import HairyCairoSpec.Sierra.Libfuncs.Array
import HairyCairoSpec.Sierra.Libfuncs.Felt252
import HairyCairoSpec.Simulation.Lowered
import HairyCairoSpec.Simulation.RelocateSound

/-! # Controls for passes over Sierra-like programs

A recursive function that shows an event at each level and returns a fresh array, first as blocks and
then as linear code with other variable names, alignments and one `goto` removed. The accepted
witness gives preservation for every argument and heap. Single changes of the witness or of the code
are refused, and each changed program that matters is shown to be wrong.
-/

namespace HairyCairoSpec.Simulation.ControlsRelocate

open HairyCairoSpec.Source
open Sierra Refine Refine.SierraSteps

/-- Subtract one. -/
def pred : LibfuncSem where
  branches := 1
  pre ins := ∃ a, ins = [[a]]
  rel b ins outs := b = 0 ∧ ∃ a, ins = [[a]] ∧ outs = [[a - 1]]

/-- Return a slice of one cell. -/
def slice : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ outs = [[0, 1]]

/-- The declarations. No program below should use `slice`. -/
def sem : Operations
  | 0, _ => some fun _ => felt252IsZero
  | 1, _ => some fun _ => arrayNew
  | 2, _ => some fun _ => pred
  | 3, _ => some fun _ => slice
  | _, _ => none

/-- `pred` shows its operand. -/
def ev : Nat → Events Sierra.Value := fun lib _ ins _ _ => if lib = 2 then ins else []

/-- Blocks: `main(x) = count(x)`, and `count(n)` recurses until zero and returns a new array. -/
def source : Listing where
  rows := #[
    .call 2 [5] [7] [8],
    .ret [8],
    .op 0 2 [5] [(3, []), (6, [6])],
    .op 1 4 [] [(4, [10])],
    .skip 5,
    .ret [10],
    .op 2 7 [6] [(7, [11])],
    .call 2 [5] [11] [12],
    .ret [12]]
  funcs := #[(0, [7])]

/-- Linear code. Statements 3 and 6 are alignments and the jump is gone. -/
def linear : Listing where
  rows := #[
    .call 2 [0] [0] [1],
    .ret [1],
    .op 0 2 [0] [(3, []), (6, [1])],
    .skip 4,
    .op 1 4 [] [(5, [1])],
    .ret [1],
    .skip 7,
    .op 2 7 [1] [(8, [2])],
    .call 2 [0] [2] [3],
    .ret [3]]
  funcs := #[(0, [0])]

private def go (k : Nat) : Edge := ⟨.jump k, true, true⟩

/-- The witness. Node 5 is the removed jump. Nodes 3 and 7 are the alignments. -/
def witness : Witness Place where
  format := "hc-cert/relocate/v1"
  entries := [0]
  nodes := #[
    ⟨0, 0, [⟨.call 2 1, true, true⟩], ⟨0, 0, [(7, 0)]⟩⟩,
    ⟨0, 0, [⟨.ret, true, true⟩], ⟨1, 1, [(8, 1)]⟩⟩,
    ⟨0, 0, [go 3, go 7], ⟨2, 2, [(5, 0)]⟩⟩,
    ⟨1, 0, [⟨.jump 4, false, true⟩], ⟨3, 3, []⟩⟩,
    ⟨0, 0, [go 5], ⟨3, 4, []⟩⟩,
    ⟨0, 1, [⟨.jump 6, true, false⟩], ⟨4, 5, [(10, 1)]⟩⟩,
    ⟨0, 0, [⟨.ret, true, true⟩], ⟨5, 5, [(10, 1)]⟩⟩,
    ⟨1, 0, [⟨.jump 8, false, true⟩], ⟨6, 6, [(6, 1)]⟩⟩,
    ⟨0, 0, [go 9], ⟨6, 7, [(6, 1)]⟩⟩,
    ⟨0, 0, [⟨.call 2 10, true, true⟩], ⟨7, 8, [(11, 2)]⟩⟩,
    ⟨0, 0, [⟨.ret, true, true⟩], ⟨8, 9, [(12, 3)]⟩⟩]

theorem accepted : Relocate.checker.refusals source linear witness = [] := by decide +kernel

/-- The level, with every heap allowed and the returned cells as the outcome. -/
abbrev level (ev : Nat → Events Sierra.Value) : Machine Listing Felt Sierra.Value (List Sierra.Value) :=
  Listing.machine sem (fun a => (0, [[a]])) (fun _ _ => True) (fun _ _ => True) (fun _ _ => id) ev Eq

/-- A context to exhibit runs in. -/
def context : RunContext := ⟨fun _ => none, 0⟩

/-! ## The source is defined -/

/-- What the function returns: one empty array, at any address. -/
def Empty (vs : List Sierra.Value) : Prop := ∃ p : Felt, vs = [[p, p]]

/-- All paths finish and return an empty array. -/
private def Good (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Sierra.Value) : Prop :=
  AllPaths P H i V ∧ ∀ vs, Returns P H i V vs → Empty vs

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Sierra.Value}

private theorem good_ret {args : List Nat} {vs : List Sierra.Value} (hp : P i = some (.ret args))
    (hv : V.get args = some vs) (q : Empty vs) : Good P H i V := by
  refine ⟨.ret hp hv, fun vs h => ?_⟩
  cases h with
  | ret p v' => cases hp.symm.trans p; cases hv.symm.trans v'; exact q
  | invoke p => cases hp.symm.trans p
  | call p => cases hp.symm.trans p

private theorem good_op {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    {vals : List Sierra.Value} (hp : P i = some (.invoke sem args brs))
    (hv : V.get args = some vals) (pre : (sem H).pre vals) (some_ : ∃ b outs, (sem H).rel b vals outs)
    (next : ∀ b outs, (sem H).rel b vals outs → ∃ t xs, brs[b]? = some (t, xs) ∧
      outs.length = xs.length ∧ Good P H t ((V.drop args).setAll xs outs)) : Good P H i V := by
  refine ⟨.invoke hp hv pre some_ (fun b outs r => ?_) (fun b outs t xs r e => ?_), fun vs h => ?_⟩
  · obtain ⟨t, xs, e, l, _⟩ := next b outs r; exact ⟨t, xs, e, l⟩
  · obtain ⟨t', xs', e', _, g⟩ := next b outs r; cases e.symm.trans e'; exact g.1
  · cases h with
    | ret p => cases hp.symm.trans p
    | call p => cases hp.symm.trans p
    | invoke p v' _ r e _ rest =>
      cases hp.symm.trans p; cases hv.symm.trans v'
      obtain ⟨t', xs', e', _, g⟩ := next _ _ r
      cases e.symm.trans e'
      exact g.2 vs rest

private theorem good_call {entry x : Nat} {ps args : List Nat} {vals : List Sierra.Value}
    (hp : P i = some (.call entry ps args [x])) (hv : V.get args = some vals)
    (callee : Good P H entry (Env.ofList ps vals))
    (next : ∀ v, Empty [v] → Good P H (i + 1) ((V.drop args).setAll [x] [v])) : Good P H i V := by
  refine ⟨.call hp hv callee.1 (fun rets r => ?_) (fun rets r => ?_), fun vs h => ?_⟩
  · obtain ⟨v, rfl⟩ := callee.2 rets r; rfl
  · obtain ⟨v, rfl⟩ := callee.2 rets r; exact (next _ ⟨v, rfl⟩).1
  · cases h with
    | ret p => cases hp.symm.trans p
    | invoke p => cases hp.symm.trans p
    | call p v' r l rest =>
      cases hp.symm.trans p; cases hv.symm.trans v'
      obtain ⟨v, rfl⟩ := callee.2 _ r
      exact (next _ ⟨v, rfl⟩).2 vs rest

private theorem val_pred {a : Felt} (h : a ≠ 0) : (a - 1).val < a.val := by
  have pos : 0 < a.val := Nat.pos_of_ne_zero fun z => h (Fin.ext z)
  have one : (1 : Felt).val = 1 := by decide +kernel
  have lt := a.isLt
  rw [Fin.sub_def, one]
  show (_ - 1 + a.val) % _ < _
  rw [show ∀ p : Nat, 0 < p → p - 1 + a.val = (a.val - 1) + p by omega]
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · omega

private theorem count_good (H : RunContext) (n : Nat) : ∀ a : Felt, a.val = n →
    Good (source.code sem) H 2 (Env.ofList [5] [[a]]) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro a h
  refine good_op (sem := fun _ => felt252IsZero) rfl rfl ⟨a, rfl⟩ ?_ ?_
  · by_cases z : a = 0
    · exact ⟨0, [], a, rfl, .inl ⟨rfl, z, rfl⟩⟩
    · exact ⟨1, _, a, rfl, .inr ⟨rfl, z, rfl⟩⟩
  rintro b outs ⟨x, hx, ⟨rfl, _, rfl⟩ | ⟨rfl, ne, rfl⟩⟩
  · refine ⟨_, _, rfl, rfl, good_op (sem := fun _ => arrayNew) rfl rfl rfl ⟨0, _, rfl, rfl, 0, rfl⟩ ?_⟩
    rintro b outs ⟨rfl, _, p, rfl⟩
    refine ⟨_, _, rfl, rfl, good_op (sem := fun _ => nothing) rfl rfl rfl ⟨0, _, rfl, rfl, rfl⟩ ?_⟩
    rintro b outs ⟨rfl, _, rfl⟩
    exact ⟨_, _, rfl, rfl, good_ret rfl rfl ⟨p, rfl⟩⟩
  · cases hx
    refine ⟨_, _, rfl, rfl, good_op (sem := fun _ => pred) rfl rfl ⟨_, rfl⟩ ⟨0, _, rfl, _, rfl, rfl⟩ ?_⟩
    rintro b outs ⟨rfl, y, hy, rfl⟩
    cases hy
    exact ⟨_, _, rfl, rfl, good_call rfl rfl (ih _ (h ▸ val_pred ne) _ rfl)
      fun _ q => good_ret rfl rfl q⟩

private theorem main_good (H : RunContext) (a : Felt) :
    Good (source.code sem) H 0 (Env.ofList [7] [[a]]) :=
  good_call rfl rfl (count_good H _ a rfl) fun _ q => good_ret rfl rfl q

/-- The source is defined at every argument. Its proof uses the existing all-path result. -/
theorem defined : Defined (level ev).semantics source := by
  refine Machine.defined_of_ok ⟨0⟩ trivial (fun _ => ⟨context, trivial⟩)
    (fun _ _ _ => ⟨_, _, rfl, rfl⟩) ?_
  rintro a H _ _ ⟨_, e, rfl⟩
  cases e
  exact sierra_settles (SierraSteps.finishes (main_good H a).1 fun _ _ => trivial)
    fun vs _ => ⟨vs, rfl⟩

/-- Every context is honest here, so nothing more is possible than what an honest run shows. -/
theorem settled : (level ev).Settled source := Machine.settled_of_closed _ _ fun _ _ => id

/-- **Preservation** with recursion, allocation, renamed variables, two alignments and a removed
jump. Every premise of `relocated` is met. -/
theorem preserved : Preserves (level ev).semantics (level ev).semantics source linear :=
  Relocate.relocated accepted defined settled

/-- The same from facts about the linear program alone. -/
theorem preserved_back : Preserves (level ev).semantics (level ev).semantics source linear :=
  Relocate.relocated_back accepted preserved.target (Machine.settled_of_preserves preserved)

/-- A run whose events complete `seen` to `all`. -/
private def Run (m : Lts State Sierra.Value (List Sierra.Value)) (seen all : List Sierra.Value)
    (s t : State) : Prop :=
  ∃ n es, m.Steps n s es t ∧ seen ++ es = all

private theorem Run.done {m : Lts State Sierra.Value (List Sierra.Value)} {seen all t}
    (h : seen = all) : Run m seen all t t := ⟨0, [], .refl _, by simp [h]⟩

private theorem Run.more {m : Lts State Sierra.Value (List Sierra.Value)} {seen all s e u t}
    (a : m.step s e u) (r : Run m (seen ++ e) all u t) : Run m seen all s t := by
  obtain ⟨n, es, r, h⟩ := r
  exact ⟨n + 1, _, .cons a r, by rw [← h, List.append_assoc]⟩

/-- One small step of a closed run. -/
local macro "advance" : tactic => `(tactic| first
  | exact Run.done (by decide +kernel)
  | refine Run.more ⟨rfl, .call rfl rfl⟩ ?_
  | refine Run.more ⟨rfl, .ret rfl rfl⟩ ?_
  | refine Run.more ⟨rfl, .resume rfl⟩ ?_
  | refine Run.more ⟨rfl, .select rfl rfl⟩ ?_
  | refine Run.more ⟨rfl, .invoke (sem := fun _ => nothing) rfl rfl rfl ⟨rfl, rfl, rfl⟩⟩ ?_
  | refine Run.more ⟨rfl, .invoke (sem := fun _ => arrayNew) rfl rfl rfl ⟨rfl, rfl, 0, rfl⟩⟩ ?_
  | refine Run.more ⟨rfl, .invoke (sem := fun _ => pred) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩⟩ ?_
  | refine Run.more ⟨rfl, .invoke (sem := fun _ => felt252IsZero) rfl rfl ⟨_, rfl⟩
      ⟨_, rfl, .inl ⟨rfl, by decide +kernel, rfl⟩⟩⟩ ?_
  | refine Run.more ⟨rfl, .invoke (sem := fun _ => felt252IsZero) rfl rfl ⟨_, rfl⟩
      ⟨_, rfl, .inr ⟨rfl, by decide +kernel, rfl⟩⟩⟩ ?_)

/-- The events are not trivial: argument 2 shows 2, then 1. -/
theorem shows_levels : (level ev).semantics.possible linear 2 ⟨[[2], [1]], [[0, 0]]⟩ := by
  have run : Run (sierra (linear.code sem) context (linear.emit ev) Eq) [] [[2], [1]]
      (.running 0 (Env.ofList [0] [[2]]) []) (.reply [[0, 0]] []) := by
    repeat advance
  obtain ⟨n, _, run, rfl⟩ := run
  exact ⟨context, _, n, trivial, ⟨_, rfl, rfl⟩, _, run, _, rfl, rfl⟩

/-! ## Changes of the witness -/

private def at_ (k : Nat) (f : Node Place → Node Place) : Witness Place :=
  { witness with nodes := witness.nodes.modify k f }

private def names (q : Listing) (w : Witness Place) : List String :=
  ((Relocate.checker.refusals source q w).map (·.obligation.id)).eraseDups

/-- An unrelated variable, crossed arms, an edge to the wrong node, a forgotten node, a claim that
the target rests during an operation, and equal ranks across a removed jump. -/
theorem witness_refused :
    names linear (at_ 8 fun n => { n with data := ⟨6, 7, [(5, 1)]⟩ }) =
      ["OBL-MOVE-LIVE", "OBL-MOVE-OPERAND"] ∧
    names linear (at_ 2 fun n => { n with edges := n.edges.reverse }) =
      ["OBL-MOVE-TARGET", "OBL-MOVE-LIVE"] ∧
    names linear (at_ 4 fun n => { n with edges := [go 6] }) = ["OBL-MOVE-TARGET"] ∧
    names linear { witness with nodes := witness.nodes.pop } =
      ["OBL-SIM-RESUME", "OBL-MOVE-TARGET"] ∧
    names linear (at_ 5 fun n => { n with targetRank := 0 }) = ["OBL-SIM-RANK-TARGET"] := by
  decide +kernel

/-! ## Changes of the program -/

/-- The alignment after the zero test jumps to itself. -/
def spinning : Listing := { linear with rows := linear.rows.set! 3 (.skip 3) }

/-- Node 3 follows it. -/
def spinWitness : Witness Place := at_ 3 fun n => { n with edges := [⟨.jump 3, false, true⟩] }

private theorem spins {H : RunContext} {s : State}
    (fin : (sierra (spinning.code sem) H (spinning.emit ev) Eq).Terminates s) :
    (∀ V k, s ≠ .running 3 V k) ∧ ∀ V k, s ≠ .select [(3, [])] 0 V [] k := by
  induction fin with
  | intro s _ ih =>
    constructor
    · rintro V k rfl
      exact (ih _ ⟨_, rfl, .invoke (sem := fun _ => nothing) rfl rfl rfl ⟨rfl, rfl, rfl⟩⟩).2 _ _ rfl
    · rintro V k rfl
      exact (ih _ ⟨_, rfl, .select rfl rfl⟩).1 _ _ rfl

/-- **The ranks are needed.** They are all that refuses this witness, and at zero the changed
program runs for ever. -/
theorem spinning_refused : names spinning spinWitness = ["OBL-SIM-RANK-SOURCE"] ∧
    ¬ Preserves (level ev).semantics (level ev).semantics source spinning := by
  refine ⟨by decide +kernel, fun h => h.safe 0 ⟨context, trivial, .inr ⟨_, ⟨_, rfl, rfl⟩, ?_⟩⟩⟩
  rintro ⟨_, fin⟩
  rcases fin with ⟨_, next⟩
  rcases next _ ⟨_, rfl, .call rfl rfl⟩ with ⟨_, next⟩
  rcases next _ ⟨_, rfl, .invoke (sem := fun _ => felt252IsZero) rfl rfl ⟨0, rfl⟩
    ⟨0, rfl, .inl ⟨rfl, rfl, rfl⟩⟩⟩ with ⟨_, next⟩
  exact (spins (next _ ⟨_, rfl, .select rfl rfl⟩)).1 _ _ rfl

/-- `main` calls its own return statement, so it gives back its argument. -/
def echoing : Listing := { linear with rows := linear.rows.set! 0 (.call 1 [1] [0] [1]) }

theorem echoing_wrong : ¬ Preserves (level ev).semantics (level ev).semantics source echoing := by
  intro h
  have run : Run (sierra (echoing.code sem) context (echoing.emit ev) Eq) [] []
      (.running 0 (Env.ofList [0] [[1]]) []) (.reply [[1]] []) := by
    repeat advance
  obtain ⟨n, _, run, rfl⟩ := run
  have run : (level ev).semantics.possible echoing 1 ⟨[], [[1]]⟩ :=
    ⟨context, _, n, trivial, ⟨_, rfl, rfl⟩, _, run, _, rfl, rfl⟩
  obtain ⟨H, _, n, _, ⟨_, e, rfl⟩, run⟩ := h.reflect _ _ run
  cases e
  obtain ⟨_, ret, rfl⟩ := (sierra_returns _).mp ⟨n, _, run⟩
  obtain ⟨p, h⟩ := (main_good H 1).2 _ ret
  cases h

/-- No witness at all is accepted for it. -/
theorem echoing_refused (w : Witness Place) :
    Relocate.checker.refusals source echoing w ≠ [] :=
  fun ok => echoing_wrong (Relocate.relocated ok defined settled)

/-- The callee returns a slice of one cell where it should return a new array. -/
def slicing : Listing := { linear with rows := linear.rows.set! 4 (.op 3 4 [] [(5, [1])]) }

/-- **What an operation does belongs to the claim.** Only its declaration differs. -/
theorem slicing_wrong : ¬ Preserves (level ev).semantics (level ev).semantics source slicing := by
  intro h
  have run : Run (sierra (slicing.code sem) context (slicing.emit ev) Eq) [] []
      (.running 0 (Env.ofList [0] [[0]]) []) (.reply [[0, 1]] []) := by
    advance; advance; advance; advance; advance
    refine Run.more ⟨rfl, .invoke (sem := fun _ => slice) rfl rfl rfl ⟨rfl, rfl, rfl⟩⟩ ?_
    repeat advance
  obtain ⟨n, _, run, rfl⟩ := run
  have run : (level ev).semantics.possible slicing 0 ⟨[], [[0, 1]]⟩ :=
    ⟨context, _, n, trivial, ⟨_, rfl, rfl⟩, _, run, _, rfl, rfl⟩
  obtain ⟨H, _, n, _, ⟨_, e, rfl⟩, run⟩ := h.reflect _ _ run
  cases e
  obtain ⟨_, ret, rfl⟩ := (sierra_returns _).mp ⟨n, _, run⟩
  obtain ⟨p, h⟩ := (main_good H 0).2 _ ret
  simp only [List.cons.injEq, and_true] at h
  exact absurd (h.1.trans h.2.symm) (by decide +kernel)

/-- The checker names the reason, and no other witness helps. -/
theorem slicing_refused : names slicing witness = ["OBL-MOVE-OPERATION"] ∧
    ∀ w, Relocate.checker.refusals source slicing w ≠ [] :=
  ⟨by decide +kernel, fun _ ok => slicing_wrong (Relocate.relocated ok defined settled)⟩

/-! ## Array contents

`Events` and the outcomes of `sierraMachine` cannot read the heap. This program shows why. -/

/-- `main(x)` returns an array holding `x`. -/
def writing : Listing :=
  ⟨#[.op 0 0 [] [(1, [1])], .op 1 1 [1, 0] [(2, [2])], .ret [2]], #[(0, [0])]⟩

/-- A level whose outcome is the last cell of the returned array, read from the heap. -/
def peeking : Machine Listing Felt _root_.Empty Sierra.Value where
  State := State
  Choice := RunContext
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start _ a _ s := s = .running 0 (Env.ofList [0] [[a]]) []
  sys p _ H := sierra
    (p.code fun lib _ => if lib = 0 then some fun _ => arrayNew else some fun _ => arrayAppend) H
    (fun _ _ => []) fun vs r => ∃ a b, vs = [[a, b]] ∧ H.heap.read a (b - a).val = some r

private theorem writes (H : RunContext) : ∃ n es, (peeking.sys writing 1 H).Steps n
    (.running 0 (Env.ofList [0] [[1]]) []) es (.reply [[0, 1]] []) := by
  refine sierra_reaches.mpr ?_
  refine .cons (.invoke (sem := fun _ => arrayNew) rfl rfl rfl ⟨rfl, rfl, 0, rfl⟩) ?_
  refine .cons (.select rfl rfl) (.cons (.invoke (outs := [[0, 1]]) (sem := fun _ => arrayAppend)
    rfl rfl ⟨_, _, _, rfl⟩ ⟨rfl, _, _, _, rfl, by decide +kernel⟩) ?_)
  exact .cons (.select rfl rfl) (.cons (.ret rfl rfl) .refl)

/-- **The relations do not fix what an array holds.** After appending 1, an honest run may show any
value, and on an empty heap it shows none. So a level that reads the heap observes nothing that the
program computed. -/
theorem any_data : (∀ y : Felt, peeking.semantics.honest writing 1 (some ([], [y]))) ∧
    peeking.semantics.honest writing 1 none := by
  have quiet {H n s es t} (h : (peeking.sys writing 1 H).Steps n s es t) : es = [] := by
    induction h with
    | refl => rfl
    | cons a _ ih => rw [a.1, ih]; rfl
  constructor
  · intro y
    obtain ⟨n, _, run⟩ := writes ⟨fun _ => some y, 0⟩
    obtain rfl := quiet run
    exact ⟨_, _, n, trivial, rfl, _, run, _, rfl, 0, 1, rfl, rfl⟩
  · obtain ⟨n, _, run⟩ := writes ⟨fun _ => none, 0⟩
    refine ⟨_, trivial, .inr ⟨_, rfl, fun ok => ok.1 _ _ _ run ⟨?_, fun _ _ ⟨_, a⟩ => nomatch a⟩⟩⟩
    rintro r ⟨_, e, _, _, rfl, read⟩
    cases e
    cases read

/-! ## A Lowered program -/

/-- Positions and scopes for `linear`. -/
def layout : Core.Lir.Layout where
  positions := #[⟨0, 0, 0, "call"⟩, ⟨0, 0, 1, "return"⟩, ⟨1, 0, 0, "is_zero"⟩, ⟨1, 1, 0, "align"⟩,
    ⟨1, 1, 1, "new"⟩, ⟨1, 1, 2, "return"⟩, ⟨1, 2, 0, "align"⟩, ⟨1, 2, 1, "pred"⟩, ⟨1, 2, 2, "call"⟩,
    ⟨1, 2, 3, "return"⟩]
  scopes := #[#[], #[]]

/-- Statement 7 shows its operand. -/
def shown : Events Sierra.Value := fun site ins _ _ => if site = 7 then ins else []

/-- The level of resolved Lowered code, for `linear`. -/
abbrev lowered : Machine Unit Felt Sierra.Value (List Sierra.Value) :=
  loweredMachine (fun _ => True) (fun _ => Core.Lir.resolve layout (linear.code sem))
    (fun _ a => (some (0, [0], [[a]])).map fun e : Entry =>
      let g := layout.scope e.1
      (g, layout.point e.1, Core.Lir.parameters (Core.Lir.names g e.2.1) e.2.2))
    (fun _ _ _ => True) (fun _ _ _ => True) id
    (fun _ => shown.lowered (Core.Lir.resolve layout (linear.code sem))) fun _ => Eq

/-- The same code as Sierra, with events named by statement. -/
abbrev placed : Machine Unit Felt Sierra.Value (List Sierra.Value) :=
  sierraMachine (fun _ => True) (fun _ => linear.code sem)
    (fun _ a => (some (0, [0], [[a]])).map fun e : Entry => (e.1, Env.ofList e.2.1 e.2.2))
    (fun _ _ _ => True) (fun _ _ _ => True) id
    (fun _ => shown.sierra (linear.code sem)) fun _ => Eq

theorem lowered_same : Twin lowered placed () () (fun _ v w => v = w)
    (fun _ _ _ => Lowered.Twin.Rel layout) :=
  lowered_twin (P := Unit) (Q := Unit) (layout := fun _ => layout)
    (code := fun _ => Core.Lir.resolve layout (linear.code sem)) (code' := fun _ => linear.code sem)
    (entry := fun _ a => some (0, [0], [[a]])) (entry' := fun _ a => some (0, [0], [[a]]))
    (ev := fun _ => shown) (ev' := fun _ => shown) (sub := id) rfl rfl rfl

end HairyCairoSpec.Simulation.ControlsRelocate
