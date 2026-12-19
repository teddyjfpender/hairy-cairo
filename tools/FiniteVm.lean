import VmTrace
import Lean

/-! # Validate external CPU traces on complete finite input domains

Closed invocations use the metered witness exactly. For open invocations
the VM has no input channel besides code. Append pushes, a relative CALL
and RET, leaving the checked words in place. Relocate the two frame links
and require every argument, temporary and return cell of the verified image.
-/

namespace FiniteVm

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source.ProgramProof
open VmTrace

private abbrev Check := Except String

variable {I L : Type} {d : Policy I L} {layout : L} {bytes : ByteArray}
  {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

private structure Frame where
  cells : Array Nat
  first : Registers
  entry : Nat
  length : Nat

private def frame (policy : Policy I L) (code : V1.Casm) (i : I) : Frame := Id.run do
  let original := (policy.image code i).map Fin.val
  let args := (policy.args i).flatten.map Fin.val
  let n := code.bytecode.size
  if args.isEmpty then
    return ⟨original, ⟨1 + policy.offset i, n + 3, n + 3⟩, 0, policy.steps i + 1⟩
  let pushes := args.flatMap fun a => [5189976364521848832, a]
  let rel := Felt.ofInt ((policy.offset i : Int) - (n + pushes.length : Nat))
  let wrapper := pushes ++ [1226245742482522112, rel.val, 2345108766317314046]
  let resume := n + wrapper.length
  let fp := resume + 3
  let body := original.extract (n + args.length + 3) original.size
  let final := fp + args.length + 2 + body.size
  let image := original.extract 0 (n + 1) ++ wrapper.toArray ++ #[final, final] ++
    args.toArray ++ #[fp, resume] ++ body
  return ⟨image, ⟨n + 1, fp, fp⟩, args.length + 1, args.length + policy.steps i + 3⟩

private def valid (_ev : Evidence d bytes p c cert md r layout) (i : I)
    (cells : Array Nat) (rows : List Registers) : Prop :=
  let mem := Automatic.memoryAt (cells.map Felt.ofNat')
  let a := frame d c i
  let n := cells.size
  cells = a.cells ∧ cells.all (· < PRIME) ∧ rows.length = a.length ∧
    rows.head? = some a.first ∧ follows mem ⟨n,n,n⟩ rows ∧
    ∃ s t, rows[a.entry]? = some s ∧ rows[a.entry + d.steps i]? = some t ∧
      Automatic.Run p c cert md r (d.function layout i) (d.args i) mem 1 s t ∧
      t.ap = n ∧ t.fp = s.fp ∧ d.source.possible bytes i (d.result i) ∧
      (stackRef (d.result i).flatten.length).eval mem t = some (d.result i).flatten

-- A trace accepted for a given invocation must agree on all cells and all
-- three registers in every row, including the wrapper and both returns.
private theorem agreement (ev : Evidence d bytes p c cert md r layout) (i : I)
    {o z : Observation} (a : valid ev i o.cells o.rows) (b : valid ev i z.cells z.rows) : o = z := by
  obtain ⟨cells, rows⟩ := o
  obtain ⟨other, path⟩ := z
  obtain ⟨h, _, len, first, steps, _⟩ := a
  obtain ⟨k, _, len', first', steps', _⟩ := b
  change cells = _ at h
  change other = _ at k
  have eq := h.trans k.symm
  clear h k
  subst other
  congr 1
  exact VmTrace.unique steps steps' (len.trans len'.symm)
    (by rw [List.headD_eq_head?_getD, List.headD_eq_head?_getD, first, first'])

private def replay (ev : Evidence d bytes p c cert md r layout) (i : I)
    (cells : Array Nat) (rows : List Registers) : Check (PLift (valid ev i cells rows)) := do
  let a := frame d c i
  let ⟨shape⟩ ← verify (cells = a.cells ∧ cells.all (· < PRIME) ∧ rows.length = a.length ∧
    rows.head? = some a.first) "relocated memory, trace extent or entry"
  let image := cells.map Felt.ofNat'
  let n := cells.size
  let ⟨trace⟩ ← transitions (Automatic.memoryAt image) ⟨n,n,n⟩ rows
  let ⟨top⟩ ← verify ((rows[a.entry + d.steps i]?).map Registers.ap = some n) "return AP"
  let ⟨ran⟩ ← execute p c cert md r (d.function layout i) (d.args i) image rows
    a.entry (a.entry + d.steps i) (d.steps i)
  return ⟨by
    obtain ⟨s, t, start, stop, run⟩ := ran
    rw [stop, Option.map_some, Option.some.injEq] at top
    obtain ⟨_, verified⟩ := ev.execution i
    have correct := Automatic.check_evaluated_sound verified.accepted verified.evaluated run
    exact ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2, trace, s, t, start, stop, run,
      top, correct.2, (d.exactResult i _).mpr rfl, correct.1⟩⟩

-- Pair the verifier's ordered domain with the entire observation sequence.
-- An omitted call, duplicate at the expense of another, or surplus trace fails.
private def sequence (ev : Evidence d bytes p c cert md r layout) :
    (calls : List I) → (observations : List Observation) →
    Check { _n : Nat // ∀ i ∈ calls, ∃ o ∈ observations, valid ev i o.cells o.rows }
  | [], [] => .ok ⟨0, by simp⟩
  | i :: is, o :: os => do
    let test := replay ev i
    let ⟨n, ok⟩ ← audit test o
    if (test (o.cells.push 0) o.rows).isOk then throw "accepted surplus cell"
    for rows in [o.rows.dropLast, o.rows ++ o.rows.take 1] do
      if (test o.cells rows).isOk then throw "accepted wrong trace length"
    let ⟨m, rest⟩ ← sequence ev is os
    return ⟨n + 3 + m, by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | tail
      · exact ⟨o, .head _, ok⟩
      · obtain ⟨a, ha, h⟩ := rest j tail
        exact ⟨a, .tail _ ha, h⟩⟩
  | _, _ => .error "external execution count"

private def total (ev : Evidence d bytes p c cert md r layout)
    (calls : List I) (covers : ∀ i, i ∈ calls) (observations : List Observation) :
    Check { _n : Nat // ∀ i, ∃ o ∈ observations, valid ev i o.cells o.rows ∧
      ∀ z : Observation, valid ev i z.cells z.rows → z = o } := do
  unless observations.length == calls.length do throw "wrong external execution count"
  let ⟨n, ok⟩ ← sequence ev calls observations
  return ⟨n, by
    intro i
    obtain ⟨o, mem, h⟩ := ok i (covers i)
    exact ⟨o, mem, h, fun _ other => agreement ev i other h⟩⟩

/-- Validate every source input. The case list comes with a proof of completeness
and cannot be supplied or reduced by the external VM. -/
def check (ev : Evidence d bytes p c cert md r layout)
    (calls : List I) (covers : ∀ i, i ∈ calls) (traces : Lean.Json) : Check Nat := do
  let observations ← (← traces.getArr?).toList.mapM VmTrace.parse
  let checkAll := total ev calls covers
  let ⟨count, _⟩ ← checkAll observations
  let first :: rest := observations | throw "empty domain"
  for bad in [rest, first :: observations] do
    if (checkAll bad).isOk then throw "accepted incomplete or surplus domain"
  let mut refused := count + 2
  unless rest.isEmpty do
    -- Crossing adjacent inputs includes (false,true) and (true,false),
    -- whose complete return tuples are identical.
    for i in calls, wrong in rest ++ [first] do
      if (replay ev i wrong.cells wrong.rows).isOk then throw "accepted another input"
      refused := refused + 1
  return refused

run_cmd do
  for ax in ← Lean.collectAxioms ``FiniteVm.check do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "external trace verification depends on {ax}"

end FiniteVm
