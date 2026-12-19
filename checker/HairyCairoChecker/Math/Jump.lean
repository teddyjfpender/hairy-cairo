import HairyCairoSpec.Refine.MathJump
import HairyCairoChecker.SierraCasm.Kernel
import HairyCairoChecker.SierraCasm.Executable

/-! # Exact signed relocation, dispatch and realization of an unconditional jump -/

namespace HairyCairoChecker.Math.Jump

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Math.Jump HairyCairoSpec.Refine MathJump MathUnsigned
open V1

/-- The current instruction, physical end and destination, all in words. -/
structure Edge where
  /-- Address of the instruction header. -/
  pc : Nat
  /-- First address after the immediate. -/
  next : Nat
  /-- Certified start of the unique target statement. -/
  target : Nat
  deriving DecidableEq, Repr

/-- Relative to the header of this instruction. -/
def Edge.displacement (e : Edge) := (e.target : Int) - e.pc

/-- Require a single explicit edge, with no data, hints or AP changes.
The statement table supplies every word address. -/
def edge (p : V1.Sierra) (t : Cert) (index : Nat) (args : List Nat)
    (branches : List SBranch) : Option Edge := do
  guard (args.isEmpty && index < p.stmts.size && t.stmts.size == p.stmts.size)
  let [⟨some j,[]⟩] := branches | none
  guard (j < p.stmts.size && pcOfCert t j < t.codeSize && pcOfCert t (index+1) ≤ t.codeSize)
  guard (t.stmts[index]?.any fun cs =>
    cs.impl == Impl.jump.certName && cs.hints.isEmpty &&
      match cs.branches with
      | [b] => b.apChange == some 0 && b.refsOut.isEmpty
      | _ => false)
  return ⟨pcOfCert t index, pcOfCert t (index+1), pcOfCert t j⟩

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {pos : Edge}

/-- The edge is computed from the same branch and offset the kernel uses. -/
theorem displacement_eq {t : Cert} {index : Nat} {args : List Nat} {brs : List SBranch}
    (h : edge p t index args brs = some pos) :
    pos.displacement = jumpOffset t index brs ∧ pos.pc = pcOfCert t index ∧
      pos.next = pcOfCert t (index+1) ∧ args = [] ∧
      ∃ j, brs = [⟨some j,[]⟩] ∧ j < p.stmts.size ∧ pos.target = pcOfCert t j := by
  unfold edge at h
  obtain ⟨_, first, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  next _ j _ =>
    obtain ⟨_, second, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have input : args = [] := by
      by_cases yes : args = []
      · exact yes
      · simp [guard,yes] at first
    have valid : j < p.stmts.size := by
      by_cases yes : j < p.stmts.size
      · exact yes
      · simp [guard,yes] at second
    exact ⟨rfl, rfl, rfl, input, j, rfl, valid, rfl⟩

/-- A jump must target another instruction and must carry the exact
signed immediate in the artifact. Comparing field residues would permit
a different signed relocation. -/
def Located (d : V1.Decl) (ctx : ImplCtx) (e : Edge) : Prop :=
  d = ⟨"jump",[]⟩ ∧ ctx.outs = [[]] ∧ e.next = e.pc + 2 ∧ Placed e.pc e.target ∧
    (ctx.code ()).take 2 = wordsOf (fragment e.displacement).code

instance (d : V1.Decl) (ctx : ImplCtx) (pos : Edge) : Decidable (Located d ctx pos) := by
  cases d
  unfold Located
  simp only [V1.Decl.mk.injEq]
  infer_instance

/-- Require the precise declaration and all register effects, including cost. -/
def check (rules : String) (d : V1.Decl) (ctx : ImplCtx) (e : Edge)
    (xs : List Sierra.Value) (a : Answer) (s t : Registers) (n : Nat) : Bool :=
  decide (rules = version ∧ Located d ctx e ∧ xs = [] ∧ a = answer ∧ s.pc = e.pc ∧
    observed t n = transfer PRIME e.pc s.ap s.fp e.displacement)

theorem effect_eq (h : Located d ctx pos) (ap fp : Nat) :
    transfer PRIME pos.pc ap fp pos.displacement = (pos.target, ap, fp, 1) := by
  have small : 2^64 < PRIME := by decide
  obtain ⟨_,_,_,⟨start,dest,_⟩,_⟩ := h
  exact jump (by omega) (by omega) _ _

theorem check_iff {rules : String} {xs : List Sierra.Value} {a : Answer} {s t : Registers} {n : Nat} :
    check rules d ctx pos xs a s t n ↔ rules = version ∧ Located d ctx pos ∧ xs = [] ∧
      a = answer ∧ s.pc = pos.pc ∧ t.pc = pos.target ∧ t.ap = s.ap ∧ t.fp = s.fp ∧ n = 1 := by
  unfold check
  by_cases ok : Located d ctx pos
  · simp [ok, effect_eq ok, observed]
  · simp [ok]

/-- The builder, evaluator, every Sierra outcome and a concrete machine
execution are tied to this exact instruction. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (pos : Edge) : Prop :=
  Located d ctx pos ∧ p.implFor d ctx = some .jump ∧
    (∀ R fresh, Exact (Impl.jump.sem R) [] answer ∧
      Executable.run R fresh .jump [] = some (0,[])) ∧
    Impl.jump.build pos.displacement [] = some (fragment pos.displacement) ∧
    (∀ ap fp, check version d ctx pos [] answer ⟨pos.pc,ap,fp⟩ ⟨pos.target,ap,fp⟩ 1) ∧
    Realized pos.pc pos.target

theorem complete (p : V1.Sierra) (h : Located d ctx pos) : Evidence p d ctx pos := by
  refine ⟨h, ?_, fun _ _ => ⟨exact_result, rfl⟩, rfl, fun _ _ => check_iff.mpr
    ⟨rfl,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, realized h.2.2.2.1⟩
  rw [h.1]
  rfl

/-- Every exiting run reaches precisely the selected target. -/
theorem runs_to {c : Compiled} {mem : Memory} {n : Nat} {s t : Registers}
    (ok : Located d ctx pos) (built : Impl.jump.build pos.displacement [] = some c)
    (setting : c.Setting nothing [] mem s []) (atStart : s.pc = pos.pc)
    (run : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    t.pc = pos.target ∧ t.ap = s.ap ∧ t.fp = s.fp ∧ n = 1 ∧ c.Outcome nothing mem s t n [] 0 [] := by
  obtain ⟨out,h⟩ := exited (offset := pos.displacement) built setting run exit
  rw [atStart, effect_eq ok] at h
  simp only [observed, Prod.mk.injEq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,out⟩

/-- An image relocated by a common base uses the same signed offset.
The actual instruction can step on every loaded, total memory with
an in-bounds layout and a readable FP predecessor. -/
theorem progress {c : Compiled} {mem : Memory} {base : Nat} {s : Registers}
    (ok : Located d ctx pos) (built : Impl.jump.build pos.displacement [] = some c)
    (setting : c.Setting nothing [] mem s []) (atStart : s.pc = base + pos.pc)
    (codeBound : base + pos.next ≤ 2^64) (targetBound : base + pos.target < 2^64)
    (frame : 0 < s.fp) :
    let t := {s with pc := base + pos.target}
    RunIn mem (InRange s.pc c.size) 1 s t ∧ ¬ InRange s.pc c.size t.pc ∧
      c.Outcome nothing mem s t 1 [] 0 [] := by
  have placed : Placed s.pc (base + pos.target) := by
    obtain ⟨_,_,width,⟨_,_,outside⟩,_⟩ := ok
    unfold Placed
    omega
  have equal : ((base + pos.target : Nat) : Int) - s.pc = pos.displacement := by
    unfold Edge.displacement
    omega
  have same : jumpImpl (((base + pos.target : Nat) : Int) - s.pc) [] = some c := by
    rw [equal]
    exact built
  obtain ⟨run,exit⟩ := forward placed frame same setting
  exact ⟨run, exit, (exited same setting run exit).1⟩

/-- Recover each part of a placement separately for consumers of the report. -/
theorem required (h : Located d ctx pos) :
    d.generic = "jump" ∧ d.args = [] ∧ ctx.outs = [[]] ∧
      pos.pc + 2 = pos.next ∧ (pos.target < pos.pc ∨ pos.next ≤ pos.target) ∧
      (ctx.code ()).take 2 = wordsOf (fragment ((pos.target : Int) - pos.pc)).code := by
  obtain ⟨rfl, outputs, span, ⟨_,_,outside⟩, words⟩ := h
  exact ⟨rfl, rfl, outputs, span.symm, by rw [span]; exact outside, words⟩

end HairyCairoChecker.Math.Jump
