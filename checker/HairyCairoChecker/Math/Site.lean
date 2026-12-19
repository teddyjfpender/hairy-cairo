import HairyCairoChecker.SierraCasm.Kernel

/-! # Certificate facts for an instruction-free or straight-line fallthrough -/

namespace HairyCairoChecker.Math

open V1 HairyCairoSpec.Refine

/-- A concrete invocation with the artifacts used to interpret its location. -/
structure Site where
  /-- Actual program image. -/
  image : V1.Casm
  /-- Per-statement assembly and reference certificate. -/
  cert : Cert
  /-- Sierra statement index. -/
  index : Nat
  /-- Input variables. -/
  args : List Nat
  /-- Sierra continuations. -/
  branches : List SBranch

/-- Starting word in the image. -/
def Site.pc (s : Site) : Nat := pcOfCert s.cert s.index

/-- Exact straight-line width, arity and hint-free statement certificate.
The next statement must exist and start in the declared code segment. -/
def Site.Fallthrough (s : Site) (p : V1.Sierra) (impl : Impl) (inputs width : Nat)
    (ap : Option Nat) (outs : List RefExpr) : Prop :=
  s.index + 1 < p.stmts.size ∧ s.cert.stmts.size = p.stmts.size ∧
    s.cert.codeSize ≤ s.image.bytecode.size ∧ s.cert.codeSize ≤ 2^64 ∧
    s.pc + width < s.cert.codeSize ∧ pcOfCert s.cert (s.index + 1) = s.pc + width ∧
    s.args.length = inputs ∧ s.branches.map (fun b => (b.target, b.results.length)) = [(none, outs.length)] ∧
    (s.cert.stmts[s.index]?.map fun st => (st.impl, st.align, st.hints)) = some (impl.certName, 0, []) ∧
    (s.cert.stmts[s.index]?.map fun st => st.branches.map fun b => (b.apChange, b.refsOut)) =
      some [(ap, outs)]

instance (s : Site) (p : V1.Sierra) (impl : Impl) (inputs width : Nat)
    (ap : Option Nat) (outs : List RefExpr) :
    Decidable (s.Fallthrough p impl inputs width ap outs) := by
  unfold Site.Fallthrough
  infer_instance

theorem Site.statement {s : Site} {p : V1.Sierra} {impl : Impl} {ap : Option Nat}
    {inputs width : Nat} {outs : List RefExpr} (h : s.Fallthrough p impl inputs width ap outs) :
    ∃ st, s.cert.stmts[s.index]? = some st ∧ st.pc = s.pc ∧
      st.impl = impl.certName ∧ st.align = 0 ∧ st.hints = [] ∧
      st.branches.map (fun b => (b.apChange, b.refsOut)) = [(ap, outs)] := by
  obtain ⟨_, _, _, _, _, _, _, _, head, branches⟩ := h
  obtain ⟨st, atIndex, fields⟩ := Option.map_eq_some_iff.mp head
  simp only [Prod.mk.injEq] at fields
  obtain ⟨name, align, hints⟩ := fields
  rw [atIndex, Option.map_some, Option.some.injEq] at branches
  exact ⟨st, atIndex, by simp [Site.pc, pcOfCert, atIndex], name, align, hints, branches⟩

theorem Site.empty {s : Site} {p : V1.Sierra} {impl : Impl} {ap : Option Nat} {width : Nat}
    (h : s.Fallthrough p impl 0 width ap []) : s.args = [] ∧ s.branches = [⟨none, []⟩] := by
  obtain ⟨_, _, _, _, _, _, args, branches, _⟩ := h
  refine ⟨List.length_eq_zero_iff.mp args, ?_⟩
  obtain ⟨⟨target, results⟩, eq, h⟩ := List.map_eq_singleton_iff.mp branches
  simp only [Prod.mk.injEq, List.length_nil, List.length_eq_zero_iff] at h
  rw [eq, h.1, h.2]

end HairyCairoChecker.Math
