import HairyCairoChecker.Math.InspectSite

/-! # Universal agreement for receipt-bound unboxed enum dispatch -/

namespace HairyCairoChecker.Math.Inspect

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm HairyCairoSpec.Math.Inspect
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.MathInspect V1

/-- Receipt-bound versions, distinct from the typed two-way rule and from
the receipt-free dispatch family. -/
def version (d : V1.Decl) : String :=
  if d.generic == "enum_snapshot_match" then snapshotVersion else "hc-math/packet-match/v1"

/-- Check an independently supplied nominal prediction. A tag outside the
selector set is rejected even if congruent to one modulo the field prime. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (lf : Nat)
    (l : Layout) (id raw : Nat) (body : Value) (e : Effect Felt) : Bool :=
  decide (rules = version d ∧ Declared p d ctx lf l ∧ run l id raw body = some e)

theorem check_iff (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (lf : Nat)
    (l : Layout) (id raw : Nat) (body : Value) (e : Effect Felt) :
    check rules p d ctx lf l id raw body e ↔ rules = version d ∧ Declared p d ctx lf l ∧
      Fits l ∧ id = l.id ∧ body.length = l.capacity ∧
      ∃ k, k < l.count ∧ Math.Composite.selector l.count k = raw ∧ answer l k body = e := by
  simp only [check,decide_eq_true_eq,run_iff]

private theorem relocate {l : Layout} {k base pc δ : Nat} {c : Compiled}
    (aligned : Aligned l c base k pc) (small : δ + pc < PRIME) :
    Aligned l c (δ + base) k (δ + pc) := by
  simp only [Aligned,Option.any_eq_true,decide_eq_true_eq] at aligned ⊢
  obtain ⟨br,h,addr,effects⟩ := aligned
  refine ⟨br,h,?_,effects⟩
  cases h : br.exit with
  | fallthrough => rw [h,Exit.pc] at addr; rw [Exit.pc,Nat.add_assoc,addr]
  | jump i off =>
    rw [h,Exit.pc] at addr
    rw [Exit.pc,← Nat.mod_eq_of_lt small,← addr,Nat.add_mod_mod]
    simp only [Nat.add_assoc]

variable {p : V1.Sierra} {u : Composite.Scope p} {d : V1.Decl} {ctx : ImplCtx} {q : Instance}

/-- Local totality is constructive on a separate frame with the same
selected implementation and jump offsets. It does not demand realizability
of arbitrary aliasing input expressions in the original program. -/
def Constructed (s : Site) (q : Instance) (k : Nat) (v : Value) : Prop :=
  ∃ mem a t, a.pc = s.pc ∧
    q.localCode.Setting (relation q.layout.widths) (InspectTrace.refs q.layout.capacity)
      mem a (input q.layout k v) ∧
    RunIn mem (InRange a.pc q.localCode.size) (steps q.layout k) a t ∧
    ¬ InRange a.pc q.localCode.size t.pc ∧
    Observation q.layout k v q.localCode mem a t (steps q.layout k) (target s k)

/-- All results have a concrete nominal arm and an independently computed cost. -/
structure Evidence (u : Composite.Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance) : Prop where
  /-- Complete use-site certificate. -/
  selected : Supported u d ctx q
  /-- The operand has a finite source derivation through every incoming edge. -/
  source : Composite.Origin u u.site.index (q.x,q.layout.id)
  /-- No empty nominal enumeration. -/
  fit : Fits q.layout
  /-- Every Sierra-admissible operand is covered by the universal theorem. -/
  domain : ∀ R xs, ((impl ctx q.layout).sem R).pre xs ↔ ∃ k v,
    k < q.layout.count ∧ v.length = q.layout.capacity ∧ xs = input q.layout k v
  /-- Exact result for every arm and every choice of physical cells. -/
  total : ∀ k, k < q.layout.count → ∀ v : Value, v.length = q.layout.capacity →
    let e := answer q.layout k v
    check (version d) p d ctx q.lf q.layout q.layout.id (Math.Composite.selector q.layout.count k) v e ∧
      Math.Struct.stamp e.output = q.layout.arm k ∧ Constructed u.site q k v ∧
      ∀ R fresh, MathUnsigned.Exact ((impl ctx q.layout).sem R)
        (input q.layout k v) ⟨e.branch,[e.output.2]⟩ ∧
        Executable.run R fresh (impl ctx q.layout) (input q.layout k v) = some (e.branch,[e.output.2])

theorem complete (ok : Supported u d ctx q) : Evidence u d ctx q := by
  have fit : Fits q.layout := ok.1.2.2.2.2.2.2.2.1
  refine ⟨ok,Composite.rooted ok.2.2.2.1 (List.Mem.head _),fit,?_,?_⟩
  · intro R xs
    have n : q.layout.widths.length = q.layout.count := List.length_map _
    rw [sem_eq ctx fit,admitted (by rw [n]; exact fit.1) (by rw [n]; exact fit.2.1),n]
    rfl
  intro k hk v hv
  refine ⟨(check_iff ..).mpr ⟨rfl,ok.1,fit,rfl,hv,k,hk,rfl,rfl⟩,width hk hv,?_,?_⟩
  · have branch := arm ok hk
    obtain ⟨mem,a,t,pc,setting,trace,exit⟩ := InspectTrace.construct fit hk hv branch.2.2.2.2
    refine ⟨mem,a,t,pc,setting,trace,exit,all_exits fit hk hv (sound fit ok.2.1.2.1)
      ?_ setting trace exit⟩
    rw [pc]
    exact branch.2.2.2.1
  · intro R fresh
    refine ⟨?_,evaluator ctx fit hk hv R fresh⟩
    rw [sem_eq ctx fit]
    exact exact_result fit hk hv

/-- All returning runs of the actual code agree, even with arbitrary
untrusted choices at tree nodes. Permit any relocation satisfying the
ordinary entry PC bound in the setting, including program base one. -/
theorem actual (ok : Evidence u d ctx q) {k δ cost : Nat} {v : Value}
    (hk : k < q.layout.count) (hv : v.length = q.layout.capacity) (R : RunContext)
    {mem : Memory} {a t : Registers} (start : a.pc = δ + u.site.pc)
    (setting : q.code.Setting ((impl ctx q.layout).sem R) [q.ref] mem a (input q.layout k v))
    (trace : RunIn mem (InRange a.pc q.code.size) cost a t) (exit : ¬ InRange a.pc q.code.size t.pc) :
    Observation q.layout k v q.code mem a t cost (δ + target u.site k) := by
  have branch := arm ok.selected hk
  have bound := ok.selected.2.1.2.2.1
  have base := setting.pcBound
  have pc := branch.1
  rw [sem_eq ctx ok.fit] at setting
  apply all_exits ok.fit hk hv (sound ok.fit ok.selected.2.1.1) _ setting trace exit
  rw [start]
  exact relocate branch.2.2.1 (by rw [PRIME_eq]; omega)

end HairyCairoChecker.Math.Inspect
