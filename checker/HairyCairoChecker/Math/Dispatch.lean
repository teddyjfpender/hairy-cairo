import HairyCairoChecker.Math.Layout
import HairyCairoChecker.Math.Inspect

/-! # Receipt-free N-arm dispatch over opaque arm slots

The first layout family. A modern unboxed match on any enum whose whole
type tree is recomputed by `Composite.shape` (every node storable and
droppable, with exact width), or by the layout domain `opaqueShape` for an
unboxed enum with opaque arm types, is checked over all of its arms at once.
The layout is the ordered list of arm types and widths. Arm payloads are
opaque raw cells: inactive cells are arbitrary and no payload validity,
heap ownership or typing follows. The row reports its own version,
`hc-math/enum-dispatch/v1`: neither the typed two-way rule nor any
receipt-bound rule uses it.

The proof reuses the receipt-bound development in `Inspect`. Only the
use-site certificate, the producer graph and `Composite.Origin` are
dropped. The standalone frame uses a canonical jump offset for the
short algorithms and the program's own table words for the tree, and
replays one sparse trace per arm, which `InspectTrace.construct` lifts to
every body.
-/

namespace HairyCairoChecker.Math.Dispatch

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm HairyCairoSpec.Math.Inspect
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.MathInspect V1
open HairyCairoChecker.Math.Inspect (impl specialize Declared sem_eq sound evaluator)

/-- Receipt-free rules version, never reported by a receipt-bound rule. -/
def version := "hc-math/enum-dispatch/v1"

/-- Exact generic names. Legacy and snapshot spellings stay with their own rules. -/
def names := ["enum_match_v2"]

/-- Canonical standalone jump offset for the one- and two-arm algorithms. -/
def offset : Int := 1000

/-- Canonical standalone program base. -/
def base : Nat := 1

/-- The unique declaration ID of the nominal key, if any. -/
def lfOf (p : V1.Sierra) (d : V1.Decl) : Nat :=
  ((Composite.key d).bind fun (n,args) => Composite.unique p.libfuncs n args).getD 0

/-- The standalone fragment on contiguous frame slots. -/
def localCode (ctx : ImplCtx) (l : Layout) : Option Compiled :=
  (impl ctx l).build offset (InspectTrace.refs l.capacity)

/-- Word address of one standalone exit. -/
def exitOf (c : Compiled) (k : Nat) : Nat :=
  (c.branches[k]?.map fun br => br.exit.pc base c.size).getD 0

/-- Every arm has the mathematical AP, time and a replayed sparse trace. -/
def standalone (ctx : ImplCtx) (l : Layout) : Bool :=
  match localCode ctx l with
  | some c => (List.range l.count).all fun k =>
      decide (Aligned l c base k (exitOf c k)) && InspectTrace.ready l c base k
  | none => false

/-- Admission: the exact unboxed declaration, the registry's builder and
the standalone traces. Nothing about the use site or its producers. -/
def Admitted (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (l : Layout) : Prop :=
  Declared p d ctx (lfOf p d) l ∧ standalone ctx l = true

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (l : Layout) :
    Decidable (Admitted p d ctx l) := by unfold Admitted; infer_instance

/-- Every arm, every choice of physical cells, exact output and cost. -/
structure Meaning (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (l : Layout) : Prop where
  /-- The nominal declaration and builder. -/
  declared : Declared p d ctx (lfOf p d) l
  /-- No empty or oversized enumeration. -/
  fit : Fits l
  /-- Every Sierra-admissible operand is an arm and a full body. -/
  domain : ∀ R xs, ((impl ctx l).sem R).pre xs ↔ ∃ k v,
    k < l.count ∧ v.length = l.capacity ∧ xs = input l k v
  /-- Exact result for every arm and body, with a standalone execution. -/
  total : ∀ k, k < l.count → ∀ v : Value, v.length = l.capacity →
    let e := answer l k v
    run l l.id (Math.Composite.selector l.count k) v = some e ∧
      Math.Struct.stamp e.output = l.arm k ∧
      (∃ c mem a t, localCode ctx l = some c ∧ a.pc = base ∧
        c.Setting (relation l.widths) (InspectTrace.refs l.capacity) mem a (input l k v) ∧
        RunIn mem (InRange a.pc c.size) (steps l k) a t ∧ ¬ InRange a.pc c.size t.pc ∧
        Observation l k v c mem a t (steps l k) (exitOf c k)) ∧
      ∀ R fresh, MathUnsigned.Exact ((impl ctx l).sem R) (input l k v) ⟨e.branch,[e.output.2]⟩ ∧
        Executable.run R fresh (impl ctx l) (input l k v) = some (e.branch,[e.output.2])

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {l : Layout}

/-- One proof for every layout. -/
theorem agree (h : Admitted p d ctx l) : Meaning p d ctx l := by
  obtain ⟨ok,st⟩ := h
  have fit : Fits l := ok.2.2.2.2.2.2.2.1
  refine ⟨ok,fit,?_,?_⟩
  · intro R xs
    have n : l.widths.length = l.count := List.length_map _
    rw [sem_eq ctx fit,admitted (by rw [n]; exact fit.1) (by rw [n]; exact fit.2.1),n]
    rfl
  unfold standalone at st
  split at st
  · next c hc =>
    intro k hk v hv
    have arm := List.all_eq_true.mp st k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at arm
    obtain ⟨aligned,ready⟩ := arm
    refine ⟨(run_iff ..).mpr ⟨fit,rfl,hv,k,hk,rfl,rfl⟩,width hk hv,?_,?_⟩
    · obtain ⟨mem,a,t,pc,setting,trace,exit⟩ := InspectTrace.construct fit hk hv ready
      refine ⟨c,mem,a,t,hc,pc,setting,trace,exit,?_⟩
      apply all_exits fit hk hv (sound fit hc) _ setting trace exit
      rw [pc]
      exact aligned
    · intro R fresh
      refine ⟨?_,evaluator ctx fit hk hv R fresh⟩
      rw [sem_eq ctx fit]
      exact exact_result fit hk hv
  · contradiction

/-- The family record. -/
def family : Layout.Family where
  key := "dispatch"
  names := names
  version := fun _ => version
  L := HairyCairoSpec.Math.Inspect.Layout
  deq := inferInstance
  specialize := fun p d _ => specialize p d
  Declared := Admitted
  decidable := fun _ _ _ _ => inferInstance
  Meaning := Meaning
  agree := agree

end HairyCairoChecker.Math.Dispatch
