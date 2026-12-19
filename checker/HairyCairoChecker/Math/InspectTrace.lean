import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoSpec.Refine.MathInspect
import HairyCairoSpec.Refine.MathStructural

/-! # A dispatch path for every possible payload

Check one sparse execution per branch on the canonical implementation with
the site's signed jump offsets. The whole body is absent from that memory.
Every proven step survives filling the body with arbitrary field elements.
-/

namespace HairyCairoChecker.Math.InspectTrace

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Math.Inspect HairyCairoSpec.Refine.MathInspect

/-- All observed cells of the partial image keep their values. -/
def Extends (a b : Memory) : Prop := ∀ i v, a i = some v → b i = some v

private def ordinary (mem : Memory) (s : Registers) : Bool :=
  ((mem s.pc).bind fun w => Casm.decode w.val).any fun i => decide (i.opcodeExtension = .stone)

private theorem extendStep {a b : Memory} {s t : Registers}
    (e : Extends a b) (kind : ordinary a s) (step : Step a s t) : Step b s t := by
  cases step with
  | @mk _ _ o _ _ _ hf dec _ da oa hd h0 op1 h1 res asserts pc ap fp =>
    simp only [ordinary,hf,Option.bind_some,dec,Option.any_some,decide_eq_true_eq] at kind
    exact .mk (o := o) (e _ _ hf) dec (by simp [extensionHolds,kind]) da oa
      (e _ _ hd) (e _ _ h0) op1 (e _ _ h1) res asserts pc ap fp

private instance (b n i : Nat) : Decidable (InRange b n i) := by unfold InRange; infer_instance

/-- A complete walk. A hole at any read causes rejection. -/
def walk (mem : Memory) (base size : Nat) : Nat → Registers → Bool
  | 0, s => decide (¬ InRange base size s.pc)
  | n+1, s => decide (InRange base size s.pc) && ordinary mem s &&
      (V1.Automatic.hop mem s).any fun t => walk mem base size n t.val

theorem extendWalk {a b : Memory} {s : Registers} {base size n : Nat}
    (e : Extends a b) (ok : walk a base size n s) :
    ∃ t, RunIn b (InRange base size) n s t ∧ ¬ InRange base size t.pc := by
  induction n generalizing s with
  | zero => exact ⟨s,.done _,by simpa [walk] using ok⟩
  | succ n ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
    obtain ⟨⟨inside,kind⟩,t,_,rest⟩ := ok
    obtain ⟨u,r,h⟩ := ih rest
    exact ⟨u,.step inside (extendStep e kind t.property) r,h⟩

/-- The body is an unconstrained input in contiguous frame slots. -/
def refs (n : Nat) : List RefExpr := [.deref ⟨.fp,-1⟩ :: MathStructural.slots n]

/-- The tag lies between the code and FP. The body ends just before AP. -/
def start (base length width : Nat) : Registers := ⟨base,base+length+1+width,base+length+1⟩

/-- Code, selector, a hole of full capacity, then the decision bits. -/
def sparse (base : Nat) (ws : Array Int) (n : Nat) (sel : Felt) (bits : List Nat) : Memory :=
  fun a =>
    let last := base + ws.size
    if a < last then some (Felt.ofInt (ws[a-base]?.getD 0))
    else if a = last then some sel
    else if a < last+1+n then none
    else some (Felt.ofNat' (bits.getD (a-(last+1+n)) 0))

/-- Fill only holes. -/
def fill (mem : Memory) (fp : Nat) (v : Sierra.Value) : Memory :=
  fun a => some ((mem a).getD (v.getD (a-fp) 0))

theorem extendsFill (mem : Memory) (fp : Nat) (v : Sierra.Value) : Extends mem (fill mem fp v) := by
  intro i x hx
  simp only [fill,hx,Option.getD_some]

private theorem reads (base : Nat) (ws : Array Int) (sel : Felt) (bits : List Nat)
    (v : Sierra.Value) :
    let s := start base ws.size v.length
    let m := fill (sparse base ws v.length sel bits) s.fp v
    evalRefs m s (refs v.length) = some [sel :: v] := by
  intro s m
  let read := fun (i : Nat) => (m (s.fp+i)).getD (0 : Felt)
  have values : (List.range v.length).map read = v := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [read,m,s,start,fill,sparse,hi,
      show ¬ base + ws.size + 1 + i < base + ws.size by omega,
      show base + ws.size + 1 + i ≠ base + ws.size by omega]
  have fetch : (CellExpr.eval m s) ∘ (fun i : Nat => CellExpr.deref ⟨.fp,i⟩) =
      fun i => pure (read i) := by
    funext i
    have off : ¬ ((s.fp : Int) + i < 0) := by omega
    have offset : ((s.fp : Int) + i).toNat = s.fp + i := by omega
    simp [CellExpr.eval,CellRef.read,CellRef.addr,Registers.base,addr,off,offset,read,m,fill]
  have body : (MathStructural.slots v.length).mapM (CellExpr.eval m s) = some v := by
    rw [MathStructural.slots,List.mapM_map,fetch,List.mapM_pure,values]
    rfl
  have tagRead : CellExpr.eval m s (.deref ⟨.fp,-1⟩) = some sel := by
    have off : ¬ ((s.fp : Int) + -1 < 0) := by simp [s,start]; omega
    have offset : ((s.fp : Int) + -1).toNat = base + ws.size := by simp [s,start]; omega
    simp [CellExpr.eval,CellRef.read,CellRef.addr,Registers.base,addr,off,offset,m,fill,sparse]
  simp [evalRefs,refs,RefExpr.eval,body,tagRead]

/-- The prescribed time reaches a genuine exit under all setting constraints. -/
def ready (l : Layout) (c : Compiled) (base k : Nat) : Bool :=
  let ws := wordsOf c.code
  let s := start base ws.toArray.size l.capacity
  let mem := sparse base ws.toArray l.capacity (tag l.count k) (choices l k)
  V1.Automatic.loadTest mem base ws && decide (s.pc < 2^64 ∧ s.ap < 2^64) &&
    (c.branches.all fun br => decide (¬ InRange base c.size (br.exit.pc base c.size))) &&
    decide (c.rcBase = none ∧ c.rcUses = 0) && walk mem base c.size (steps l k) s

/-- A witness for every body, including every possible inactive prefix. -/
theorem construct {l : Layout} {k base : Nat} {v : Sierra.Value} {c : Compiled}
    (fit : Fits l) (hk : k < l.count) (len : v.length = l.capacity) (h : ready l c base k) :
    ∃ (mem : Memory) (s t : Registers), s.pc = base ∧
      c.Setting (relation l.widths) (refs l.capacity) mem s (input l k v) ∧
      RunIn mem (InRange s.pc c.size) (steps l k) s t ∧ ¬ InRange s.pc c.size t.pc := by
  let ws := (wordsOf c.code).toArray
  let s := start base ws.size l.capacity
  let a := sparse base ws l.capacity (tag l.count k) (choices l k)
  let m := fill a s.fp v
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨load,bounds⟩,outside⟩,rc⟩,walked⟩ := h
  have extendsM : Extends a m := extendsFill a s.fp v
  obtain ⟨t,run,exit⟩ := extendWalk extendsM walked
  refine ⟨m,s,t,rfl,⟨?_,bounds.1,bounds.2,?_,?_,(exact_result fit hk len).typed,?_,?_⟩,run,exit⟩
  · intro i hi
    exact extendsM _ _ (V1.Automatic.loaded load i hi)
  · intro br hb
    exact of_decide_eq_true (List.all_eq_true.mp outside br hb)
  · have read := reads base ws (tag l.count k) (choices l k) v
    rw [len] at read
    exact read
  · simp [RcHyp,rc.1]
  · intro a
    rfl

end HairyCairoChecker.Math.InspectTrace
