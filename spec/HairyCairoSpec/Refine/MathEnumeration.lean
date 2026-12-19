import HairyCairoSpec.Math.Enumeration
import HairyCairoSpec.Refine.MathStructural
import HairyCairoSpec.Refine.Libfuncs.Enum
import HairyCairoSpec.Sierra.TypeSize

/-! # Actual enum constructors and one-instruction matches

The bounds on the first payload come from the type. An inactive match
body need not be zero; its cells are present physically and ignored by
the second exit. Construction has the stronger zero-padding guarantee.
-/

namespace HairyCairoSpec.Refine.MathEnumeration

open Math.Enumeration MathUnsigned TypedFlow Sierra Casm

/-- The three exact Sierra relations. The modern two-way unboxed match
uses the same relation and instruction sequence as the older one. -/
def sem (k : Op) (l : Layout) : LibfuncSem :=
  match k with
  | .first special => enumInit 0 (if special then 2 - l.width else 0)
  | .second => enumInit 1 l.width
  | .inspect _ => enumMatch2 l.width l.width 0

/-- Raw Sierra answer, after erasure of the nominal result id. -/
def erase (e : Effect Felt) : Answer := ⟨e.branch,[e.output.2]⟩

variable {k : Op} {l : Layout} {tag : Bool} {v : Sierra.Value}

/-- Each presentation has the exact stated Sierra effect, preserving the
whole payload and any physical padding, on precisely the stated branch. -/
theorem exact_result (h : Legal k l tag v) :
    Exact (sem k l) [(input k l tag v).2] (erase (result k l tag v)) := by
  cases k with
  | first special =>
    exact ⟨⟨v,rfl⟩,Nat.zero_lt_one,⟨rfl,v,rfl,rfl⟩,enumInit_det _ _⟩
  | second =>
    obtain ⟨_,rfl⟩ := h
    refine ⟨⟨[],rfl⟩,Nat.zero_lt_one,⟨rfl,[],rfl,?_⟩,enumInit_det _ _⟩
    rw [List.append_nil]
    rfl
  | inspect modern =>
    have len : v.length = l.width := h
    cases tag
    · refine ⟨⟨0,v,rfl,len,.inl rfl⟩,by change 0 < 2; decide,⟨0,v,rfl,.inl ⟨rfl,rfl,?_⟩⟩,enumMatch2_det _ _ _⟩
      rw [Nat.sub_self,List.drop_zero]
      rfl
    · refine ⟨⟨1,v,rfl,len,.inr rfl⟩,by change 1 < 2; decide,⟨1,v,rfl,.inr ⟨rfl,rfl,?_⟩⟩,enumMatch2_det _ _ _⟩
      rw [Nat.sub_zero,← len,List.drop_length]
      rfl

/-- Reference-only construction or the actual conditional-jump builder. -/
def builder (k : Op) (l : Layout) (target : Int) : List RefExpr → Option Compiled :=
  match k with
  | .first special => enumInitImpl 0 (if special then 2 - l.width else 0)
  | .second => enumInitImpl 1 l.width
  | .inspect _ => enumMatch2Impl l.width l.width 0 target

variable {target : Int} {rs : List RefExpr} {c : Compiled}

private theorem sound (h : builder k l target rs = some c) : c.Implements (sem k l) rs := by
  cases k with
  | inspect => exact enumMatch2Impl_sound h
  | _ => exact enumInitImpl_sound h

private def cost : Op → Nat
  | .inspect _ => 1
  | _ => 0

private theorem branches {i : Nat} {br : BranchImpl} (lower : builder k l target rs = some c)
    (found : c.branches[i]? = some br) :
    br.steps = .fixed (cost k) ∧ br.apChange = 0 ∧
      br.exit = (if i = 0 then .fallthrough else .jump 0 target) := by
  cases k with
  | inspect =>
    simp only [builder,enumMatch2Impl] at lower
    split at lower <;> try contradiction
    split at lower <;> try contradiction
    cases lower
    match i with
    | 0 | 1 => cases found; exact ⟨rfl,rfl,rfl⟩
    | _+2 => cases found
  | _ =>
    simp only [builder,enumInitImpl] at lower
    split at lower <;> try contradiction
    cases lower
    cases i with
    | zero => cases found; exact ⟨rfl,rfl,rfl⟩
    | succ => cases found

/-- Exact PC, AP and FP effects, step count and evaluation of the output references. -/
def Corresponds (c : Compiled) (target : Int) (meaning : LibfuncSem) (mem : Memory)
    (s t : Registers) (n : Nat) (vals : List Sierra.Value) (e : Effect Felt) : Prop :=
  c.Outcome meaning mem s t n vals e.branch [e.output.2] ∧
    t.ap = s.ap ∧ t.fp = s.fp ∧ n = e.steps ∧
    t.pc = (if e.branch = 0 then Exit.fallthrough else Exit.jump 0 target).pc s.pc c.size

/-- Any actual exiting run in its ordinary setting agrees on the complete
observable effect, including the identity of the branch. -/
theorem all_exits {mem : Memory} {s t : Registers} {n : Nat}
    (h : Legal k l tag v) (lower : builder k l target rs = some c)
    (setting : c.Setting (sem k l) rs mem s [(input k l tag v).2])
    (trace : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Corresponds c target (sem k l) mem s t n [(input k l tag v).2] (result k l tag v) := by
  obtain ⟨b,ys,o⟩ := sound lower mem s t n _ setting trace exit
  have rel : (sem k l).rel b [(input k l tag v).2] ys := by
    obtain ⟨_,_,_,_,_,_,_,valid⟩ := o
    exact valid
  obtain ⟨rfl,rfl⟩ := ((exact_result h).iff _ _).mp rel
  refine ⟨o,?_⟩
  obtain ⟨br,found,pc,ap,fp,steps,_,_⟩ := o
  obtain ⟨time,inc,dest⟩ := branches lower found
  rw [time] at steps
  rw [dest] at pc
  have count : cost k = (result k l tag v).steps := by cases k <;> cases tag <;> rfl
  exact ⟨by simpa [inc] using ap, fp, steps.trans count, pc⟩


-- Local frame. The two code words precede the selector at FP−1. There is
-- no overlap with the body, even when the jump target is beyond the code.
private def jump : Instr := ⟨.jnz (.imm 1000) ⟨.fp,-1⟩,false⟩

/-- At a match the physical selector is a separate dereference. -/
def refs (k : Op) (n : Nat) : List RefExpr :=
  let body := MathStructural.slots n
  match k with
  | .inspect _ => [.deref ⟨.fp,-1⟩ :: body]
  | _ => [body]

/-- The body begins at FP and ends just before AP. -/
def start (n : Nat) : Registers := ⟨0,3+n,3⟩

/-- Immutable memory for all operations, with unused cells filled. -/
def image (tag : Bool) (v : Sierra.Value) : Memory := fun i =>
  some (if i < 2 then Felt.ofInt ((wordsOf [jump])[i]?.getD 0)
    else if i = 2 then (if tag then 1 else 0) else v[i-3]?.getD 0)

private theorem read_body (tag : Bool) (v : Sierra.Value) :
    (MathStructural.slots v.length).eval (image tag v) (start v.length) = some v := by
  let read := fun (i : Nat) => v[i]?.getD (0 : Felt)
  have values : (List.range v.length).map read = v := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [read,List.getElem?_eq_getElem hi]
  have fetch : (CellExpr.eval (image tag v) (start v.length)) ∘
      (fun i : Nat => CellExpr.deref ⟨.fp,i⟩) = fun i => pure (read i) := by
    funext i
    have off : ¬ (3 + (i : Int) < 0) := by omega
    have offset : (3 + (i : Int)).toNat = 3 + i := by omega
    simp [CellExpr.eval,CellRef.read,CellRef.addr,start,Registers.base,addr,off,offset,image,read,
      show ¬ 3 + i < 2 by omega, show 3 + i ≠ 2 by omega]
  rw [RefExpr.eval, MathStructural.slots, List.mapM_map, fetch, List.mapM_pure, values]
  rfl

private theorem read (k : Op) (l : Layout) (tag : Bool) (v : Sierra.Value) :
    evalRefs (image tag v) (start v.length) (refs k v.length) =
      some [(input k l tag v).2] := by
  have body := read_body tag v
  cases k with
  | inspect =>
    unfold RefExpr.eval at body
    simp [evalRefs,refs,RefExpr.eval,body,input]
    rfl
  | _ => simp [evalRefs,refs,body,input]

private theorem advance (tag : Bool) (v : Sierra.Value) :
    Step (image tag v) (start v.length)
      ⟨if tag then 1000 else 2,3+v.length,3⟩ := by
  let x : Felt := if tag then 1 else 0
  refine Step.mk (w := Felt.ofInt (wordsOf [jump])[0]) (i := jump.repr.1)
    (o := ⟨x,x,Felt.ofNat' 1000,none⟩)
    (dstA := 2) (op0A := 2) (op1A := 1) rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl
    trivial ?_ rfl rfl
  · rfl
  · rfl
  · rfl
  · change some (if x = 0 then 0 + 2 else (0 + (Felt.ofNat' 1000).val) % PRIME) = _
    cases tag <;> simp [x,show (1 : Felt) ≠ 0 by decide]
    rfl

private def matched (n : Nat) : Compiled :=
  ⟨[jump], [⟨.fallthrough,0,1,[MathStructural.slots n]⟩, ⟨.jump 0 1000,0,1,[[]]⟩],0,none⟩

private theorem match_built (modern : Bool) (l : Layout) :
    builder (.inspect modern) l 1000 (refs (.inspect modern) l.width) = some (matched l.width) := by
  have valid : jump.valid := by decide
  have width : (MathStructural.slots l.width).length = l.width := by simp [MathStructural.slots]
  simp only [builder,refs,enumMatch2Impl,matched]
  rw [ite_eq_left ⟨valid,width⟩,Nat.sub_self,Nat.sub_zero,List.drop_zero,← width]
  simp [width,jump]

private theorem ready {br : List BranchImpl} (k : Op) (l : Layout)
    (tag : Bool) (v : Sierra.Value) (bound : v.length ≤ maxTypeSize) (h : Legal k l tag v) :
    let s := start v.length
    let code := match k with | .inspect _ => [jump] | _ => []
    let c : Compiled := ⟨code,br,0,none⟩
    (∀ b ∈ br, ¬ InRange s.pc c.size (b.exit.pc s.pc c.size)) →
      c.Setting (sem k l) (refs k v.length) (image tag v) s [(input k l tag v).2] := by
  intro s code c outside
  exact ⟨by
    cases k
    all_goals simp [c,code,Loaded,s,start,wordsOf]
    all_goals
      intro i hi
      have short : i < 2 := hi
      simp [image,short,List.getElem?_eq_getElem hi,wordsOf],
    by simp [s,start], by unfold maxTypeSize at bound; simp [s,start]; omega, outside,
    read k l tag v, (exact_result h).typed, by simp [RcHyp,c], fun _ => rfl⟩


/-- For every legal body and both selectors, the reference frame has a
complete actual trace through the declared exit. No oracle is required. -/
theorem constructed (h : Legal k l tag v) (bound : v.length ≤ maxTypeSize) :
    let rs := refs k v.length
    let mem := image tag v
    let s := start v.length
    ∃ c t n, builder k l 1000 rs = some c ∧
      c.Setting (sem k l) rs mem s [(input k l tag v).2] ∧
      RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc := by
  cases k with
  | inspect modern =>
    have len : v.length = l.width := h
    have lower := match_built modern l
    rw [← len] at lower
    have size : (matched v.length).size = 2 := rfl
    refine ⟨_, _, 1, lower, ready _ _ _ _ bound h ?_,
      .step ?_ (advance tag v) (.done _), ?_⟩
    · change ∀ b ∈ (matched v.length).branches,
        ¬ InRange 0 (matched v.length).size (b.exit.pc 0 (matched v.length).size)
      rw [size]
      intro b hb
      simp only [matched,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl <;> dsimp only <;> decide
    · rw [size]
      exact ⟨Nat.le_refl _,by change 0 < 2; decide⟩
    · rw [size]
      cases tag <;> simp [InRange,start]
  | first special =>
    let pad := if special then 2 - l.width else 0
    let out := CellExpr.imm 0 :: (List.replicate pad (.imm 0) ++ MathStructural.slots v.length)
    let c : Compiled := ⟨[],[⟨.fallthrough,0,0,[out]⟩],0,none⟩
    exact ⟨c,_,0,rfl,ready _ _ _ _ bound h (by simp [Compiled.size,codeSize_nil,InRange]),
      .done _,by simp [c,Compiled.size,codeSize_nil,InRange]⟩
  | second =>
    let out := CellExpr.imm 1 :: (List.replicate l.width (.imm 0) ++ MathStructural.slots v.length)
    let c : Compiled := ⟨[],[⟨.fallthrough,0,0,[out]⟩],0,none⟩
    exact ⟨c,_,0,rfl,ready _ _ _ _ bound h (by simp [Compiled.size,codeSize_nil,InRange]),
      .done _,by simp [c,Compiled.size,codeSize_nil,InRange]⟩

end HairyCairoSpec.Refine.MathEnumeration
