import HairyCairoSpec.Math.Array
import HairyCairoSpec.Refine.Libfuncs.Array

/-! # Field arrays at the Sierra and machine boundaries

All exiting machine runs constrain the instruction's actual natural address.
Recovering a linear segment additionally requires an unwrapped buffer address
and an externally supplied ownership record. Allocation alone cannot establish
freshness, nor can the value relation for append establish a heap write.
-/

namespace HairyCairoSpec.Refine.MathArray

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Math.Array

/-- Every input and every choice of allocation pointer. -/
inductive Case where
  /-- The hint's output, separate from the empty Sierra argument list. -/
  | allocate (p : Felt)
  /-- The descriptor and the single element to append. -/
  | append (start stop element : Felt)
  deriving DecidableEq

/-- Actual operation name in the mathematical model. -/
def Case.op : Case → Op
  | .allocate _ => .allocate
  | .append .. => .append

/-- The hint parameter is unused for append. -/
def Case.choice : Case → Felt
  | .allocate p => p
  | .append .. => 0

/-- Exactly two pointer cells and one element for append. -/
def Case.args : Case → List (List Felt)
  | .allocate _ => []
  | .append a e x => [[a,e],[x]]

/-- Concrete answer in the field. -/
def Case.answer : Case → Effect Felt
  | .allocate p => ⟨0,[[p,p]],2,1,1⟩
  | .append a e _ => ⟨0,[[a,e+1]],1,0,1⟩

/-- Embed field words as their natural representatives. -/
def erase (e : Effect Felt) : Effect Nat :=
  ⟨e.branch, e.outputs.map (·.map Fin.val), e.words, e.advance, e.steps⟩

theorem model (q : Case) :
    run q.choice.val q.op (q.args.map (·.map Fin.val)) = some (erase q.answer) := by
  cases q with
  | allocate p => exact (allocate_iff ..).mpr ⟨rfl,p.isLt,rfl⟩
  | append a e x =>
    refine (append_iff ..).mpr ⟨a.val,e.val,x.val,rfl,a.isLt,e.isLt,x.isLt,?_⟩
    simp only [erase, Case.answer, List.map_cons, List.map_nil, Felt.val_add]
    rfl

/-- The Sierra relation quantifies over every pointer, even zero or an alias. -/
theorem allocation_iff (b : Nat) (ys : List (List Felt)) :
    arrayNew.rel b [] ys ↔ ∃ p, b = 0 ∧ ys = (Case.allocate p).answer.outputs := by
  constructor
  · rintro ⟨rfl, _, p, rfl⟩
    exact ⟨p,rfl,rfl⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨rfl,rfl,p,rfl⟩

theorem append_iff (a e x : Felt) (b : Nat) (ys : List (List Felt)) :
    arrayAppend.rel b [[a,e],[x]] ys ↔
      b = 0 ∧ ys = (Case.append a e x).answer.outputs := by
  simp [arrayAppend, Case.answer, and_assoc, show Felt.ofNat' 1 = 1 by rfl]

/-- The concrete destination used by a double dereference, before any field
reduction. It depends on the base word and the actual buffer offset. -/
def destination (rs : List RefExpr) (m : Memory) (s : Registers) : Option Nat := do
  let [[_,ee],_] := rs | none
  let (c,k) ← RefExpr.asBuffer [ee]
  let p ← c.read m s
  return p.val + k

/-- The only condition connecting an externally chosen allocation result
to an arbitrary execution. The append case requires no hint. -/
def Compatible (m : Memory) (s : Registers) : Case → Prop
  | .allocate p => m s.ap = some p
  | .append .. => True

/-- Exact physical effect, keeping natural addresses and pointer words separate. -/
def Access (rs : List RefExpr) (m : Memory) (s : Registers) : Case → Prop
  | .allocate p => m s.ap = some p
  | .append _ e x =>
      ∃ n, destination rs m s = some n ∧ n % PRIME = e.val ∧ m n = some x

/-- The two real Sierra relations, without heap assumptions. -/
def semantics : Op → LibfuncSem
  | .allocate => arrayNew
  | .append => arrayAppend

/-- Use the actual builders on the actual references. -/
def builder : Op → List RefExpr → Option Compiled
  | .allocate => arrayNewImpl
  | .append => arrayAppendImpl

/-- All controls and exact data at an exit, including the memory assertion. -/
structure Exact (q : Case) (rs : List RefExpr) (c : Compiled) (m : Memory)
    (s t : Registers) (n : Nat) : Prop where
  /-- The evaluated branch and references are exactly the predicted answer. -/
  outcome : c.Outcome (semantics q.op) m s t n q.args q.answer.branch q.answer.outputs
  /-- Actual word count. -/
  size : c.size = q.answer.words
  /-- Fallthrough with the specified stack effect and unchanged frame. -/
  registers : t = ⟨s.pc + q.answer.words,s.ap + q.answer.advance,s.fp⟩
  /-- Exact instruction count. -/
  steps : n = q.answer.steps
  /-- In particular the physical end cell, beyond the Sierra value law. -/
  access : Access rs m s q

variable {rs : List RefExpr} {c : Compiled} {m : Memory} {s t : Registers} {n : Nat}

private theorem new_exact {p : Felt} (chosen : m s.ap = some p)
    (built : arrayNewImpl rs = some c) (setting : c.Setting arrayNew rs m s [])
    (trace : RunIn m (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Exact (.allocate p) rs c m s t n := by
  obtain ⟨b,ys,br,hb,pc,ap,fp,count,out,rel⟩ :=
    arrayNewImpl_sound built m s t n [] setting trace exit
  obtain ⟨rfl,_,q,rfl⟩ := rel
  unfold arrayNewImpl at built
  split at built <;> cases built
  cases hb
  change t.ap = s.ap + 1 at ap
  have read : CellRef.read m t ⟨.ap,-1⟩ = some p := by
    simp only [CellRef.read, CellRef.addr, Registers.base, ap]
    rw [addr_eq (by omega), show ((s.ap + 1 : Nat) + (-1 : Int)).toNat = s.ap by omega]
    exact chosen
  have eq : p = q := by
    simp [evalRefs,RefExpr.eval,CellExpr.eval,read] at out
    exact out
  subst q
  refine ⟨⟨_,rfl,pc,ap,fp,count,out,rfl,rfl,p,rfl⟩,rfl,?_,count,chosen⟩
  change t.pc = s.pc + 2 at pc
  change t = ⟨s.pc+2,s.ap+1,s.fp⟩
  rw [← pc, ← ap, ← fp]

private theorem deref_one {r : RefExpr} {refs : List CellRef} {x : Felt}
    (cells : r.derefCells = some refs) (ev : r.eval m s = some [x]) :
    ∃ dst, refs = [dst] ∧ dst.read m s = some x := by
  rcases r with _ | ⟨e,(_|⟨_,_⟩)⟩ <;>
    simp [RefExpr.eval,Option.bind_eq_some_iff] at ev
  cases e <;> simp [RefExpr.derefCells] at cells
  exact ⟨_,cells.symm,ev⟩
private theorem append_exact {a e x : Felt}
    (built : arrayAppendImpl rs = some c)
    (setting : c.Setting arrayAppend rs m s [[a,e],[x]])
    (trace : RunIn m (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Exact (.append a e x) rs c m s t n := by
  obtain ⟨b,ys,br,hb,pc,ap,fp,count,out,rel⟩ :=
    arrayAppendImpl_sound built m s t n [[a,e],[x]] setting trace exit
  obtain ⟨rfl,rfl⟩ := (append_iff a e x b ys).mp rel
  unfold arrayAppendImpl at built
  split at built
  case h_2 => cases built
  rename_i es ee el
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨⟨cs,ks⟩,_,⟨ce,ke⟩,buf,refs,hs,built⟩ := built
  obtain ⟨_,_,arr,rest,eq⟩ := evalRefs_cons.mp setting.inputs
  cases eq
  obtain ⟨_,_,elval,_,eq⟩ := evalRefs_cons.mp rest
  cases eq
  obtain ⟨dst,rfl,hd⟩ := deref_one hs elval
  split at built <;> cases built
  rename_i valid
  cases hb
  refine ⟨⟨_,rfl,pc,ap,fp,count,out,rel⟩,rfl,?_,count,?_⟩
  · change t.pc = s.pc+1 at pc
    change t.ap = s.ap + 0 at ap
    change t = ⟨s.pc+1,s.ap+0,s.fp⟩
    rw [← pc, ← ap, ← fp]
  -- The end reference is a buffer. Its field value may have wrapped.
  simp only [RefExpr.eval,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at arr
  obtain ⟨p,_,_,⟨q,read,_,rfl,rfl⟩,eq⟩ := arr
  cases eq
  have single : RefExpr.eval m s [ee] = some [e] := by simp [RefExpr.eval,read]
  obtain ⟨base,atBase,eq⟩ := RefExpr.eval_asBuffer buf single
  simp only [List.cons.injEq, and_true] at eq
  -- Inspect the assertion itself, not merely its descriptor output.
  let ins : Instr := ⟨.assertEq dst (.doubleDeref ce ke), false⟩
  have code : arrayAppendCode ce ke [dst] = [ins] := rfl
  have legal : ins.valid := by
    rw [code] at valid
    simpa using valid
  have loaded : Loaded m s.pc (wordsOf [ins]) := setting.loaded
  obtain ⟨_,_,_,sem,_⟩ := trace.stepAt
    (by change s.pc ≤ s.pc ∧ s.pc < s.pc+1; omega) exit legal loaded
  obtain ⟨⟨y,hy,written⟩,_⟩ := sem
  cases Option.some.inj (hd.symm.trans hy)
  refine ⟨base.val+ke, by simp [destination,buf,atBase],?_,?_⟩
  · rw [eq, Felt.val_add, Felt.ofInt_natCast, Felt.val_ofNat', Nat.add_mod_mod]
  · change ((ce.read m s).bind fun p => (Casm.addr p.val ke).bind m) = some x at written
    rw [atBase, Option.bind_some, addr_eq (by omega)] at written
    rw [show ((base.val : Int) + ke).toNat = base.val + ke by omega] at written
    exact written

/-- No pointer is assumed by the all-exits theorem for allocation. -/
theorem allocation (built : arrayNewImpl rs = some c) (setting : c.Setting arrayNew rs m s [])
    (trace : RunIn m (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ p, Exact (.allocate p) rs c m s t n := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (setting.total s.ap)
  exact ⟨p,new_exact hp built setting trace exit⟩

/-- Every exiting execution with the selected hint, for arbitrary references. -/
theorem all_exits {q : Case} (chosen : Compatible m s q)
    (built : builder q.op rs = some c)
    (setting : c.Setting (semantics q.op) rs m s q.args)
    (trace : RunIn m (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Exact q rs c m s t n := by
  cases q with
  | allocate _ => exact new_exact chosen built setting trace exit
  | append => exact append_exact built setting trace exit

/-! ## The additional ownership contract -/

/-- A mathematical array and reservation, with room for one element. -/
structure Ready (prior : Memory) (other : Nat → Prop) (a e : Felt) (cap : Nat)
    (xs : List Felt) : Prop where
  /-- The descriptor identifies exactly the active prefix. -/
  endpoint : a.val + xs.length = e.val
  /-- Disjoint reservation and active elements in the logical heap. -/
  owns : Owned prior other a.val cap xs
  /-- No write past the end of the reservation. -/
  room : xs.length < cap

/-- The logical extension happens only at the endpoint. The fixed machine
assignment realizes all earlier cells as well as this extension. -/
structure Appended (prior mem : Memory) (other : Nat → Prop) (a e x : Felt)
    (cap : Nat) (xs : List Felt) : Prop where
  /-- The returned endpoint has not wrapped. -/
  endpoint : (e + 1).val = a.val + (xs ++ [x]).length
  /-- Actual read from the unwrapped address. -/
  stored : mem e.val = some x
  /-- Every pre-existing cell is preserved. -/
  preserved : Extends prior mem
  /-- The entire extended heap is realized by this machine assignment. -/
  realized : Extends (write prior e.val x) mem
  /-- The new descriptor owns every active element, in order. -/
  owns : Owned (write prior e.val x) other a.val cap (xs ++ [x])
  /-- The previous descriptor does not authorize a second append here. -/
  consumed : ¬Owned (write prior e.val x) other a.val cap xs

variable {prior : Memory} {other : Nat → Prop} {a e x : Felt} {cap : Nat} {xs : List Felt}

/-- Recover all payload cells in order, including the freshly appended one. -/
theorem Appended.contents (h : Appended prior m other a e x cap xs) :
    ∀ j (hj : j < (xs ++ [x]).length), m (a.val+j) = some (xs ++ [x])[j] := by
  intro j hj
  exact h.realized _ _ ((h.owns.layout _ (Nat.lt_of_lt_of_le hj h.owns.fits)).trans
    (List.getElem?_eq_getElem hj))

/-- The VM reads the actual base plus offset, which need not equal the field
representative without an explicit physical-address check. -/
def unwrapped (rs : List RefExpr) (m : Memory) (s : Registers) : Bool :=
  (destination rs m s).any (· < PRIME)

/-- For any compatible exit, ownership advances by one cell. No machine-memory
freshness is inferred from the raw nondeterministic allocation relation. -/
theorem Exact.owned (h : Exact (.append a e x) rs c m s t n)
    (ready : Ready prior other a e cap xs) (before : Extends prior m)
    (physical : unwrapped rs m s) : Appended prior m other a e x cap xs := by
  obtain ⟨j,dest,addr,atEnd⟩ := h.access
  have small : j < PRIME := by simpa [unwrapped,dest] using physical
  rw [Nat.mod_eq_of_lt small] at addr
  subst j
  have free : prior e.val = none := ready.endpoint ▸ ready.owns.free ready.room
  obtain ⟨_,next,stale⟩ := ready.owns.append ready.room x
  rw [ready.endpoint] at next stale
  refine ⟨?_,atEnd,before,(extends_write free m x).mpr ⟨before,atEnd⟩,next,stale⟩
  have bound : a.val + cap < PRIME := ready.owns.bound
  have := ready.endpoint
  have := ready.room
  rw [Felt.val_add,show (1 : Felt).val = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

/-! ## Constructive standalone frames

The code and frame occupy addresses [0,15), shifted to [16,31) only when
needed to realize a raw append into one of the low cells. The first two
instructions are the allocation and append used by the one-element panic
helper. An independent append may instead read its start word at FP-4.
-/

/-- A real one-step machine execution and its verified effect. -/
structure Executed (q : Case) (rs : List RefExpr) (c : Compiled) (m : Memory)
    (s t : Registers) : Prop where
  /-- The real lowering produced this code. -/
  built : builder q.op rs = some c
  /-- All hypotheses of the implementation theorem hold in this memory. -/
  setting : c.Setting (semantics q.op) rs m s q.args
  /-- The instruction executes according to its encoded words. -/
  trace : RunIn m (InRange s.pc c.size) 1 s t
  /-- The resulting registers exit this block. -/
  exit : ¬InRange s.pc c.size t.pc
  /-- Agreement, including placement and physical memory. -/
  exact : Exact q rs c m s t 1

/-- A non-vacuous witness for each case. -/
def Realized (q : Case) : Prop := ∃ rs c m s t, Executed q rs c m s t

/-- Exact new-array instruction and returned pointer references. -/
def allocationCode : Compiled :=
  ⟨[arrayNewInstr], [⟨.fallthrough,1,1,[[.deref ⟨.ap,-1⟩,.deref ⟨.ap,-1⟩]]⟩],0,none⟩

/-- Append the parameter at FP-3 to the endpoint stored at AP-1. -/
def appendInstr : Instr := ⟨.assertEq ⟨.fp,-3⟩ (.doubleDeref ⟨.ap,-1⟩ 0),false⟩

/-- The start is the new pointer or an independent input. -/
def first (fresh : Bool) : CellRef := if fresh then ⟨.ap,-1⟩ else ⟨.fp,-4⟩

/-- The layout selected for the witness. -/
def refs (fresh : Bool) : List RefExpr :=
  [[.deref (first fresh),.deref ⟨.ap,-1⟩],[.deref ⟨.fp,-3⟩]]

/-- Exact derived output references. -/
def appendCode (fresh : Bool) : Compiled :=
  ⟨[appendInstr], [⟨.fallthrough,0,1,[[.deref (first fresh),bufExpr ⟨.ap,-1⟩ 1]]⟩],0,none⟩

/-- The standalone image also contains the final stores and return of the
one-element helper. The primitive witnesses stop before these instructions. -/
def helper : List Instr := [arrayNewInstr,appendInstr,
  ⟨.assertEq ⟨.ap,0⟩ (.deref ⟨.ap,-1⟩),true⟩,
  ⟨.assertEq ⟨.ap,0⟩ (.binOp .add ⟨.ap,-2⟩ (.imm 1)),true⟩,⟨.ret,false⟩]

/-- Shift only the standalone raw frame when its destination would alias it. -/
def base (high : Bool) : Nat := if high then 16 else 0

/-- The low frame uses 7 code words, an empty cell, the old start, the element,
two return slots, the new pointer, and a two-cell descriptor. Outside the
frame an arbitrary earlier assignment is retained, with holes filled by zero. -/
def image (high : Bool) (a e x : Felt) (heap : Memory) : Memory := fun j => some
  (if base high ≤ j ∧ j < base high + 15 then
    (((wordsOf helper).map Felt.ofInt ++ [0,a,x,15,15,e,e,e+1])[j-base high]?).getD 0
   else (heap j).getD 0)

/-- Registers immediately before the allocation. -/
def start (high : Bool) : Registers := ⟨base high,base high+12,base high+12⟩

/-- Registers immediately before the append. -/
def middle (high : Bool) : Registers := ⟨base high+2,base high+13,base high+12⟩

/-- Registers immediately after the append. -/
def finish (high : Bool) : Registers := ⟨base high+3,base high+13,base high+12⟩

theorem new_step (high : Bool) (a e x : Felt) (heap : Memory) :
    Step (image high a e x heap) (start high) (middle high) := by
  refine Step.mk (w := Felt.ofInt (encode arrayNewInstr.repr.1)) (i := arrayNewInstr.repr.1)
    (o := ⟨15,15,1,some 1⟩) (dstA := base high+11) (op0A := base high+11) (op1A := base high+1)
    ?_ rfl trivial ?_ ?_ ?_ ?_ ?_ ?_ rfl trivial rfl ?_ rfl
  all_goals cases high <;> rfl

theorem append_step {high : Bool} {heap : Memory} (a e x : Felt)
    (stored : image high a e x heap e.val = some x) :
    Step (image high a e x heap) (middle high) (finish high) := by
  refine Step.mk (w := Felt.ofInt (encode appendInstr.repr.1)) (i := appendInstr.repr.1)
    (o := ⟨x,e,x,some x⟩) (dstA := base high+9) (op0A := base high+12) (op1A := e.val)
    ?_ rfl trivial ?_ ?_ ?_ ?_ ?_ stored rfl rfl rfl rfl rfl
  all_goals cases high <;> rfl

theorem new_run (high : Bool) (a e x : Felt) (heap : Memory) :
    Executed (.allocate e) [] allocationCode (image high a e x heap) (start high) (middle high) := by
  let mem := image high a e x heap
  have setting : allocationCode.Setting arrayNew [] mem (start high) [] := by
    refine ⟨?_,by cases high <;> decide,by cases high <;> decide,?_,rfl,rfl,?_,fun _ => rfl⟩
    · intro j hj
      have h : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
      rcases h with rfl|rfl <;> cases high <;> rfl
    · intro br hb
      cases List.mem_singleton.mp hb
      cases high <;> decide
    · intro _ _ h; cases h
  have trace : RunIn mem (InRange (start high).pc allocationCode.size) 1 (start high)
      (middle high) :=
    .step (by cases high <;> decide) (new_step high a e x heap) (.done _)
  have out : ¬InRange (start high).pc allocationCode.size (middle high).pc :=
    by cases high <;> decide
  exact ⟨rfl,setting,trace,out,new_exact (by cases high <;> rfl) rfl setting trace out⟩

theorem append_run {high : Bool} {heap : Memory} (fresh : Bool) (a e x : Felt)
    (stored : image high a e x heap e.val = some x) :
    Executed (.append (if fresh then e else a) e x) (refs fresh) (appendCode fresh)
      (image high a e x heap) (middle high) (finish high) := by
  let mem := image high a e x heap
  have setting : (appendCode fresh).Setting arrayAppend (refs fresh) mem (middle high)
      [[if fresh then e else a,e],[x]] := by
    refine ⟨?_,by cases high <;> decide,by cases high <;> decide,?_,
      by cases high <;> cases fresh <;> rfl,⟨_,_,_,rfl⟩,?_,fun _ => rfl⟩
    · intro j hj
      change j < 1 at hj
      have : j = 0 := by omega
      subst j
      cases high <;> rfl
    · intro br hb
      cases List.mem_singleton.mp hb
      change ¬InRange (middle high).pc 1 ((middle high).pc+1)
      cases high <;> decide
    · intro _ _ h; cases h
  have trace : RunIn mem (InRange (middle high).pc (appendCode fresh).size) 1 (middle high)
      (finish high) :=
    .step (by cases high <;> cases fresh <;> decide) (append_step a e x stored) (.done _)
  have out : ¬InRange (middle high).pc (appendCode fresh).size (finish high).pc :=
    by cases high <;> cases fresh <;> decide
  exact ⟨rfl,setting,trace,out,append_exact rfl setting trace out⟩

/-- Raw field coverage does not presume a valid segment. Even destinations
at low addresses and a wrapping endpoint have real isolated witnesses. -/
theorem realized (q : Case) : Realized q := by
  cases q with
  | allocate p => exact ⟨_,_,_,_,_,new_run false p p 0 (fun _ => none)⟩
  | append a e x =>
    let high := decide (e.val < 15)
    let heap := write (fun _ => none) e.val x
    refine ⟨_,_,_,_,_,append_run (high := high) (heap := heap) false a e x ?_⟩
    by_cases lo : e.val < 15
    · simp [image,high,lo,base,show ¬16 ≤ e.val by omega,heap,write]
    · simp [image,high,lo,base,heap,write]

/-- Placement for the stronger standalone theorem. The fixed low frame and
its return sentinel are free, and this segment starts above them. -/
structure Placed (prior : Memory) (other : Nat → Prop) (a : Felt) : Prop where
  /-- The entire reservation is away from the witness frame. -/
  above : 16 ≤ a.val
  /-- The witness never overlaps any earlier assignment or live reservation. -/
  clear : ∀ j, j < 16 → prior j = none ∧ ¬other j

theorem image_preserves (placed : Placed prior other a) (e x : Felt)
    (heap : Memory) (sub : Extends prior heap) :
    Extends prior (image false a e x heap) := by
  intro j y old
  have high : ¬j < 15 := by
    intro low
    rw [(placed.clear j (by omega)).1] at old
    contradiction
  simp [image,base,high,sub j y old]

/-- Any free, nonempty, disjoint reservation at a placed pointer realizes
allocation without modifying any pre-existing cell. -/
theorem new_owned (placed : Placed prior other a)
    (free : Owned prior other a.val cap []) :
    let mem := image false a a 0 prior
    Executed (.allocate a) [] allocationCode mem (start false) (middle false) ∧
    Extends prior mem ∧
    ∀ j, j < cap → ¬other (a.val+j) ∧ prior (a.val+j) = none :=
  ⟨new_run ..,image_preserves placed _ _ _ (fun _ _ h => h),(fresh_iff ..).mp free |>.2.2⟩

/-- The same fixed assignment supports arbitrary active lengths. Both the
earlier cells of the array and unrelated allocated cells are preserved. -/
theorem append_owned (placed : Placed prior other a) (h : Ready prior other a e cap xs)
    (x : Felt) :
    let mem := image false a e x (write prior e.val x)
    Executed (.append a e x) (refs false) (appendCode false) mem (middle false) (finish false) ∧
    Appended prior mem other a e x cap xs := by
  have high : ¬e.val < 15 := by rw [← h.endpoint]; have := placed.above; omega
  have stored : image false a e x (write prior e.val x) e.val = some x := by
    simp [image,base,high,write]
  have done := append_run false a e x stored
  have sub : Extends prior (write prior e.val x) := by
    rw [← h.endpoint]
    exact (h.owns.append h.room x).1
  refine ⟨done,done.exact.owned h (image_preserves placed e x _ sub) ?_⟩
  change decide (e.val + 0 < PRIME) = true
  exact decide_eq_true e.isLt

/-- A fresh one-element payload uses the very same memory and directly passes
the result references from allocation into append. -/
theorem one_owned (placed : Placed prior other a) (free : Owned prior other a.val cap [])
    (x : Felt) :
    let mem := image false a a x (write prior a.val x)
    Executed (.allocate a) [] allocationCode mem (start false) (middle false) ∧
    Executed (.append a a x) (refs true) (appendCode true) mem (middle false) (finish false) ∧
    Appended prior mem other a a x cap [] := by
  obtain ⟨_,post⟩ := append_owned placed (e := a) ⟨rfl,free,free.positive⟩ x
  exact ⟨new_run ..,append_run true _ _ _ post.stored,post⟩

/-- Canonical logical prefix, with no other allocated cells. -/
def initial (a : Felt) (xs : List Felt) : Memory := fun j =>
  if a.val ≤ j then xs[j-a.val]? else none

/-- Arbitrary lists actually have such heaps whenever the reservation fits.
This witness does not require a prior successful machine run. -/
theorem reserve (above : 16 ≤ a.val) (room : xs.length < cap) (size : a.val + cap < PRIME) :
    Placed (initial a xs) (fun _ => False) a ∧
      Ready (initial a xs) (fun _ => False) a (Felt.ofNat' (a.val+xs.length)) cap xs := by
  refine ⟨⟨above,fun j hj => ⟨?_,id⟩⟩,?_,⟨by omega,by omega,size,fun _ _ => id,?_⟩,room⟩
  · simp [initial,show ¬a.val ≤ j by omega]
  · rw [Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
  · intro j _
    simp [initial]

end HairyCairoSpec.Refine.MathArray
