import HairyCairoSpec.Math.Structural
import HairyCairoSpec.Refine.AutomaticRules
import HairyCairoSpec.Refine.LocalWitness

/-! # Relating value multiplicity to Sierra and a standalone reference frame -/

namespace HairyCairoSpec.Refine.MathStructural

open Math.Structural MathUnsigned TypedFlow Sierra Casm

/-- The actual primitive relations. -/
def sem : Op → LibfuncSem
  | .drop => dropValue
  | .dup => duplicate
  | .rename => identity

/-- A single fallthrough with the mathematical list of whole values. -/
def answer (k : Op) (v : Sierra.Value) : Answer := ⟨0,result k v⟩

theorem exact_result (k : Op) (v : Sierra.Value) : Exact (sem k) [v] (answer k v) := by
  cases k with
  | drop => exact ⟨⟨v,rfl⟩, Nat.zero_lt_one, ⟨rfl,⟨v,rfl⟩,rfl⟩, dropValue_det⟩
  | dup => exact ⟨⟨v,rfl⟩, Nat.zero_lt_one, ⟨rfl,v,rfl,rfl⟩, duplicate_det⟩
  | rename => exact ⟨⟨v,rfl⟩, Nat.zero_lt_one, ⟨rfl,v,rfl,rfl⟩, identity_det⟩

/-- A structural operation preserves the entire input domain, even when
legality depends jointly on several of its cells. -/
theorem typed (k : Op) {t : Ty} {v : Sierra.Value} (h : t.Valid v) :
    Typed (result k t) (answer k v).outputs := by
  cases k with
  | drop => exact .nil
  | dup => exact .cons h (.cons h .nil)
  | rename => exact .cons h .nil

/-- Projection to the raw Sierra branch and output values. -/
def erase (e : Effect Felt) : Answer := ⟨e.branch,e.outputs.map Prod.snd⟩

theorem erase_effect (k : Op) (id : Nat) (v : Sierra.Value) :
    erase (effect k id v) = answer k v := by
  simp [erase,effect,natural,answer]

/-- Validate one whole input according to the actual semantic domain and type id. -/
def predict (k : Op) (id : Nat) (t : Ty) : List (Packet Felt) → Option (Effect Felt)
  | [(n,v)] => if n = id ∧ t.Valid v then some (effect k id v) else none
  | _ => none

theorem predict_iff {k : Op} {id : Nat} {t : Ty} {xs : List (Packet Felt)} {a : Effect Felt} :
    predict k id t xs = some a ↔ ∃ v, xs = [(id,v)] ∧ t.Valid v ∧ a = effect k id v := by
  constructor
  · intro h
    unfold predict at h
    split at h
    · split at h
      · rename_i ok
        obtain ⟨rfl,hv⟩ := ok
        exact ⟨_,rfl,hv,(Option.some.inj h).symm⟩
      · cases h
    · cases h
  · rintro ⟨v,rfl,h,rfl⟩
    simp [predict,h]

-- A nominal output is determined by both projections together, including
-- multiplicity when each value is the empty list.
private theorem packets {xs ys : List (Packet Felt)}
    (ids : xs.map Prod.fst = ys.map Prod.fst)
    (vals : xs.map Prod.snd = ys.map Prod.snd) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using ids.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at ids vals
      exact congr (congrArg List.cons (Prod.ext ids.1 vals.1)) (ih ids.2 vals.2)

theorem typed_iff (k : Op) (id : Nat) (t : Ty) (xs : List (Packet Felt)) (a : Effect Felt) :
    predict k id t xs = some a ↔
      xs.map Prod.fst = [id] ∧ Typed [t] (xs.map Prod.snd) ∧
      a.outputs.map Prod.fst = result k id ∧
      (sem k).rel (erase a).branch (xs.map Prod.snd) (erase a).outputs := by
  rw [predict_iff]
  constructor
  · rintro ⟨v,rfl,h,rfl⟩
    rw [erase_effect]
    exact ⟨rfl,.cons h .nil,natural Prod.fst k (id,v),(exact_result k v).valid⟩
  · rintro ⟨ids,h,labels,rel⟩
    obtain ⟨v,values,hv⟩ := oneValid h
    have same : xs = [(id,v)] := packets ids values
    rw [values] at rel
    obtain ⟨hb,ho⟩ := ((exact_result k v).iff _ _).mp rel
    have outputs : a.outputs = result k (id,v) := packets
      (labels.trans (natural Prod.fst k (id,v)).symm)
      (ho.trans (natural Prod.snd k (id,v)).symm)
    exact ⟨v,same,hv,by cases a; exact congr (congrArg Effect.mk hb) outputs⟩

/-- The local stack contains one contiguous argument, beginning at FP.
All offsets are nonnegative, with at most 32768 cells in this frame. -/
def slots (n : Nat) : RefExpr := (List.range n).map fun (i : Nat) => .deref ⟨.fp, i⟩

/-- All input cells precede AP. A zero-sized argument consumes no slots. -/
def start (n : Nat) : Registers := ⟨0,n,0⟩

/-- Total immutable memory, with the input beginning at address zero. -/
def image (v : Sierra.Value) : Memory := fun i => some (v[i]?.getD 0)

theorem input (v : Sierra.Value) :
    (slots v.length).eval (image v) (start v.length) = some v := by
  let read := fun (i : Nat) => v[i]?.getD (0 : Felt)
  have values : (List.range v.length).map read = v := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [read, List.getElem?_eq_getElem hi]
  have fetch : (CellExpr.eval (image v) (start v.length)) ∘
      (fun i : Nat => CellExpr.deref ⟨.fp,i⟩) = fun i => pure (read i) := by
    funext i
    have off : ¬ ((i : Int) < 0) := by omega
    simp [CellExpr.eval, CellRef.read, CellRef.addr, start, Registers.base, addr, off, image, read]
  rw [RefExpr.eval, slots, List.mapM_map, fetch, List.mapM_pure, values]
  rfl

/-- The actual reference-only lowering for each operation. -/
def builder : Op → List RefExpr → Option Compiled
  | .drop => dropImpl
  | .dup => dupImpl
  | .rename => renameImpl

theorem built (k : Op) (r : RefExpr) :
    builder k [r] = some ⟨[],[⟨.fallthrough,0,0,result k r⟩],0,none⟩ := by
  cases k <;> rfl

/-- The machine executes zero steps and returns exactly the selected
references, even for an empty argument. No memory or heap premise remains. -/
theorem constructed (k : Op) (v : Sierra.Value) (width : v.length ≤ 32768) :
    let s := start v.length
    let rs := [slots v.length]
    ∃ c, builder k rs = some c ∧ c.code = [] ∧
      RunIn (image v) (InRange s.pc c.size) 0 s s ∧ ¬ InRange s.pc c.size s.pc ∧
      c.Setting (sem k) rs (image v) s [v] ∧
      c.Outcome (sem k) (image v) s s 0 [v] (answer k v).branch (answer k v).outputs := by
  have h := input v
  refine ⟨_,built k _,rfl,.done _,by simp [InRange, Compiled.size,codeSize_nil],?_,?_⟩
  · exact ⟨by simp [Loaded,wordsOf], by simp [start], by simp [start]; omega,
      by simp [InRange, Compiled.size,codeSize_nil, Exit.pc], by simp [evalRefs,h],
      (exact_result k v).typed, by simp [RcHyp], fun _ => rfl⟩
  · refine ⟨_,rfl,by simp [Exit.pc, Compiled.size,codeSize_nil],rfl,rfl,rfl,?_,(exact_result k v).valid⟩
    cases k <;> simp [answer, result, evalRefs,h]

end HairyCairoSpec.Refine.MathStructural
