import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoSpec.Refine.MathArrayTrace

/-! # Construct ownership inside an actual entry execution

Run the CPU again with the returned payload cell missing. The only step
allowed to need it is the concrete append immediately after allocation.
Both sides of the split include all calls, up to and including final RET.
-/

namespace HairyCairoChecker.V1.Payload

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Math.Array HairyCairoSpec.Refine.MathArray

/-- The entry witness format reserves the cell after code, frames and range cells. -/
def address : Nat := 5120

/-- A partial assignment, distinct from a zero-filled payload. -/
def mask (m : Memory) : Memory := fun j => if j = address then none else m j

/-- All other addresses are considered unavailable, regardless of their contents. -/
def reserved (j : Nat) := decide (j ≠ address)

/-- Identify the very two statements in the checked lowering. The array
returned by the allocation is the first actual operand of the append. -/
def pair (p : Sierra) (c : Casm) (t : Cert) (md : Meta) (pc i : Nat) : Bool :=
  match instAt p c t md i, instAt p c t md (i+1) with
  | some (.arrayNew,[],[⟨none,[v]⟩]), some (.arrayAppend,[a,_],[⟨none,[_]⟩]) =>
    v == a && pc == 1 + pcOfCert t i && pc+2 == 1 + pcOfCert t (i+1) &&
      pc+3 == 1 + pcOfCert t (i+2)
  | _,_ => false

/-- Construct the setting of the two decoded instructions and feed it to
the generic array trace proof. The element comes from the live frame. -/
structure Segment (m : Memory) (a x : Felt) (s u v : Registers) : Prop where
  /-- The allocator runs even if the payload slot is absent. -/
  independent : Step (mask m) s u
  /-- Real CASM allocation with the selected pointer. -/
  alloc : Executed (.allocate a) [] allocationCode m s u
  /-- The emitted append constrains the cell to the caller's word. -/
  push : Executed (.append a a x) (refs true) (appendCode true) m u v
  /-- No field reduction of the computed pointer. -/
  physical : unwrapped (refs true) m u
  /-- The pointer is the only open cell. -/
  location : a.val = address

variable {s u v z : Registers} {a x : Felt} {m : Memory}

/-- Recover a single-use ownership record in this exact execution. -/
theorem Segment.settled (h : Segment m a x s u v) :
    m s.ap = some a ∧ Run m 2 s v ∧ ∃ finalHeap,
      MathArray.Trace.Settled (mask m) m (fun j => reserved j) a (a+1) 1 [x] finalHeap ∧
      ¬Owned finalHeap (fun j => reserved j) a.val 1 [] := by
  have permit : MathArray.Trace.permit 1 (mask m) reserved a 1 [x] := by
    simp [MathArray.Trace.permit,owned_iff,fresh_iff,h.location,mask,reserved]
    decide
  have before : Extends (mask m) m := by
    intro j y hy
    by_cases e : j = address
    · simp [mask,e] at hy
    · simpa [mask,e] using hy
  obtain ⟨hint,run,heap,result⟩ := MathArray.Trace.establish permit before h.alloc
    (.push h.push h.physical (.done _ _))
  exact ⟨hint,run,heap,result,result.no_reuse (by simp)⟩

private def segment (image : Array Felt) (a x : Felt) (s : Registers) :
    Option {v // ∃ u, Segment (Automatic.memoryAt image) a x s u v} := do
  let mem := Automatic.memoryAt image
  let ⟨u,firstStep⟩ ← Automatic.hop mem s
  let ⟨w,masked⟩ ← Automatic.hop (mask mem) s
  let ⟨v,secondStep⟩ ← Automatic.hop mem u
  if h : w = u ∧ a.val = address ∧ s.ap < 4096 ∧ s.pc+2 < 4096 ∧
      u.ap < 4096 ∧ 3 ≤ u.fp ∧ u.fp < 4096 ∧
      u.pc = s.pc+2 ∧ v.pc = u.pc+1 ∧ mem s.ap = some a ∧
      Automatic.loadTest mem s.pc (wordsOf allocationCode.code) ∧
      Automatic.loadTest mem u.pc (wordsOf (appendCode true).code) ∧
      evalRefs mem u (refs true) = some [[a,a],[x]] ∧ unwrapped (refs true) mem u then
    return ⟨v,by
      obtain ⟨eq,loc,sa,pc,ua,_,_,up,vp,hint,load1,load2,inputs,phys⟩ := h
      have newSet : allocationCode.Setting arrayNew [] mem s [] := by
        refine ⟨Automatic.loaded load1,by omega,by omega,?_,rfl,rfl,?_,fun _ => rfl⟩
        · intro br hb
          cases List.mem_singleton.mp hb
          change ¬InRange s.pc 2 (s.pc+2)
          unfold InRange; omega
        · intro _ _ h; cases h
      have pushSet : (appendCode true).Setting arrayAppend (refs true) mem u [[a,a],[x]] := by
        refine ⟨Automatic.loaded load2,by omega,by omega,?_,inputs,⟨_,_,_,rfl⟩,?_,fun _ => rfl⟩
        · intro br hb
          cases List.mem_singleton.mp hb
          change ¬InRange u.pc 1 (u.pc+1)
          unfold InRange; omega
        · intro _ _ h; cases h
      have nr : RunIn mem (InRange s.pc 2) 1 s u :=
        .step (by unfold InRange;omega) firstStep (.done _)
      have ar : RunIn mem (InRange u.pc 1) 1 u v :=
        .step (by unfold InRange;omega) secondStep (.done _)
      have ne : ¬InRange s.pc 2 u.pc := by unfold InRange;omega
      have ae : ¬InRange u.pc 1 v.pc := by unfold InRange;omega
      exact ⟨u,eq ▸ masked,
        ⟨rfl,newSet,nr,ne,all_exits (q := .allocate a) hint rfl newSet nr ne⟩,
        ⟨rfl,pushSet,ar,ae,all_exits (q := .append a a x) trivial rfl pushSet ar ae⟩,phys,loc⟩⟩
  else none

/-- Outside the selected pair of instructions every CPU transition has
the same witness with and without the payload, including the final RET. -/
inductive Path (p : Sierra) (c : Casm) (t : Cert) (md : Meta) (m : Memory) (a : Felt) :
    Option Felt → Nat → Registers → Registers → Prop where
  /-- Only a settled trace can stop. -/
  | done (s : Registers) : Path p c t md m a none 0 s s
  /-- An ordinary step does not access the reserved cell. -/
  | step {s u z n word} : Step m s u → Step (mask m) s u →
      Path p c t md m a word n u z → Path p c t md m a word (n+1) s z
  /-- Exactly one allocation and append. -/
  | write {i s u v z n x} : pair p c t md s.pc i →
      Segment m a x s u v → Path p c t md m a none n v z →
      Path p c t md m a (some x) (n+2) s z

variable {p : Sierra} {c : Casm} {t : Cert} {md : Meta} {n : Nat} {word : Option Felt}

theorem Path.run (h : Path p c t md m a word n s z) : Run m n s z := by
  induction h with
  | done => exact .refl _
  | step full _ _ ih => exact .step full ih
  | write _ block _ ih =>
    have both := block.settled.2.1
    cases both with
    | step h rest =>
      cases rest with
      | step g endRun =>
        cases endRun
        exact .step h (.step g ih)

theorem Path.clean (h : Path p c t md m a none n s z) : Run (mask m) n s z := by
  induction n generalizing s with
  | zero => cases h; exact .refl _
  | succ n ih =>
    cases h with
    | step _ masked tail => exact .step masked (ih tail)

/-- The only step that needs the returned payload is in the identified
pair. Both bounding runs exist in the partial assignment. -/
theorem Path.split (h : Path p c t md m a (some x) n s z) :
    ∃ j k i b d e, n = j+2+k ∧ pair p c t md b.pc i ∧
      Run (mask m) j s b ∧ Segment m a x b d e ∧ Run (mask m) k e z := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    cases h with
    | step _ masked tail =>
      obtain ⟨j,k,i,b,d,e,len,site,front,part,back⟩ := ih tail
      exact ⟨j+1,k,i,b,d,e,by omega,site,.step masked front,part,back⟩
    | write site block tail =>
      exact ⟨0,_,_,_,_,_,by omega,site,.refl _,block,tail.clean⟩

private def replay (p : Sierra) (c : Casm) (t : Cert) (md : Meta) (image : Array Felt)
    (a : Felt) (z : Registers) (sites : List Nat) :
    (n : Nat) → (s : Registers) → (word : Option Felt) →
      Option (PLift (Path p c t md (Automatic.memoryAt image) a word n s z))
  | 0, s, none => if h : s = z then some ⟨h ▸ .done _⟩ else none
  | 0, _, some _ => none
  | n+1, s, word => do
    let m := Automatic.memoryAt image
    match sites.find? (pair p c t md s.pc) |>.attach with
    | some ⟨i,found⟩ =>
      -- A second allocation would have no remaining payload.
      match hn : n, hw : word with
      | 0, _ | _, none => none
      | k+1, some x =>
        let ⟨v,block⟩ ← segment image a x s
        let ⟨tail⟩ ← replay p c t md image a z sites k v none
        return ⟨by
          rw [hn,hw]
          obtain ⟨u,b⟩ := block
          exact .write (List.find?_some found) b tail⟩
    | none =>
      let ⟨u,full⟩ ← Automatic.hop m s
      let ⟨w,masked⟩ ← Automatic.hop (mask m) s
      if h : w = u then
        let ⟨tail⟩ ← replay p c t md image a z sites n u word
        return ⟨.step full (h ▸ masked) tail⟩
      else none

/-- No extra untrusted inputs. The set of sites is recovered from the
original program. A nonempty allocation must be consumed during replay. -/
def certify (p : Sierra) (c : Casm) (t : Cert) (md : Meta) (image : Array Felt)
    (a : Felt) (word : Option Felt) (steps : Nat) (s z : Registers) :
    Except String (PLift (Path p c t md (Automatic.memoryAt image) a word steps s z)) := do
  if s.ap ≥ 4096 || z.ap ≥ 4096 then throw "payload overlaps code or frame"
  let sites := (List.range p.stmts.size).filter fun i =>
    match instAt p c t md i with
    | some (.arrayNew,_,_) => true
    | _ => false
  let some h := replay p c t md image a z sites steps s word
    | throw "missing allocation, invalid append or nonexclusive payload access"
  return h

end HairyCairoChecker.V1.Payload
