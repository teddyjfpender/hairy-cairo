import MeteredPaymentFlow
import HairyCairoSpec.Host.Payment

/-! Public obligations of the Payment transfer entry. These equations are
computed from control flow, without supplying a path, argument or memory.
All slot numbers index segment one. System and range-check offsets are
relative to the two actual pointers passed to the body. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment

def transfer : Entry :=
  ⟨.external,1555377517929037318987687899825758707538299441176447799544473656894800517992,0,[.rc]⟩

def wrapper : List Fact :=
  [.load 10 3 0, .load 10 0 1, .plus 15 0 2, .copy 17 2, .copy 18 10,
   .plus 109 17 62, .copy 116 109, .copy 118 113, .copy 119 113]

def compareCaller : List Fact :=
  [.lit 21 (ascii "GetExecutionInfo"), .load 21 17 0, .load 34 17 4,
   .load 35 34 2, .sum 35 36 28, .lit 36 0]

def balances : List Fact :=
  [.load 42 15 3, .load 49 15 4, .sum 49 52 18, .load 52 15 5,
   .load 63 15 6, .sum 66 63 18, .load 66 15 7, .sum 42 85 18,
   .load 85 15 8, .sum 42 87 18, .plus 90 15 10, .sum 42 94 92,
   .load 94 90 0]

def publication : List Fact :=
  [.copy 73 18, .lit 76 layout.topic, .load 76 74 0, .load 73 75 0,
   .copy 78 74, .plus 79 74 1, .copy 80 75, .plus 81 75 1,
   .lit 82 (ascii "EmitEvent"), .load 82 17 47, .load 78 17 49, .load 79 17 50,
   .load 80 17 51, .load 81 17 52]

/-- Type of the packet, exact key, successful response tag and value slot.
The VM's own record checker separately validates gas and the address domain. -/
def storageAt (base : Nat) (write : Bool) (cursor kind key tag data location : Nat) : List Fact :=
  [.lit kind (ascii (if write then "StorageWrite" else "StorageRead")),
   .load kind base cursor, .lit key location, .load key base (cursor+3),
   .lit tag 0, .load tag base (cursor + if write then 6 else 5),
   .load data base (cursor + if write then 4 else 6)]

def storage := storageAt 17

def goal : Flow.Goal :=
  ⟨120,wrapper ++ (compareCaller ++ (balances ++ (publication ++
    (storage false 5 26 25 27 28 layout.spender ++
    (storage false 12 40 39 41 42 layout.grant ++
    (storage false 19 47 46 48 49 layout.payer ++
    (storage true 26 56 55 57 52 layout.payer ++
    (storage false 33 61 60 62 63 layout.recipient ++
    (storage true 40 70 69 71 66 layout.recipient ++
     storage true 55 104 103 105 94 layout.grant))))))))),
    [.copy 92 18], [.plus 88 87 (2^128), .load 88 15 9]⟩

/-- Public, prior to any call. A positive result alone grants no existence
of executions. The paired byte and dispatch checks pin the intended class. -/
def recognized (q : Class) := Flow.check q goal

theorem append {m : Store} {xs ys : List Fact} :
    All m (xs ++ ys) ↔ All m xs ∧ All m ys := by
  simp only [All,List.mem_append]
  constructor
  · intro h
    exact ⟨fun e a => h e (.inl a),fun e b => h e (.inr b)⟩
  · rintro ⟨a,b⟩ e (x|y)
    · exact a e x
    · exact b e y

theorem head {m : Store} {x : Fact} {xs : List Fact} :
    All m (x :: xs) ↔ x.Holds m ∧ All m xs := by
  exact ⟨fun h => ⟨h _ List.mem_cons_self,fun e he => h e (List.mem_cons_of_mem _ he)⟩,
    fun h => cons h.2 h.1⟩

variable {q : Request} {m : Store} {r : Receipt} {w : Witness}

theorem inputFor {e : Entry} (c : Certified q e r w m) (ports : e.ports = [.rc])
    (i : Nat) (v : Value)
    (present : [ptr 2 0,word q.gas,ptr 3 0,ptr 4 0,ptr 4 q.args.size,ptr 1 0,ptr 5 0][i]? =
      some v) : Read m i v := by
  apply c.execution.inputs ⟨⟨1,i⟩,v⟩
  refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
    (.inl (Array.mem_append.mpr (.inl ?_)))))))
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp present
  rw [ports]
  refine Array.mem_mapIdx.mpr ⟨i,by simpa using lt,?_⟩
  change (⟨⟨1,0+i⟩,_⟩ : Trace.Binding) = _
  rw [Nat.zero_add]
  exact congrArg (Trace.Binding.mk ⟨1,i⟩) h

/-- Every assigned cell in the runner's range-check segment is in the
standard u128 domain. This also covers the comparison hints' private cells. -/
def Narrow (m : Store) :=
  ∀ i v, m.read ⟨2,i⟩ = some v → ∃ n : Fin (2^128), v = word n.val

theorem narrowFor {e : Entry} (c : Certified q e r w m) (ports : e.ports = [.rc]) : Narrow m := by
  have arity := c.arity
  rw [ports] at arity
  obtain ⟨count,rest⟩ := List.length_eq_one_iff.mp (show r.used.length = 1 from arity)
  let allocation : Builtin.Allocation :=
    ⟨2,count,count,some ⟨1,w.fixture.final.ap-5-1+0⟩⟩
  have port : (Builtin.RangeCheck.binding .standard allocation).Valid m.read := by
    apply c.execution.builtins
    change _ ∈ (bindings e r w.fixture.final.ap).map Prod.snd
    rw [bindings,ports,rest]
    exact List.mem_cons_self
  intro i v cell
  have pos : i < count := port.2.1.1 cell rfl
  have checked : Builtin.RangeCheck.Accepts .standard (m.read ⟨2,i⟩) :=
    by
      have h := port.2.2.2.1 ⟨i,by rw [Builtin.RangeCheck.count]; exact pos⟩
      rw [Builtin.RangeCheck.base] at h
      exact h
  rw [cell] at checked
  obtain ⟨f,eq,range⟩ := checked
  exact ⟨⟨f.val,range⟩,by rw [Option.some.inj eq]; simp [word,Felt.ofNat,Nat.mod_eq_of_lt f.isLt]⟩

theorem narrow (c : Certified q transfer r w m) : Narrow m := narrowFor c rfl

theorem path (c : Certified q transfer r w m) (ok : recognized q.cls)
    (success : r.outcome.panic = false) : goal.Valid m w.fixture.final.ap := by
  have tag := c.tag
  rw [success] at tag
  exact Flow.checked ok (program ⟨q,rfl,c⟩) (slot_eq tag)
    ⟨inputFor c rfl 5 _ rfl,inputFor c rfl 6 _ rfl⟩ (by simp [All]) ⟨_,_,_,rfl,rfl,c.execution.steps,rfl⟩

/-- Entry bindings and every argument share the same immutable memory. -/
theorem initialCells (c : Certified q transfer r w m) {a : Felt} (args : q.args = #[a]) :
    slot m 0 = ptr 2 0 ∧ slot m 2 = ptr 3 0 ∧ slot m 3 = ptr 4 0 ∧
    m.read ⟨4,0⟩ = some (.felt a) := by
  refine ⟨slot_eq (inputFor c rfl 0 _ rfl),slot_eq (inputFor c rfl 2 _ rfl),slot_eq (inputFor c rfl 3 _ rfl),?_⟩
  apply c.execution.inputs ⟨⟨4,0⟩,.felt a⟩
  refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
    (.inl (Array.mem_append.mpr (.inr ?_)))))))
  rw [args]
  exact Array.mem_mapIdx.mpr ⟨0,by simp,rfl⟩

end MeteredPayment
