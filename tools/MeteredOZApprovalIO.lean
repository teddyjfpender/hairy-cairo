import MeteredOZApprovalPorts

/-! Public statement compatibility, including the footer pointer, return
span, the two builtin stops in ABI order and exact public amount limbs. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace
open CairoVM.Execution.Base MeteredPayment.Progress
open MeteredOZ.Spend (approveEntry)

namespace MeteredOZ.Approval.Plan
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {p : Plan} {cls : Class} {x : Data} {m : Store}

theorem program (view : m.read = read (p.tape cls) x) (c : Statement)
    (origin : c.programBase = ⟨0,0⟩) (prog : c.program = image cls) :
    c.codeMatches m := by
  have all : ∀ i : Fin c.program.size, m.read (c.programAddress i) = some (.felt c.program[i]) := by
    rw [prog]
    rintro ⟨i,hi⟩
    simp [Statement.programAddress,origin,view,MeteredPayment.Progress.read,tape,segment,base,
      Array.getElem?_push,Nat.ne_of_lt hi,hi,Cell.eval]
  simpa [Statement.codeMatches,Nat.all_eq_finRange_all,List.all_eq_true,List.finRange,
    List.mem_ofFn] using all

private theorem agrees (bs : Array Trace.Binding) (f : MemoryView) :
    (bs.all fun b => f b.address == some b.value) = true ↔
      bs.toList.map (fun b => f b.address) = bs.toList.map (fun b => some b.value) := by
  rw [Array.all_eq_true_iff_forall_mem,List.map_inj_left]
  simp

variable (s : World) (limit : Nat)
local notation "q" => p.request cls s x limit
local notation "r" => p.receipt s x
local notation "w" => p.witness cls s x limit

theorem input (view : m.read = read (p.tape cls) x) :
    publicMatches m (inputs q approveEntry) := by
  have foot : read (p.tape cls) x ⟨0,cls.code.size+1⟩ = some (ptr 6 0) := by
    have footSize : (image cls).size = cls.code.size + 1 := by simp [image]
    simp only [MeteredPayment.Progress.read,tape,base,segment,↓reduceIte,show (0 : Int) ≠ 32 from by decide,
      Nat.zero_le,Nat.sub_zero,Array.getElem?_push,Array.size_map,footSize]
    rfl
  have price : (q).gas = p.gas x 10000 := Nat.sub_sub x.budget p.shift 10000
  unfold publicMatches inputs
  rw [view,price]
  simp only [Array.all_append,Bool.and_eq_true,agrees]
  exact ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,by
    change [read (p.tape cls) x ⟨0,cls.code.size+1⟩] = [some (ptr 6 0)]
    rw [foot]⟩,rfl⟩

theorem output (view : m.read = read (p.tape cls) x) :
    publicMatches m (outputs approveEntry r w) := by
  have stops : ((bindings approveEntry r p.top).toArray.map
      (fun b => Value.relocatable b.2.stop)) = #[ptr 8 6,ptr 2 9] := by
    have stopEq (slot : Nat) : (Port.rc.binding 9 slot).stop = ⟨2,9⟩ :=
      Builtin.RangeCheck.stop .standard ⟨2,9,9,some ⟨1,slot⟩⟩
    change #[Value.relocatable (Port.pedersen.binding 6 (p.top-5-2+0)).stop,
      Value.relocatable (Port.rc.binding 9 (p.top-5-2+1)).stop] = _
    rw [pedersen_stop,stopEq]; rfl
  unfold publicMatches outputs
  rw [view]
  simp only [height,stops,Array.all_append,Bool.and_eq_true,agrees]
  rcases p with ⟨u,_|_⟩ <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

private theorem finish : (w).fixture.final = MeteredTrace.exitReg p.top := by
  simp [witness,Fixture.final,rows]

theorem header : (statement q approveEntry r w).header (w).fixture := by
  let c := statement q approveEntry r w
  have portEq : (w).fixture.builtins.toList = c.builtins.map Prod.fst := by rfl
  have nodup : (c.builtins.map Prod.fst).Nodup := by
    rw [← portEq]
    exact show [Port.pedersen.name,Port.rc.name].Nodup by decide
  have start : RegistersValid c.initial := by
    change RegistersValid (initial approveEntry)
    decide
  have zero : Address.Valid64 ⟨0,0⟩ := by decide
  have ends : (w).fixture.final = c.final := by
    unfold c statement
    rw [finish]
    rfl
  have apart : c.separate := by rfl
  unfold Statement.header
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,portEq⟩,nodup⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ends⟩,start⟩,zero⟩,apart⟩

#print axioms program
#print axioms input
#print axioms output
#print axioms header
end MeteredOZ.Approval.Plan
