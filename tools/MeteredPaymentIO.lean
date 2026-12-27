import MeteredPaymentRange
import MeteredPaymentReceipt

/-! The candidate’s code, argument array, stack, builtin-price table, stop
pointer, return counters, panic flag and payload are the public statement. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


variable {p : Path} {cls : Class} {x : Data} {m : Store}

theorem program (view : m.read = read (tape p cls) x) (c : Statement)
    (origin : c.programBase = ⟨0,0⟩) (prog : c.program = image cls) :
    c.codeMatches m := by
  have all : ∀ i : Fin c.program.size, m.read (c.programAddress i) = some (.felt c.program[i]) := by
    rw [prog]
    rintro ⟨i,hi⟩
    simp [Statement.programAddress,origin,view,read,tape,Path.segment,base,
      Array.getElem?_push,Nat.ne_of_lt hi,hi,Cell.eval]
  simpa [Statement.codeMatches,Nat.all_eq_finRange_all,List.all_eq_true,List.finRange,
    List.mem_ofFn] using all

private theorem agrees (bs : Array Trace.Binding) (f : MemoryView) :
    (bs.all fun b => f b.address == some b.value) = true ↔
      bs.toList.map (fun b => f b.address) = bs.toList.map (fun b => some b.value) := by
  rw [Array.all_eq_true_iff_forall_mem,List.map_inj_left]
  simp

variable (s : World) (limit : Nat)
local notation "q" => request p cls s x limit
local notation "r" => receipt p s x
local notation "w" => witness p cls s x limit

theorem input (view : m.read = read (tape p cls) x) : publicMatches m (inputs q p.entry) := by
  have foot : read (tape p cls) x ⟨0,cls.code.size+1⟩ = some (ptr 6 0) := by
    have footSize : (image cls).size = cls.code.size + 1 := by simp [image]
    simp only [read,tape,base,Path.segment,↓reduceIte,show (0 : Int) ≠ 32 from by decide,
      Nat.zero_le,Nat.sub_zero,Array.getElem?_push,Array.size_map,footSize]
    rfl
  unfold publicMatches inputs
  rw [view]
  simp only [Array.all_append,Bool.and_eq_true,agrees]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl
  · change [read (tape p cls) x ⟨0,cls.code.size+1⟩] = [some (ptr 6 0)]
    rw [foot]
  · rfl

theorem output (view : m.read = read (tape p cls) x) :
    publicMatches m (outputs p.entry r w) := by
  have stops : ((bindings p.entry r p.height).toArray.map
      (fun b => Value.relocatable b.2.stop)) = #[ptr 2 p.used] := by
    have stopEq (n slot : Nat) : (Port.rc.binding n slot).stop = ⟨2,n⟩ :=
      Builtin.RangeCheck.stop .standard ⟨2,n,n,some ⟨1,slot⟩⟩
    cases p <;> change #[Value.relocatable (Port.rc.binding _ _).stop] = _ <;>
      rw [stopEq] <;> rfl
  unfold publicMatches outputs
  rw [view]
  simp only [top,stops,Array.all_append,Bool.and_eq_true,agrees]
  cases p <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem header :
    (statement q p.entry r w).header (w).fixture := by
  let c := statement q p.entry r w
  have portEq : (w).fixture.builtins.toList = c.builtins.map Prod.fst := by cases p <;> rfl
  have nodup : (c.builtins.map Prod.fst).Nodup := by
    rw [← portEq]
    exact show [Port.rc.name].Nodup by simp
  have start : RegistersValid c.initial := by
    change RegistersValid (initial p.entry)
    cases p <;> decide
  have zero : Address.Valid64 ⟨0,0⟩ := by decide
  have ends : (w).fixture.final = c.final := by cases p <;> rfl
  have apart : c.separate := by cases p <;> rfl
  unfold Statement.header
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,portEq⟩,nodup⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ends⟩,start⟩,zero⟩,apart⟩

theorem ports (ok : Ready p x) (view : m.read = read (tape p cls) x) :
    Builtin.validateAll ((statement q p.entry r w).builtins.map Prod.snd) m := by
  have checked := rangePort ok view
  cases p <;> exact checked

#print axioms program
#print axioms input
#print axioms output
#print axioms header
#print axioms ports
end MeteredPayment.Progress
