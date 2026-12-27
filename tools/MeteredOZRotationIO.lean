import MeteredOZRotationRange

/-! The public constructor for the original rotation ABI includes one
calldata word, the exact price table, range stop and panic span. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredPayment.Progress
open private agrees from MeteredOZIO

namespace MeteredOZ.Rotation.Track
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {p : Track} {cls : Class} {x : Data} {m : Store}

theorem program (view : m.read = MeteredPayment.Progress.read (tape p cls) x) (c : Statement)
    (origin : c.programBase = ⟨0,0⟩) (prog : c.program = image cls) :
    c.codeMatches m := by
  have all : ∀ i : Fin c.program.size, m.read (c.programAddress i) = some (.felt c.program[i]) := by
    rw [prog]
    rintro ⟨i,hi⟩
    simp [Statement.programAddress,origin,view,MeteredPayment.Progress.read,tape,Track.segment,base,
      Array.getElem?_push,Nat.ne_of_lt hi,hi,Cell.eval]
  simpa [Statement.codeMatches,Nat.all_eq_finRange_all,List.all_eq_true,List.finRange,
    List.mem_ofFn] using all

variable (s : World) (limit : Nat)
local notation "q" => request p cls s x limit
local notation "r" => receipt p s x
local notation "w" => witness p cls s x limit

theorem input (view : m.read = MeteredPayment.Progress.read (tape p cls) x) : publicMatches m (inputs q entry) := by
  have foot : MeteredPayment.Progress.read (tape p cls) x ⟨0,cls.code.size+1⟩ = some (ptr 6 0) := by
    have footSize : (image cls).size = cls.code.size + 1 := by simp [image]
    simp only [MeteredPayment.Progress.read,tape,base,Track.segment,↓reduceIte,show (0 : Int) ≠ 32 from by decide,
      Nat.zero_le,Nat.sub_zero,Array.getElem?_push,Array.size_map,footSize]
    rfl
  have price : (q).gas = p.gas x 10000 := Nat.sub_sub x.budget p.shift 10000
  unfold publicMatches inputs
  rw [view,price]
  simp only [Array.all_append,Bool.and_eq_true,agrees]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · rcases p with ⟨_|_|_,n⟩ <;> rfl
  · rcases p with ⟨_|_|_,n⟩ <;> rfl
  · rcases p with ⟨_|_|_,n⟩ <;> rfl
  · change [MeteredPayment.Progress.read (tape p cls) x ⟨0,cls.code.size+1⟩] = [some (ptr 6 0)]
    rw [foot]
  · rfl

theorem output (view : m.read = MeteredPayment.Progress.read (tape p cls) x) :
    publicMatches m (outputs entry r w) := by
  have stops : ((bindings entry r p.height).toArray.map
      (fun b => Value.relocatable b.2.stop)) = #[ptr 2 p.used] := by
    have stopEq (n slot : Nat) : (Port.rc.binding n slot).stop = ⟨2,n⟩ :=
      Builtin.RangeCheck.stop .standard ⟨2,n,n,some ⟨1,slot⟩⟩
    rcases p with ⟨_|_|_,n⟩ <;> change #[Value.relocatable (Port.rc.binding _ _).stop] = _ <;>
      rw [stopEq] <;> rfl
  unfold publicMatches outputs
  rw [view]
  simp only [top,stops,Array.all_append,Bool.and_eq_true,agrees]
  rcases p with ⟨_|_|_,n⟩ <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem header :
    (statement q entry r w).header (w).fixture := by
  let c := statement q entry r w
  have portEq : (w).fixture.builtins.toList = c.builtins.map Prod.fst := by rcases p with ⟨_|_|_,n⟩ <;> rfl
  have nodup : (c.builtins.map Prod.fst).Nodup := by
    rw [← portEq]
    exact show [Port.rc.name].Nodup by simp
  have start : RegistersValid c.initial := by
    change RegistersValid (initial entry)
    rcases p with ⟨_|_|_,n⟩ <;> decide
  have zero : Address.Valid64 ⟨0,0⟩ := by decide
  have ends : (w).fixture.final = c.final := by rcases p with ⟨_|_|_,n⟩ <;> rfl
  have apart : c.separate := by rcases p with ⟨_|_|_,n⟩ <;> rfl
  unfold Statement.header
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,portEq⟩,nodup⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ends⟩,start⟩,zero⟩,apart⟩

theorem ports (ok : p.Funded x) (view : m.read = MeteredPayment.Progress.read (tape p cls) x) :
    Builtin.validateAll ((statement q entry r w).builtins.map Prod.snd) m := by
  have checked := rangePort ok view
  rcases p with ⟨_|_|_,n⟩ <;> exact checked

#print axioms program
#print axioms input
#print axioms output
#print axioms header
#print axioms ports
end MeteredOZ.Rotation.Track
