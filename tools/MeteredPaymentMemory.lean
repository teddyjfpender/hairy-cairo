import MeteredPaymentTemplate

/-! Install the symbolic memory. A dense execution-info segment would make
the host accept undeclared metadata. The block for segment 32 starts at two
so the proof includes absence, including at both header locations. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


def ids : List Int := [0,1,2,3,4,6,32,33,34,35,36]

def cells (p : Path) (cls : Class) (x : Data) : Array Binding :=
  (ids.flatMap fun s => (block s (base s) ((p.segment cls s).map (Cell.eval x))).toList).toArray

def safe : Cell → Bool
  | .fixed (.relocatable addr) => decide addr.Valid64
  | _ => true

def fits (p : Path) (cls : Class) := ids.all fun s =>
  base s + (p.segment cls s).size < 2^64 && (p.segment cls s).all safe

variable {p : Path} {cls : Class} {x : Data} {f : Fixture}

private theorem missing {s : Int} (absent : s ∉ ids) : p.segment cls s = #[] := by
  simp [ids] at absent
  cases p <;> simp [Path.segment,Path.payload,Path.start,absent]

private theorem cell_iff {a : Address} {v : Value} :
    (⟨a,v⟩ : Binding) ∈ cells p cls x ↔ read (tape p cls) x a = some v := by
  rcases a with ⟨s,i⟩
  rw [← Array.mem_toList_iff,cells,List.toList_toArray]
  simp only [List.mem_flatMap,Array.mem_toList_iff,block,Array.mem_mapIdx,
    Binding.mk.injEq,Address.mk.injEq,Array.size_map,Array.getElem_map,read,tape]
  constructor
  · rintro ⟨_,_,_,hi,⟨rfl,rfl⟩,rfl⟩
    simp [Array.getElem?_eq_getElem hi]
  · intro h
    have yes : s ∈ ids := by
      by_contra no
      simp [missing no] at h
    split at h
    · rename_i lo
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hi,hv⟩ := Array.getElem?_eq_some_iff.mp hu
      exact ⟨s,yes,i-base s,hi,⟨rfl,Nat.add_sub_of_le lo⟩,congrArg (Cell.eval x) hv⟩
    · contradiction

private theorem safeValue {v : Cell} (ok : safe v) : (v.eval x).Valid64 := by
  rcases v with (_|_) | _
  · trivial
  · exact of_decide_eq_true ok
  · trivial

private theorem valid {s : Int} {i : Nat} {v : Value} (ok : fits p cls)
    (h : read (tape p cls) x ⟨s,i⟩ = some v) :
    Address.Valid64 ⟨s,i⟩ ∧ v.Valid64 := by
  have yes : s ∈ ids := by
    by_contra no
    simp [read,tape,missing no] at h
  have seg : -(2^63 : Int) ≤ s ∧ s < (2^63 : Int) := by
    simp [ids] at yes
    omega
  obtain ⟨size,ptrs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s yes)
  have bound : base s + (p.segment cls s).size < 2^64 := of_decide_eq_true size
  simp only [read,tape] at h
  split at h <;> [skip; contradiction]
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi,hv⟩ := Array.getElem?_eq_some_iff.mp hu
  exact ⟨⟨seg.1,seg.2,show i < 2^64 by omega⟩,
    safeValue (Array.all_eq_true_iff_forall_mem.mp ptrs u (hv ▸ Array.getElem_mem hi))⟩

theorem install (ok : fits p cls) (mem : f.memory = cells p cls x) :
    ∃ m, Store.empty.writeMany (entries f) = .ok m ∧ m.read = read (tape p cls) x := by
  have entriesEq : ∀ a v, (a,v) ∈ entries f ↔ read (tape p cls) x a = some v := by
    intro a v
    rw [← cell_iff,entries,mem]
    simp only [List.mem_map,Array.mem_toList_iff,Prod.mk.injEq]
    exact ⟨fun ⟨⟨_,_⟩,hs,rfl,rfl⟩ => hs,fun h => ⟨⟨a,v⟩,h,rfl,rfl⟩⟩
  have empty : (read (tape p cls) x).Extends Store.empty.read := by
    intro a v h
    simp at h
  obtain ⟨m,write,sub⟩ := Store.writeMany_complete (xs := entries f) empty (by
    rintro ⟨⟨s,i⟩,v⟩ h
    have lookup := (entriesEq ..).mp h
    have allowed := valid ok lookup
    exact ⟨allowed.1,allowed.2,lookup⟩)
  refine ⟨m,write,?_⟩
  funext a
  cases h : read (tape p cls) x a with
  | some v => exact (Store.writeMany_sound write).2 (a,v) ((entriesEq a v).mpr h)
  | none =>
    cases hm : m.read a with
    | none => rfl
    | some v =>
      have extra := sub hm
      rw [h] at extra
      contradiction

theorem bound {m : Store} {s : Int} {i : Nat} {v : Value}
    (view : m.read = read (tape p cls) x)
    (h : (⟨s,i⟩,v) ∈ m.bindings) : i < base s + (p.segment cls s).size := by
  have found := Store.mem_bindings_iff.mp h
  rw [view] at found
  simp only [read,tape] at found
  split at found <;> [skip; contradiction]
  obtain ⟨u,hu,_⟩ := Option.map_eq_some_iff.mp found
  have hi := (Array.getElem?_eq_some_iff.mp hu).choose
  omega

#print axioms install
#print axioms bound
end MeteredPayment.Progress
