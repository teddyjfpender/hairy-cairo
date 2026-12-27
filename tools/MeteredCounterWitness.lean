import MeteredCounterState

/-! A constructive segmented witness for arbitrary getter inputs. The CPU
and range-check proofs consume only the store obtained via Segments.install.
This construction is not a premise of arbitrary-witness soundness. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

/-- Success path, including the return to segment five. -/
def rows : List Registers :=
  [reg 7 8 7,reg 9 9 7,reg 10 9 7,reg 11 10 7,reg 13 10 7,reg 26 10 7,
   reg 28 11 7,reg 30 12 7,reg 32 13 7,reg 33 13 7,reg 34 13 7,reg 35 13 7,
   reg 36 13 7,reg 37 14 7,reg 39 14 7,reg 40 15 7,reg 62 16 7,reg 63 16 7,
   reg 64 17 7,reg 66 18 7,reg 67 18 7,reg 69 19 7,reg 71 20 7,reg 73 21 7,
   reg 75 22 7,reg 76 23 7,reg 78 24 7,exitReg 24]

/-- Here g is the gas passed to StorageRead, after the entry and first
withdrawal. Both hints select the true arm. -/
def cells (g v : Nat) : Array Value :=
  #[ptr 2 0,word (g+4480),ptr 3 0,ptr 4 0,ptr 4 0,ptr 1 0,ptr 5 0,
    word 1,word g,word 0,word 0,word key,word (ascii "StorageRead"),word 0,
    word v,word 1,word (g-5000),ptr 32 0,ptr 2 2,word (g-5000+1640),
    ptr 3 7,word 0,ptr 32 0,ptr 32 1]

/-- The full program with footer, stack, range-check cells, syscall buffer,
costs and one result word. All other addresses are unassigned. -/
def segments (g v : Nat) (seg : Int) : Array Value :=
  if seg = 0 then ((image contract).toList.map Value.felt ++ [ptr 6 0]).toArray
  else if seg = 1 then cells g v
  else if seg = 2 then #[word g,word v]
  else if seg = 3 then #[word (ascii "StorageRead"),word g,word 0,word key,word (g-5000),word 0,word v]
  else if seg = 6 then Profile.cairoTesting222.costs.map word
  else if seg = 32 then #[word v]
  else #[]

def view (g v : Nat) : MemoryView := fun a => (segments g v a.segment)[a.offset]?

/-- Exact finite support for the constructive memory. -/
def ids : List Int := [0,1,2,3,6,32]

theorem fits (g v : Nat) : Segments.Fits (segments g v) ids := by
  constructor
  · intro seg absent
    simp [ids] at absent
    simp [segments,absent]
  · simp [ids]
  · intro seg hs
    simp [ids] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [segments,show (image contract).size = 1173 from rfl]
    · simp [segments,cells]
    · exact show 2 < 2^64 from by decide
    · exact show 7 < 2^64 from by decide
    · simp [segments,Profile.costs]
    · exact show 1 < 2^64 from by decide
  · intro seg hs x hx
    simp [ids] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [segments] at hx
      rcases hx with ⟨_,_,rfl⟩ | rfl
      · trivial
      · exact show Address.Valid64 ⟨6,0⟩ from by decide
    · revert x
      simp [segments,cells,word,ptr,Value.Valid64,Address.Valid64]
    all_goals revert x; simp [segments,Profile.costs,word,Value.Valid64]

/-- The proposed success execution at the exact entry. Its public
inputs and outputs are recomputed by the independent frame checker. -/
def witness (caller owner : Nat) (s : World) (budget : Nat) : Witness :=
  let q := request caller owner s budget
  let f : Fixture := ⟨⟨"starknet",by decide⟩,#[Port.rc.name],.base,⟨0,0⟩,
    image contract,initial entry,rows.toArray,Segments.cells (segments (budget-14480)
      (s.get key)) ids,inputs q entry,#[],.executed⟩
  let w : Witness := ⟨f,⟨32,0⟩,⟨32,1⟩⟩
  {w with fixture := {f with publicOutput := outputs entry (success s budget) w}}

#print axioms fits
end MeteredCounter
