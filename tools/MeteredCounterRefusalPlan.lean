import MeteredCounterRefusal
import MeteredCounterIO

/-! The two panic fixtures use separate register paths and a canonical
one-word span. The storage fixture binds every cell of the failed read. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Refusal
set_option maxRecDepth 8192

/-- Left is the reported remaining gas. -/
def plan (mode : Refusal) (left : Nat) : Route :=
  match mode with
  | .withdrawal =>
    { stack := #[ptr 2 0,Metered.word left,ptr 3 0,ptr 4 0,ptr 4 0,ptr 1 0,ptr 5 0,
        Metered.word 0,Metered.word ((2^128-4480)+left),ptr 1 7,ptr 0 103,
        Metered.word Refusal.withdrawal.word,ptr 1 11,ptr 0 560,ptr 32 0,ptr 32 0,ptr 32 1,
        ptr 2 1,Metered.word left,ptr 3 0,Metered.word 1,ptr 32 0,ptr 32 1]
      checks := #[(2^128-4480)+left]
      sys := #[]
      path := [reg 2 8 7,reg 4 9 7,reg 5 9 7,reg 101 9 7,reg 556 11 11,reg 558 12 11,
        reg 1145 14 14,reg 1147 15 14,reg 1148 15 14,reg 1149 16 14,reg 1151 17 14,
        reg 560 17 11,reg 103 17 7,reg 105 18 7,reg 106 19 7,reg 107 20 7,reg 109 21 7,
        reg 110 22 7,reg 111 23 7,exitReg 23] }
  | .storage =>
    { stack := #[ptr 2 0,Metered.word (4480+left),ptr 3 0,ptr 4 0,ptr 4 0,ptr 1 0,ptr 5 0,
        Metered.word 1,Metered.word left,Metered.word 0,Metered.word 0,Metered.word key,
        Metered.word (ascii "StorageRead"),Metered.word 1,ptr 2 1,Metered.word left,ptr 3 8,
        Metered.word 1,ptr 32 0,ptr 32 1]
      checks := #[left]
      sys := #[Metered.word (ascii "StorageRead"),Metered.word left,Metered.word 0,
        Metered.word key,Metered.word left,Metered.word 1,ptr 32 0,ptr 32 1]
      path := [reg 7 8 7,reg 9 9 7,reg 10 9 7,reg 11 10 7,reg 13 10 7,reg 26 10 7,
        reg 28 11 7,reg 30 12 7,reg 32 13 7,reg 33 13 7,reg 34 13 7,reg 35 13 7,
        reg 36 13 7,reg 37 14 7,reg 91 14 7,reg 93 15 7,reg 94 16 7,reg 96 17 7,
        reg 98 18 7,reg 99 19 7,reg 100 20 7,exitReg 20] }

variable {caller owner budget : Nat} {s : World} {mode : Refusal}
local notation "query" => request caller owner s budget
local notation "out" => refused mode s budget
local notation "pathway" => mode.plan (budget-mode.cost)

private theorem syscalls (applies : mode.Applies budget) : (pathway).Issued query entry out := by
  intro m read
  cases mode with
  | withdrawal => rfl
  | storage =>
    change 14480 ≤ budget ∧ budget < 14480+5000 at applies
    let g := budget-14480
    have small : g < 5000 := by unfold g; omega
    have cpu : GetterRead m g := by constructor <;> rw [read] <;> rfl
    have error : storageError m 4 g := by
      apply storageError_iff.mpr
      refine ⟨small,scalarWord ?_ (small.trans (by decide)),scalarWord ?_ (by decide),?_⟩
      · rw [read]; rfl
      · rw [read]; rfl
      · unfold span words pointer scalar
        rw [read]
        rfl
    have site : visits contract.sites
        ((Refusal.storage.plan (budget-Refusal.storage.cost)).fixture query entry (refused .storage s budget)).fixture =
          [some (⟨1,2⟩,0)] := by rfl
    rw [site]
    change issued m (query).ctx 8 0 _ [.storageFailure g key none]
    have base : pointer m ⟨1,2⟩ = some ⟨3,0⟩ := by unfold pointer; rw [read]; rfl
    have stored := storageFailure (ctx := (query).ctx) cpu small error
    simp [issued,base,stored,Op.size]

private theorem small : (pathway).Finite query out := by
  cases mode <;> constructor
  all_goals first | exact Nat.lt_of_succ_le (by decide +revert) | rfl |
    simp [plan,request,refused,ops,Metered.word,ptr,Value.Valid64,Address.Valid64]

-- The 42 steps share one host proof. Reduction of the materialized output
-- tuples exhausted the 200,000 default heartbeats in Lean 4.23.0-rc2.
set_option maxHeartbeats 600000 in
/-- All host checks for the constructive plan, with the CPU proof
factored out to keep it independently auditable. -/
theorem certified (valid : (query).valid entry) (applies : mode.Applies budget)
    (cpu : (pathway).Walked query entry out) : (pathway).Obligations query entry out := by
  have charge : 10000 ≤ budget := by
    cases mode <;> simp [Applies,cost] at applies <;> omega
  have port : entry.ports = [.rc] := rfl
  have used : (out).used = [1] := rfl
  refine ⟨rfl,admission.mpr ⟨rfl,valid,charge,rfl⟩,by decide,port,?_,?_,small,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,cpu,syscalls applies⟩
  · cases mode <;> rfl
  · cases mode <;> rfl
  · cases mode <;> simp [Applies,cost,limit] at applies <;> simp [plan,cost] <;> omega
  · cases mode <;> rfl
  · intro x hx
    have : x = mode.word := List.mem_singleton.mp hx
    rw [this]; cases mode <;> decide
  · cases mode <;> rfl
  · have eq : shape query entry out ((pathway).fixture query entry out) =
        (true && decide ((out).remaining ≤ budget) && true && true && true && true) := by
      cases mode <;> rfl
    have funds : (out).remaining ≤ budget := Nat.sub_le ..
    rw [eq]
    simp [funds]
  · apply Route.input rfl port
    cases mode with
    | withdrawal => rfl
    | storage =>
      change 14480 ≤ budget ∧ budget < 14480+5000 at applies
      rw [show (query).gas = 4480+(budget-14480) by change budget-10000 = _; omega]
      rfl
  · apply Route.output port used <;> cases mode <;> rfl
  · cases mode <;> rfl
  · cases mode <;> rfl

#print axioms certified
end MeteredCounter.Refusal
