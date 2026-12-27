import MeteredCounterIncreaseOverflow
import MeteredCounterEmit
import MeteredCounterUpdateFailure

/-! Full public result of increase_counter at a given testing gas budget.
Overflow precedes the storage write even when the write would fail for
insufficient gas. A failed event cancels an already successful write. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter.Increase
set_option maxRecDepth 8192

def invoke (caller owner : Nat) (s : World) (amount budget : Nat) : Request :=
  let q := request caller owner s budget
  {q with ctx := {q.ctx with selector := external112.selector}
          args := Update.calldata amount}

def after (s : World) (amount : Nat) : World :=
  ⟨(key,s.get key+amount)::s.cells,s.events ++ [([increasedKey],[amount])]⟩

def tooLarge (s : World) (g : Nat) : Receipt :=
  ⟨⟨true,[overflowWord]⟩,g-5000,[.read g key (s.get key)],s,60,[4]⟩

def noWrite (s : World) (amount g : Nat) : Receipt :=
  let old := s.get key
  ⟨⟨true,[ascii "Syscall out of gas"]⟩,g-5000,
    [.read g key old,.storageFailure (g-5000) key (some (old+amount))],s,60,[4]⟩

def noEvent (s : World) (amount g : Nat) : Receipt :=
  let old := s.get key
  ⟨⟨true,[ascii "Syscall out of gas"]⟩,g-5000-5000,
    [.read g key old,.write (g-5000) key (old+amount),
     .eventFailure (g-5000-5000) [increasedKey] [amount]],s,87,[4]⟩

def accepted (s : World) (amount g : Nat) : Receipt :=
  let old := s.get key
  ⟨⟨false,[]⟩,g-5000-5000-1000+10,
    [.read g key old,.write (g-5000) key (old+amount),
     .emit (g-5000-5000) [increasedKey] [amount]],after s amount,88,[4]⟩

/-- The testing budget includes 10000 gas for admission. A budget below
that threshold never reaches CASM and cannot have an accepted receipt. -/
def result (s : World) (amount budget : Nat) : Receipt :=
  if budget < 38990 then noWithdrawal s (budget-10000)
  else if budget < 43990 then Update.increase.readPanic s (budget-38990)
  else if 2^128 ≤ s.get key+amount then tooLarge s (budget-38990)
  else if budget < 48990 then noWrite s amount (budget-38990)
  else if budget < 49990 then noEvent s amount (budget-38990)
  else accepted s amount (budget-38990)

variable {caller owner amount budget : Nat} {s : World}
local notation "query" => invoke caller owner s amount budget

theorem valid_iff : (query).valid external112 ↔
    caller < 2^251 ∧ owner < 2^251 ∧ budget < 2^64 ∧
      ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus := by
  have sel : external112.selector < 2^250 := by decide
  have inside : external112.offset < contract.code.size := by decide
  have ports : external112.ports.Nodup := by decide
  have rc : external112.ports.contains .rc := by decide
  have validSites : contract.sites.all (fun t => t.pc < contract.code.size) := by decide
  simp only [Request.valid,invoke,request,Bool.and_eq_true,decide_eq_true_eq,sel,inside,ports,rc,
    validSites,List.all_eq_true]
  simp [and_assoc]

theorem after_cells (s : World) (amount : Nat) :
    (after s amount).get key = s.get key + amount ∧
    (after s amount).get ownerKey = s.get ownerKey ∧
    (after s amount).events = s.events ++ [([increasedKey],[amount])] := by
  have ne : (ownerKey == key) = false := by decide
  simp [after,World.get,List.lookup,ne]

theorem commits_iff (s : World) (amount budget : Nat) :
    (result s amount budget).outcome.panic = false ↔
      49990 ≤ budget ∧ s.get key + amount < 2^128 := by
  unfold result
  split_ifs <;> simp [noWithdrawal,Update.readPanic,tooLarge,noWrite,noEvent,accepted] <;> omega

theorem rollback (s : World) (amount budget : Nat)
    (panic : (result s amount budget).outcome.panic = true) :
    (result s amount budget).after = s := by
  unfold result at panic ⊢
  split_ifs at * <;> first | rfl | contradiction

theorem commits (s : World) (amount budget : Nat)
    (ok : (result s amount budget).outcome.panic = false) :
    (result s amount budget).after = after s amount := by
  obtain ⟨paid,fits⟩ := (commits_iff s amount budget).mp ok
  unfold result
  split_ifs <;> first | omega | rfl

theorem closed (s : World) (amount budget : Nat) :
    ((result s amount budget).ops.filter Op.edge).isEmpty = true := by
  unfold result
  split_ifs <;> rfl

#print axioms valid_iff
#print axioms after_cells
#print axioms commits_iff
#print axioms rollback
#print axioms commits
#print axioms closed
end MeteredCounter.Increase
