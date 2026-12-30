import MeteredCounterSource

/-! Each equality reduces the checker's own UTF-8, padding, permutation
and truncation on the literal name. Separate lemmas bound the memory
used by kernel conversion. There is no native decision or supplied trace. -/
namespace MeteredCounter.Source.Literal
open HairyCairoChecker.Keccak

def decreased : Nat :=
  364451368385661037075321874576483508309644891427381190745986300576661518140

def Names (hash : String → Nat) : Prop :=
  hash "constructor" = createEntry.selector.val ∧
  hash "get_counter" = readEntry.selector.val ∧
  hash "increase_counter" = incEntry.selector.val ∧
  hash "decrease_counter" = decEntry.selector.val ∧
  hash "counter" = countKey.val ∧
  hash "other_contract" = targetKey.val ∧
  hash "CounterIncreased" = increased.val ∧
  hash "CounterDecreased" = decreased ∧
  hash "decrease_allowed" = callback.val

instance (hash : String → Nat) : Decidable (Names hash) := by unfold Names; infer_instance

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

private theorem constructorName : starknet "constructor" = createEntry.selector.val := by decide +kernel
private theorem getterName : starknet "get_counter" = readEntry.selector.val := by decide +kernel
private theorem increaseName : starknet "increase_counter" = incEntry.selector.val := by decide +kernel
private theorem decreaseName : starknet "decrease_counter" = decEntry.selector.val := by decide +kernel
private theorem countName : starknet "counter" = countKey.val := by decide +kernel
private theorem targetName : starknet "other_contract" = targetKey.val := by decide +kernel
private theorem increaseEvent : starknet "CounterIncreased" = increased.val := by decide +kernel
private theorem decreaseEvent : starknet "CounterDecreased" = decreased := by decide +kernel
private theorem callbackName : starknet "decrease_allowed" = callback.val := by decide +kernel

theorem names : Names starknet :=
  ⟨constructorName, getterName, increaseName, decreaseName, countName,
   targetName, increaseEvent, decreaseEvent, callbackName⟩

#print axioms names
end MeteredCounter.Source.Literal
