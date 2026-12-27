import MeteredSchedule
import MeteredClass
import MeteredCounterConstructorProgress

/-! Public input domains and the state invariant for the original
new_syntax_test_contract counter. The address slot holds the other
contract's address, never the address of the counter's caller. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredSchedule

namespace MeteredCounter.Policy

abbrev AddressValue := Fin (2^251)
abbrev Amount := Fin (2^128)

structure Limits where
  caller : AddressValue
  gas : Fin (2^64)
  steps : Nat

/-- Check every storage key and value, including shadowed bindings.
Only the latest value of each named slot needs the more restrictive type. -/
structure Valid (s : World) : Prop where
  store : MeteredClass.Representable s
  counter : s.get key < 2^128
  other : s.get ownerKey < 2^251

theorem empty (events) : Valid ⟨[],events⟩ :=
  ⟨by simp [MeteredClass.Representable],
   show 0 < 2^128 by decide,show 0 < 2^251 by decide⟩

theorem initialized {s : World} (store : MeteredClass.Representable s)
    (n : Amount) (other : AddressValue) :
    Valid (Constructor.after s n.val other.val) := by
  constructor
  · intro kv mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨show ownerKey < 2^251 by decide,other.isLt.trans (by decide)⟩
    rcases List.mem_cons.mp tail with rfl | before
    · exact ⟨show key < 2^251 by decide,n.isLt.trans (by decide)⟩
    exact store kv before
  · exact n.isLt
  · exact other.isLt

def read (i : Limits) : MeteredSchedule.Call :=
  ⟨⟨i.caller.val,entry.kind,entry.selector,#[],i.gas.val,i.steps,false⟩,
    entry,fun s => getterResult s i.gas.val⟩

def create (i : Limits) (n : Amount) (other : AddressValue) : MeteredSchedule.Call :=
  ⟨⟨i.caller.val,constructorEntry.kind,constructorEntry.selector,
      Constructor.calldata n.val other.val,i.gas.val,i.steps,false⟩,
    constructorEntry,fun s => Constructor.result s n.val other.val i.gas.val⟩

variable {table : MeteredClass.Table}

theorem read_exact (typed : MeteredABI.validate table)
    (rows : contract.entries = table.map Prod.fst) (address : AddressValue) (i : Limits) :
    Exact contract table address.val Valid (read i) := by
  constructor
  · intro s valid r
    have req : (request i.caller.val address.val s i.gas.val).valid entry :=
      (valid_iff ..).mpr ⟨i.caller.isLt,address.isLt,i.gas.isLt,valid.store⟩
    exact (exact_getter (r := r) typed rows req valid.counter i.steps).trans and_assoc.symm
  · intro s _
    change ((getterResult s i.gas.val).ops.filter Op.edge).isEmpty = true
    unfold getterResult
    split_ifs <;> rfl
  · intro s valid
    change Valid (getterResult s i.gas.val).after
    unfold getterResult
    split_ifs <;> exact valid
  · intro s _ _
    change (getterResult s i.gas.val).after = s
    unfold getterResult
    split_ifs <;> rfl

theorem initialize_exact (typed : MeteredABI.validate table)
    (rows : contract.entries = table.map Prod.fst) (address : AddressValue) (i : Limits)
    (n : Amount) (other : AddressValue) :
    Exact contract table address.val Valid (create i n other) := by
  constructor
  · intro s valid r
    have req : (Constructor.invoke i.caller.val address.val s n.val other.val i.gas.val).valid
        constructorEntry := (Constructor.valid_iff ..).mpr
          ⟨i.caller.isLt,address.isLt,i.gas.isLt,valid.store⟩
    exact (Constructor.exact_constructor (r := r) typed rows req n.isLt other.isLt i.steps).trans
      and_assoc.symm
  · intro s _
    change ((Constructor.result s n.val other.val i.gas.val).ops.filter Op.edge).isEmpty = true
    unfold Constructor.result
    split_ifs <;> rfl
  · intro s valid
    change Valid (Constructor.result s n.val other.val i.gas.val).after
    unfold Constructor.result
    split_ifs <;> first | exact valid | exact initialized valid.store n other
  · intro s _ panic
    change (Constructor.result s n.val other.val i.gas.val).outcome.panic = true at panic
    change (Constructor.result s n.val other.val i.gas.val).after = s
    unfold Constructor.result at *
    split_ifs at * <;> first | rfl | cases panic

#print axioms empty
#print axioms initialized
#print axioms read_exact
#print axioms initialize_exact
end MeteredCounter.Policy
