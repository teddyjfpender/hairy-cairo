import MeteredOZFrame
import MeteredOZSupply

/-! Construct a checked ERC20Upgradeable getter execution from public inputs.
Other storage values may be arbitrary felts. No ownership, balance, hint or
storage oracle is needed beyond the requested prestate. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open MeteredPayment (B)

abbrev Table := List (Entry × MeteredABI.Signature)

def target (table : Table) (cls : Class) :=
  MeteredABI.validate table && decide (cls.entries = table.map Prod.fst) &&
    views.all fun v => recognizes cls v && confirms cls v

def accepted (table : Table) (e : Evidence) :=
  MeteredABI.accepts table e.request e.entry e.result e.witness &&
  Metered.check e.request e.entry e.result e.witness

structure Query where
  before : World
  caller : Nat
  address : Nat
  budget : Nat
  limit : Nat

def typed (p : View) (s : World) : Bool :=
  if p = .owner then s.get ownerKey < 2^251
  else s.get supplyKey < B && s.get (supplyKey+1) < B

def values (p : View) (s : World) :=
  if p = .owner then [s.get ownerKey] else [s.get supplyKey,s.get (supplyKey+1)]

def Query.valid (q : Query) (p : View) :=
  q.caller < 2^251 && q.address < 2^251 && p.prepay ≤ q.budget && q.budget ≤ 2^63 &&
  p.steps ≤ q.limit && q.before.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus) &&
  typed p q.before

/-- Use the generic balance-template operands solely as symbolic registers.
The caller, gas and visible values come from the query. No Payment class
key, selector or code is used in the generated execution. -/
def Query.input (q : Query) (p : View) : Data :=
  let s := q.before
  if p = .owner then
    ⟨q.caller,q.address,s.get ownerKey,0,0,0,0,q.budget+p.shift⟩
  else
    ⟨q.caller,q.address,0,s.get supplyKey,s.get (supplyKey+1),0,0,q.budget+p.shift⟩

def build (cls : Class) (q : Query) (p : View) : Evidence :=
  let x := q.input p
  ⟨request p cls q.before x q.limit,p.entry,receipt p q.before x,
    witness p cls q.before x q.limit⟩

variable {cls : Class} {table : Table} {q : Query} {p : View}

theorem target_exact (ok : target table cls) (p : View) :
    recognizes cls p ∧ confirms cls p := by
  have h := (Bool.and_eq_true_iff.mp ok).2
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p (by cases p <;> simp [views]))

private theorem prepared (funded : q.valid p) :
    Ready .balances (q.input p) ∧ Loaded p q.before (q.input p) ∧
    (q.input p).budget-p.shift = q.budget ∧
    p.returned (q.input p) = values p q.before := by
  simp only [Query.valid,Bool.and_eq_true,decide_eq_true_eq] at funded
  obtain ⟨⟨⟨⟨⟨⟨who,address⟩,enough⟩,budget⟩,_⟩,_⟩,valid⟩ := funded
  have small : p.shift ≤ 34640 := by cases p <;> decide
  have exactCharge : p.prepay + p.shift = 53920 := by cases p <;> decide
  have gas : q.budget+p.shift < 2^64 := by omega
  have prepaid : 53920 ≤ q.budget+p.shift := by omega
  have zero : 0 < B := by decide
  unfold typed at valid
  by_cases owner : p = .owner
  · rw [if_pos owner] at valid
    simp only [Query.input,owner,↓reduceIte,Loaded,View.returned,values,Nat.add_sub_cancel]
    subst p
    exact ⟨⟨who,address,of_decide_eq_true valid,zero,zero,zero,zero,gas,prepaid,.inr (.inl rfl)⟩,
      by trivial,by trivial,by trivial⟩
  · simp only [owner,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at valid
    simp only [Query.input,owner,↓reduceIte,Loaded,View.returned,values,Nat.add_sub_cancel]
    exact ⟨⟨who,address,by change 0 < 2^251; decide,valid.1,valid.2,zero,zero,gas,prepaid,.inr (.inl rfl)⟩,
      ⟨by trivial,by trivial⟩,by trivial,by trivial⟩

/-- All three original entries have an execution with these exact public
inputs, unchanged storage and events, live return words, gas and step count.
The supplied class must pass the same typed dispatch, static success-path
and candidate trajectory checks for every getter. -/
theorem getter_progress (ok : target table cls) (funded : q.valid p) :
    let ev := build cls q p
    accepted table ev ∧ ev.entry = p.entry ∧
    ev.request = ⟨.cairoTesting222,cls,.external,⟨q.caller,q.address,p.entry.selector,false⟩,
      #[],q.budget,q.before,q.limit⟩ ∧
    ev.result.outcome = ⟨false,values p q.before⟩ ∧ ev.result.after = q.before ∧
    ev.result.steps = p.steps ∧ ev.result.remaining = q.budget-p.cost := by
  obtain ⟨ready,loaded,gas,returned⟩ := prepared funded
  have frame := (target_exact ok p).2
  have dispatch := (Bool.and_eq_true_iff.mp ok).1
  simp only [Query.valid,Bool.and_eq_true,decide_eq_true_eq] at funded
  have valid := complete frame ready loaded funded.1.2 funded.1.1.2
  have proof : accepted table (build cls q p) := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨dispatch,(Bool.and_eq_true_iff.mp valid).2⟩,valid⟩
  refine ⟨proof,rfl,?_,?_,rfl,rfl,?_⟩
  · simp only [build,request,gas,View.ctx]
    cases p <;> rfl
  · exact congrArg (fun xs => Outcome.mk false xs) returned
  · exact congrArg (fun n => n-p.cost) gas

#print axioms target_exact
#print axioms getter_progress
end MeteredOZ
