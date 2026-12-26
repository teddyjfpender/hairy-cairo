import MeteredCounterSound
import MeteredCounterHost
import MeteredCounterPath

/-! Exact checked behavior of get_counter() in the original 2.22.0
new_syntax_test_contract__counter_contract. The first profile is the
success domain: valid owner, caller and storage, empty calldata, at
least 19,480 gas, and a u128 at the counter key. This is a VM theorem
about one entry. It does not prove other methods maintain this invariant,
source refinement, deployment identity or the caller's authorization. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

variable {caller owner budget : Nat} {s : World}
local notation "q" => request caller owner s budget
local notation "rcpt" => success s budget
local notation "wit" => witness caller owner s budget

private theorem header :
    (statement q entry rcpt wit).header (wit).fixture := by
  unfold Statement.header
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have nodup : [Port.rc.name].Nodup := by simp
  have start : RegistersValid (initial entry) := by decide
  have zero : Address.Valid64 ⟨0,0⟩ := by decide
  repeat' first | rfl | exact nodup | exact start | exact zero | apply And.intro

/-- A concrete immutable memory and executable checked trace exist without
any progress, oracle or trace hypothesis. -/
theorem complete (valid : (q).valid entry) (paid : 19480 ≤ budget)
    (fit : s.get key < 2^128) : Metered.check q entry rcpt wit = true := by
  have small : budget < 2^64 := (valid_iff.mp valid).2.2.1
  have gas : budget-14480 < 2^64 := (Nat.sub_le ..).trans_lt small
  have gate : admitCall q = .enter entry (q).gas :=
    admission.mpr ⟨rfl,valid,show 10000 ≤ budget by omega,rfl⟩
  obtain ⟨m,write,read⟩ := Segments.install (f := (wit).fixture)
    (fits (budget-14480) (s.get key)) rfl
  have data : m.read = view (budget-14480) (s.get key) := read
  unfold Metered.check frame
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨rfl,⟨⟨gate,?_⟩,?_⟩,?_⟩
  · have eq : shape q entry rcpt wit =
        (true && decide ((rcpt).remaining ≤ budget) && true && true && true && true) := by rfl
    have funds : (rcpt).remaining ≤ budget := Nat.sub_le ..
    rw [eq]
    simp [funds]
  · change close s [.read (budget-14480) key (s.get key)] ⟨false,[s.get key]⟩ = some s
    simp [close,replay,settle]
  · unfold checkWith
    rw [write]
    simp only [Bool.and_eq_true]
    exact ⟨header,⟨⟨⟨⟨fullImage data _ rfl rfl,publicIn _ _ _ _ data paid⟩,
      publicOut _ _ _ _ data paid⟩,ports data gas fit⟩,
      checkedPath rfl rfl rfl data gas⟩,host _ _ _ _ data paid small fit⟩

/-- A typed witness exists exactly at or above 28 steps, with the
specified return, remaining gas, read, builtin use and unchanged world.
A second adversarial witness cannot change any of those observations. -/
theorem exact_get {r : Receipt} {table : List (Entry × MeteredABI.Signature)}
    (typed : MeteredABI.validate table) (rows : contract.entries = table.map Prod.fst)
    (valid : (q).valid entry) (paid : 19480 ≤ budget) (fits : s.get key < 2^128)
    (limit : Nat) :
    (∃ w, MeteredABI.accepts table {(q) with stepLimit := limit} entry r w) ↔
      28 ≤ limit ∧ r = success s budget := by
  constructor
  · rintro ⟨w,accepted⟩
    have ok := (Bool.and_eq_true_iff.mp accepted).2
    have eq := unique paid fits ok
    obtain ⟨_,cert⟩ := frame_sound ok
    subst r
    exact ⟨cert.count.2,rfl⟩
  · rintro ⟨bound,rfl⟩
    have ok := (Bool.and_eq_true_iff.mp (complete valid paid fits)).2
    exact ⟨wit,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨typed,decide_eq_true rows⟩,(frame_limit ok limit).mpr bound⟩⟩

#print axioms complete
#print axioms exact_get
end MeteredCounter
