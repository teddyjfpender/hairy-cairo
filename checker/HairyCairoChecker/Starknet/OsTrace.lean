import HairyCairoChecker.SierraCasm.OwnershipTrace

/-! # A recorded OS trace on one immutable memory

The VM trace is evidence, including the PC, AP and FP at each step. No
preselected instructions or call records are inputs to the step test.
This is execution evidence for the supplied bytes. Commitment to those
bytes, the initial frame and the proof system's builtin rules are separate.
-/

namespace HairyCairoChecker.V1.OsTrace

open HairyCairoSpec HairyCairoSpec.Casm

/-- A contiguous step check, reporting the first mismatch in trace order.
No list of indices is allocated, even for a multi-block run. -/
def mismatch (m : Memory) (tr : Nat → Registers) (atStep : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if Traced.stepB m (tr atStep) (tr (atStep+1)) then
      mismatch m tr (atStep+1) n else some atStep

variable {m : Memory} {tr : Nat → Registers} {i n : Nat}

private theorem checked (h : mismatch m tr i n = none) :
    ∀ j, i ≤ j → j < i+n → Step m (tr j) (tr (j+1)) := by
  induction n generalizing i with
  | zero => intro j lo hi; omega
  | succ n ih =>
    rw [mismatch] at h
    split at h
    · rename_i one
      intro j lo hi
      by_cases here : j = i
      · subst j; exact Traced.stepB_sound one
      · exact ih h j (by omega) (by omega)
    · contradiction

/-- All transitions hold, including the last return to the runner. -/
theorem trace (h : mismatch m tr 0 n = none) : Trace m n tr :=
  fun j lt => checked h j (Nat.zero_le _) (by omega)

/-- Extract the exact subrun of a successful check. This is the execution
premise of the instruction proofs. Both ends are states of the same trace. -/
theorem window (h : Trace m n tr) {count : Nat} (fits : i+count ≤ n)
    {region : Nat → Prop} (inside : ∀ j, i ≤ j → j < i+count → region (tr j).pc) :
    RunIn m region count (tr i) (tr (i+count)) := by
  induction count generalizing i with
  | zero => exact .done _
  | succ k ih =>
    rw [show i + (k+1) = i+1+k by omega]
    exact .step (inside i (by omega) (by omega)) (h i (by omega))
      (ih (by omega) (fun j lo hi => inside j (by omega) (by omega)))

/-- A partial observation and its explicitly chosen field-addressed extension.
A hole stays a hole in the evidence. Only the executable completion uses
a default value. Callers must not interpret that default as a range check. -/
def complete (cells : Array (Option Felt)) (defaultValue : Felt) : Memory :=
  fun a => some ((cells[a % PRIME]?.join).getD defaultValue)

/-- Every explicitly recorded field address keeps its observed value. -/
theorem preserves {cells : Array (Option Felt)} {a : Nat} {v : Felt}
    (small : a < PRIME) (present : cells[a]? = some (some v)) (d : Felt) :
    complete cells d a = some v := by
  simp [complete, Nat.mod_eq_of_lt small, present]

/-- Addresses repeat with field period, even at unobserved addresses. -/
theorem periodic (cells : Array (Option Felt)) (d : Felt) (a : Nat) :
    complete cells d (a % PRIME) = complete cells d a := by
  simp only [complete,Nat.mod_mod]

end HairyCairoChecker.V1.OsTrace
