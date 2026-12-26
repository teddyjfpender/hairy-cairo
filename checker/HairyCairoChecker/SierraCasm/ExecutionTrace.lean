import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # Relocated observations of a concrete, checked CASM execution -/

namespace HairyCairoChecker.V1.Automatic

open HairyCairoSpec HairyCairoSpec.Casm

/-- A signed immediate in the accepted interval has a nonzero representative.
The witness contains the actual cell at the relocated address. Extending a
short image by zero could never have supplied this word. -/
theorem checkRun_signedWord {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc}
    {image : Array Felt} {steps : Nat} {args vs : List Sierra.Value}
    (accepted : checkRun p c cert md f image steps args = .ok vs)
    {k : Nat} {n : Int} (word : c.bytecode[k]? = some n)
    (lo : -(PRIME : Int) < n) (neg : n < 0) :
    image[1 + k]?.map Fin.val = some (PRIME + n).toNat := by
  obtain ⟨_, _, _, execution⟩ := checkRun_sound accepted
  have size : k < c.bytecode.size := (Array.getElem?_eq_some_iff.mp word).choose
  have loadedWord := execution.machine.loaded k (by simpa using size)
  have eq := (Array.getElem?_eq_some_iff.mp word).choose_spec
  simp only [Array.getElem_toList, eq, memoryAt, Option.some.injEq] at loadedWord
  have value := congrArg Fin.val loadedWord
  rw [Felt.val_ofInt_of_neg neg (Int.le_of_lt lo)] at value
  cases cell : image[1 + k]? with
  | some x =>
    rw [cell] at value
    exact congrArg some value
  | none =>
    rw [cell] at value
    change 0 = (PRIME + n).toNat at value
    omega

end HairyCairoChecker.V1.Automatic
