import HairyCairoChecker.Source.CompiledSplit
import HairyCairoSpec.Source.GuaranteeSource
import HairyCairoChecker.Source.ProgramProof

/-! # Verified entry layout and concrete images of bounded_guarantees

The source specifies signed results and range usage. Witnesses are made
separately using the branch condition and the three Euclidean divisions
suggested by the hints. They receive no authority to choose a result.
-/

namespace HairyCairoChecker.Source.GuaranteeProof

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Source HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.Source HairyCairoChecker.V1 ProgramProof GuaranteeSource

/-- The initial range segment follows the stack at its final AP. -/
def args : Call → List Sierra.Value
  | .zero i => [[Felt.ofInt (signed i)]]
  | .split x => CompiledSplit.inputs x
  | .caller => [[118]]

/-- Include the implicit pointer result as well as every explicit payload cell. -/
def result (i : Call) : List Sierra.Value :=
  let values := i.values.map Felt.ofInt
  match i with
  | .zero _ => [values]
  | .split _ => [[Felt.ofNat' (82 + i.rangeCells.length)]]
  | .caller => [[Felt.ofNat' (118 + i.rangeCells.length)], values]

/-- The input representation is injective over the full signed source interval. -/
theorem zero_injective (i j : Fin 11) (h : args (.zero i) = args (.zero j)) : i = j := by
  simp only [args, List.cons.injEq, and_true] at h
  have rep (k : Fin 11) : Sierra.asInt (Felt.ofInt (signed k)) = signed k :=
    Sierra.asInt_ofInt (by unfold signed; omega) (by unfold signed; omega)
  have eq := congrArg Sierra.asInt h
  rw [rep, rep] at eq
  unfold signed at eq
  omega

/-- No wrap or alias is possible at the split's input boundary. -/
theorem split_input (x : Word) : (Felt.ofNat' x.val).val = x.val :=
  (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)))

/-- The split consumes exactly the eight cells prescribed by the source. -/
theorem split_result (x : Word) : result (.split x) = [[90]] := rfl

/-- Metered source semantics, including the closed caller and both open functions. -/
def model (v : Upstream) : Semantics ByteArray Call (List Sierra.Value) where
  admissible bytes := bytes = text (v == .cairo222)
  possible _ i vs := vs = result i
  honest _ i o := o = some (result i)
  honest_possible h := Option.some.inj h

private def nestedSplit (rc : Felt) (n : Nat) : List Felt × List Felt :=
  let radix := 2^32
  let r := n / radix
  let q := r / radix
  let d := q / radix
  let v := [n % radix, r % radix, q % radix, d].map Felt.ofNat'
  let high := v.map fun a => a + Felt.ofNat' (2^128 - radix)
  let frame := [r * radix, q * radix, d * radix, r, q].map Felt.ofNat' ++ v ++ high ++ [rc+8]
  (frame, (v.zip high).flatMap fun (a, b) => [a, b])

private def caller : List Felt :=
  let n := 1512366075204170928972419503379277431
  let (first, left) := nestedSplit 118 n
  let (second, right) := nestedSplit 126 0
  let minusThree := Felt.ofInt (-3)
  [118, 118, 118, 118, Felt.ofNat' n, 67, 43] ++ first ++ [0, 67, 47] ++ second ++
    [0, 67, 51, 1000, minusThree, 67, 55, minusThree, 4, 67, 59, 4] ++
    [134, 1000, minusThree, 4] ++ left ++ right

/-- Concrete images include all call frames and all physical range cells. -/
def image (c : V1.Casm) (i : Call) : Array Felt :=
  let code := #[0] ++ c.bytecode.map Felt.ofInt
  match i with
  | .zero n =>
    let x := Felt.ofInt ((n.val : Int) - 5)
    code ++ #[x, 68, 68, if x == 0 then 1000 else x]
  | .split x => CompiledSplit.image c x
  | .caller => code ++ caller.toArray

/-- Instruction counts excluding the outer RET. -/
def steps : Call → Nat
  | .zero _ => 2
  | .split _ => 20
  | .caller => 66

/-- Original machine entry offsets. -/
def offset : Call → Nat
  | .zero _ => 0
  | .split _ => 7
  | .caller => 37

/-- Both releases have exactly three untrusted hints at the split entry. -/
def hints : List (Nat × List String) :=
  let ap := fun k => CellRef.mk .ap k
  [(7, [renderDivMod ⟨.fp, -3⟩ (2^32) (ap 3) (ap 5),
        renderDivMod (ap 3) (2^32) (ap 4) (ap 6),
        renderDivMod (ap 4) (2^32) (ap 8) (ap 7)])]

/-- Concrete IDs are discovered by type structure and linked across all signatures. -/
def abi (p : V1.Sierra) (z f g : SFunc) : Bool := Id.run do
  let [a] := z.params.map Prod.snd | return false
  let [b] := z.rets | return false
  let [rc, x] := f.params.map Prod.snd | return false
  let [r, triple] := g.rets | return false
  let some row := p.types.lookup a | return false
  return row.generic == "BoundedInt" && row.args.mapM V1.valueArg == some [-5, 5] &&
    V1.plainType p b "felt252" && V1.plainType p rc "RangeCheck" && V1.plainType p x "u128" &&
    f.rets == [rc] && g.params.map Prod.snd == [rc] && r == rc &&
    fields p triple "Struct" tupleId == some [b, b, b] &&
    [a, b, rc, x, triple].mapM p.typeSize == some [1, 1, 1, 1, 3]

/-- Exactly the three expected functions, verified at both Sierra and machine entries. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (cert : Cert) where
  /-- The signed zero test. -/
  zero : SFunc
  /-- The function containing the four verifiers. -/
  split : SFunc
  /-- The closed entry. -/
  main : SFunc
  /-- No unchecked additional functions. -/
  funcs : p.funcs = [zero, split, main]
  /-- The Sierra statement positions. -/
  entries : zero.entry = 0 ∧ split.entry = 10 ∧ main.entry = 17
  /-- All original certified offsets. -/
  pcs : cert.entries = [some 0, some 7, some 37]
  /-- Exact signed code image and hint arguments. -/
  code : c.bytecode.toList = CompiledSplit.words ∧ c.hints = hints

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- Select each entry of the original program. -/
def Layout.function (l : Layout p c cert) : Call → SFunc
  | .zero _ => l.zero
  | .split _ => l.split
  | .caller => l.main

theorem Layout.entry (l : Layout p c cert) (i : Call) {e : Nat}
    (h : (l.function i, some e) ∈ p.funcs.zip cert.entries) : e = offset i := by
  obtain ⟨a,b,g⟩ := l.entries
  have zf : l.zero ≠ l.split := fun eq => by rw [eq] at a; omega
  have zg : l.zero ≠ l.main := fun eq => by rw [eq] at a; omega
  have fg : l.split ≠ l.main := fun eq => by rw [eq] at b; omega
  rw [l.funcs, l.pcs] at h
  cases i <;> simp [Layout.function, zf, zg, fg, Ne.symm zf, Ne.symm zg, Ne.symm fg, offset] at h ⊢ <;> exact h

/-- This policy fixes the full source, signatures, offsets and witnesses independently. -/
def policy (v : Upstream) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert) :
    Policy Call (Layout program code receipt) where
  source := model v
  args := args
  result := result
  exactResult _ _ := Iff.rfl
  image := image
  steps := steps
  offset := offset
  function := Layout.function
  nominal l := abi program l.zero l.split l.main

end HairyCairoChecker.Source.GuaranteeProof
