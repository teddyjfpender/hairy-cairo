import HairyCairoSpec.EndToEnd.Typed
import HairyCairoChecker.EndToEnd.Addition

/-!
# Compiled addition on typed cells

`Accepts.typed` on real compiler output: the words of `uN_overflowing_add` that `EndToEnd/Addition`
certifies, for all five widths. Every accepted run has names for its addresses, so chapter 23 applies to
it, and at every placement above address 0 such a run exists.
-/

namespace HairyCairoChecker.EndToEnd.Addition

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.EndToEnd
open HairyCairoSpec.Source.Addition HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source

/-- The check of kinds accepts the words of all five widths. The code reads one range-check cell. -/
theorem kinds_flow : ∀ bits ∈ [8, 16, 32, 64, 128], sorted (bounds (decide (bits = 128))) 1
    (CompiledAdd.words (2 ^ bits) (decide (bits = 128))) [.rangeCheck, .word 0, .word 0] 9 0 = true := by
  decide +kernel

/-- The words that chapter 23 runs on cairo-vm-lean are the ones certified here for `u8`. -/
theorem example_words : CompiledAdd.words (2 ^ 8) false = Segmented.additionWords := by decide +kernel

variable {bits : Nat} {bytes : ByteArray} {version : Upstream}
  {p : V1.Sierra} {c : V1.Casm} {cert : Cert}

-- `Accepts.names` for these words.
private theorem names (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) {l : Placement} (legal : l.Legal c.bytecode.toList.length 3 6) (above : Above l)
    {mem : Memory} {n : Nat} {t : Registers} (acc : Accepts (direct (entry bits)) (artifact c cert) i l mem n t) :
    ∃ β m target s u, Segmented.Realizes (· == .stone) mem n ((entry bits).start (artifact c cert) i l) t l.halt
        β m target s u ∧ ∀ p c, m p = some c → l.base ≤ p.flat β ∧ p.flat β < l.cursor + 1 := by
  have f := fit v extra i
  have code : (artifact c cert).words = CompiledAdd.words (2 ^ bits) (decide (bits = 128)) := (shape v).1
  have len : c.bytecode.toList.length = c.bytecode.size := Array.length_toList
  have offset : (artifact c cert).offset 0 = 0 := by
    simp [artifact, Artifact.offset, Artifact.entry, v.function.2.2.1]
  refine acc.names (width := 1) (fuel := 9) (f := (use bits v.f i).bounds) legal above (len ▸ f.size.2) f.room ?_
  change sorted _ 1 (artifact c cert).words _ 9 ((artifact c cert).offset 0) = true
  rw [offset, code]
  exact kinds_flow bits v.legal.1

/-- **The certified program runs on typed cells.** At every legal placement above address 0 a run is
accepted, and every accepted run is a run of typed cells with the same memory, registers and steps. -/
theorem typedRuns (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) {l : Placement} (legal : l.Legal c.bytecode.toList.length 3 6) (above : Above l) :
    let m := direct (entry bits)
    let b := artifact c cert
    (∃ mem n t, Accepts m b i l mem n t) ∧ ∀ mem n t, Accepts m b i l mem n t →
      Segmented.Realizable (· == .stone) mem n ((entry bits).start b i l) t l.halt :=
  ⟨(runs v extra i legal).1, fun _ _ _ acc =>
    let ⟨β, m, target, s, u, r, _⟩ := names v extra i legal above acc
    ⟨β, m, target, s, u, r⟩⟩

/-- **What the certificate says holds for every named run.** A run of typed cells at this placement, on a memory
with the public cells and the range rule, takes at most nine steps and shows the sum and the flag. Chapter 23 gives
such runs from cairo-vm-lean. -/
theorem namedRuns (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) {l : Placement} (legal : l.Legal c.bytecode.toList.length 3 6) {mem : Memory} {n : Nat}
    {t : Registers} {on : OpcodeExtension → Bool} {β : Segmented.Bases} {m : Segmented.Store}
    {target : Segmented.Pointer} {s u : Segmented.State}
    (r : Segmented.Realizes on mem n ((entry bits).start (artifact c cert) i l) t l.halt β m target s u)
    (apart : ∀ p c, m p = some c → p.flat β = l.halt → p = target) (total : ∀ a, (mem a).isSome)
    (cells : ∀ x ∈ (direct (entry bits)).cells (artifact c cert) i l, mem x.1 = some x.2)
    (rule : RangeRule mem ((entry bits).pointer i) ((entry bits).start (artifact c cert) i l) t) :
    n ≤ 9 ∧ (stackRef 3).eval mem t = some ((Felt.ofNat' l.cursor + 1) :: data bits i) :=
  (runs v extra i legal).2 mem n t (.of_typed r apart total cells rule)

/-- **The premises of `namedRuns` hold together**, for every certified program and every input. This is so at each
legal placement above address 0 whose return address is below the code or behind the one range-check cell that the
code reads, and such a placement exists. -/
theorem namedRuns_hold (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) :
    (∃ l : Placement, l.Legal c.bytecode.toList.length 3 6 ∧ Above l ∧ (l.halt < l.base ∨ l.cursor < l.halt)) ∧
    ∀ l : Placement, l.Legal c.bytecode.toList.length 3 6 → Above l → (l.halt < l.base ∨ l.cursor < l.halt) →
      ∃ mem n t β m target s u,
        Segmented.Realizes (· == .stone) mem n ((entry bits).start (artifact c cert) i l) t l.halt β m target s u ∧
        (∀ p c, m p = some c → p.flat β = l.halt → p = target) ∧ (∀ a, (mem a).isSome) ∧
        (∀ x ∈ (direct (entry bits)).cells (artifact c cert) i l, mem x.1 = some x.2) ∧
        RangeRule mem ((entry bits).pointer i) ((entry bits).start (artifact c cert) i l) t := by
  refine ⟨?_, fun l legal above free => ?_⟩
  · have small : c.bytecode.toList.length ≤ 24 := by
      rw [show c.bytecode.toList.length = c.bytecode.size from Array.length_toList, ← (shape v).2.1]
      cases decide (bits = 128) <;> decide
    refine ⟨⟨1, c.bytecode.toList.length + 6, 1, c.bytecode.toList.length + 13, c.bytecode.toList.length + 12⟩,
      ?_, ?_, .inr (Nat.lt_succ_self _)⟩ <;> constructor <;> simp only <;> omega
  · obtain ⟨mem, n, t, acc⟩ := (runs v extra i legal).1
    obtain ⟨β, m, target, s, u, r, inside⟩ := names v extra i legal above acc
    exact ⟨mem, n, t, β, m, target, s, u, r, fun p c h same => by have := inside p c h; omega,
      acc.total, acc.loaded, acc.rules⟩

end HairyCairoChecker.EndToEnd.Addition
