import HairyCairoSpec.Refine.Chain
import HairyCairoSpec.Refine.Reserved
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.Words

/-! # Checking word decomposition with four consecutive verifiers -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem valid_word {x : Felt} (h : TokenKind.word.Valid [x]) : x.val < 2 ^ 32 := by
  obtain ⟨_, eq, small⟩ := h
  cases eq
  exact small

theorem word_equation {x a b c d : Felt}
    (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) (hc : c.val < 2 ^ 32) (hd : d.val < 2 ^ 32)
    (eq : let k := Felt.ofInt (2 ^ 32)
          x = ((d * k + c) * k + b) * k + a) :
    x.val = ((d.val * 2 ^ 32 + c.val) * 2 ^ 32 + b.val) * 2 ^ 32 + a.val := by
  dsimp only at eq
  rw [eq]
  simp only [Felt.val_add, Felt.val_mul, show (Felt.ofInt (2 ^ 32)).val = 2 ^ 32 by decide,
    PRIME_eq]
  omega

/-- This producer's four tokens must be verified in little-endian order. -/
def wordDeferred : Deferred where
  kind := .word
  offset := 0
  count := 4
  back := false
  discard := false
  weak := wordWitness
  strong := guaranteedWords
  pre := rfl
  prove := by
    rintro i ins outs _ ⟨rfl, x, a, b, c, d, rfl, rfl, eq⟩
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [TokenKind.Ready]
    · intro verified
      simp only [List.drop_zero, List.forall_mem_cons] at verified
      obtain ⟨a', b', c', d', -⟩ := verified
      have ha := valid_word a'
      have hb := valid_word b'
      have hc := valid_word c'
      have hd := valid_word d'
      exact ⟨rfl, x, a, b, c, d, rfl, rfl, ha, hb, hc, hd, word_equation ha hb hc hd eq⟩

/-- Three divisions by 2^32 and the four returned tokens. -/
def wordWitnessImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref x]] =>
    let k := DerefOrImm.imm (2 ^ 32)
    reserved 3 [
      times (tmp 0) (tmp 3) k, plus x (tmp 0) (.deref (tmp 5)),
      times (tmp 1) (tmp 4) k, plus (tmp 3) (tmp 1) (.deref (tmp 6)),
      times (tmp 2) (tmp 8) k, plus (tmp 4) (tmp 2) (.deref (tmp 7))]
      [[.deref (tmp 5)], [.deref (tmp 6)], [.deref (tmp 7)], [.deref (tmp 8)]]
  | _ => none

theorem wordWitnessImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : wordWitnessImpl ins = some c) : c.Implements wordWitness ins := by
  unfold wordWitnessImpl at h
  split at h
  case h_2 => cases h
  rename_i cell
  apply reserved_sound (sem := fun _ => wordWitness) h
  intro mem s vs e checks
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell (c := cell) rfl e.inputs
  cases done
  obtain ⟨a, ha⟩ := read_tmp s 5 e.total
  obtain ⟨b, hb⟩ := read_tmp s 6 e.total
  obtain ⟨c, hc⟩ := read_tmp s 7 e.total
  obtain ⟨d, hd⟩ := read_tmp s 8 e.total
  obtain ⟨m₁, a₁, m₂, a₂, m₃, a₃, -⟩ := checks
  have top := read_plus a₃ (read_times m₃ hd rfl) hc
  have mid := read_plus a₂ (read_times m₂ top rfl) hb
  have low := read_plus a₁ (read_times m₁ mid rfl) ha
  exact ⟨[[a], [b], [c], [d]],
    by simp [evalRefs, RefExpr.eval, CellExpr.eval, List.mapM_cons, ha, hb, hc, hd],
    rfl, x, a, b, c, d, rfl, rfl, Option.some.inj (hx.symm.trans low)⟩

end HairyCairoSpec.Refine
