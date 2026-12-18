import HairyCairoSpec.Sierra.Libfuncs.ByteReverse
import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.Sqrt

/-! # Reversing sixteen bytes through four Bitwise records

See cairo-lang-sierra-to-casm 2.19.6, int/unsigned128.rs. Each round
writes the running word and an aligned mask to the Bitwise segment,
reads the AND lane and updates the word. The remaining two lanes are
skipped. The proof fixes the addresses of all four records.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra Sierra.Reverse

/-- The stage starting at ap offset d and bitwise offset k + j. -/
def reverseStage (ptr : CellRef) (k j : Nat) (a : CellRef) (d n mask shift : Nat) : Checks :=
  [atPtr a ptr (k+j), ⟨tmp d, .imm (mask <<< shift), true⟩, atPtr (tmp d) ptr (k+j+1),
   atPtr (tmp (d+1)) ptr (k+j+2) true,
   times (tmp (d+2)) (tmp (d+1)) (.imm (2 ^ (n+n) - 1 : Nat)),
   plus (tmp (d+3)) a (.deref (tmp (d+2)))]

theorem reverseStage_sound {mem : Memory} {s : Registers} {ptr a : CellRef}
    {k j d n mask shift : Nat} {p x : Felt} (bounded : k + j + 5 ≤ 2 ^ 15)
    (total : ∀ i, (mem i).isSome) (hp : ptr.read mem s = some p) (hx : a.read mem s = some x)
    (checks : (reverseStage ptr k j a d n mask shift).Holds mem s) :
    ∃ y, (tmp (d+3)).read mem s = some y ∧
      round mem (p + Felt.ofInt k + Felt.ofNat' j) x y n mask shift := by
  obtain ⟨write, setMask, writeMask, read, mul, add, _⟩ := checks
  have value := read_imm setMask
  rw [Felt.ofInt_natCast] at value
  obtain ⟨andLane, hand⟩ := read_tmp s (d+1) total
  have first := read_atPtr write hp hx
  have second := read_atPtr writeMask hp value
  have third := read_atPtr read hp hand
  obtain ⟨xorLane, xorStored⟩ :=
    Option.isSome_iff_exists.mp (total (p.val + (k+j) + 2 + 1))
  obtain ⟨orLane, orStored⟩ :=
    Option.isSome_iff_exists.mp (total (p.val + (k+j) + 2 + 1 + 1))
  have reached := read_plus add hx (read_times mul hand rfl)
  rw [Felt.ofInt_natCast] at reached
  refine ⟨_, reached, andLane, xorLane, orLane, ?_, rfl⟩
  refine ⟨rfl, rfl, p, k+j, bounded, ?_, ?_, ?_⟩
  · rw [Felt.add_assoc', Felt.ofInt_add_nat]
  · exact ⟨first, by rw [Nat.add_assoc]; exact second, trivial⟩
  · exact ⟨by rw [Nat.add_assoc]; exact third, xorStored, orStored, trivial⟩

/-- Four stages, followed by a deferred multiplication. -/
def byteReverseImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (ptr, k) ← r.asBuffer
    let a ← ra.asDeref
    if k + 20 ≤ 2 ^ 15 then
      linear (reverseStage ptr k 0 a 0 8 m8 0 ++
        (reverseStage ptr k 5 (tmp 3) 4 16 m16 8 ++
        (reverseStage ptr k 10 (tmp 7) 8 32 m32 24 ++
         reverseStage ptr k 15 (tmp 11) 12 64 m64 56)))
        [advance ptr k 20, [.binOp .mul (tmp 15) (.imm inverse)]]
    else none
  | _ => none

theorem byteReverseImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : byteReverseImpl ins = some c) : c.ImplementsH byteReverse ins := by
  unfold byteReverseImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ptr, k⟩, hr, a, ha, h⟩ := h
  split at h
  case isFalse => cases h
  apply linear_sound h
  intro mem s vs e checks
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, _, hx, last, rfl⟩ := inputCell ha tail
  cases last
  obtain ⟨c₀, cs⟩ := Checks.holds_append checks
  obtain ⟨c₁, cs⟩ := Checks.holds_append cs
  obtain ⟨c₂, c₃⟩ := Checks.holds_append cs
  obtain ⟨y, hy, r₀⟩ := reverseStage_sound (by omega) e.total hp hx c₀
  obtain ⟨z, hz, r₁⟩ := reverseStage_sound (by omega) e.total hp hy c₁
  obtain ⟨w, hw, r₂⟩ := reverseStage_sound (by omega) e.total hp hz c₂
  obtain ⟨u, hu, r₃⟩ := reverseStage_sound (by omega) e.total hp hw c₃
  refine ⟨_, ?_, rfl, p + Felt.ofInt k, x, y, z, w, u, rfl, rfl, r₀, r₁, r₂, r₃⟩
  change (tmp 15).read mem s = some u at hu
  simp [evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hu]

end HairyCairoSpec.Refine
