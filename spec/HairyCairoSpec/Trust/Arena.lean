import HairyCairoSpec.Refine.ArenaCheck
import HairyCairoSpec.Refine.DictFlow
import HairyCairoSpec.Refine.Squash.Bounds

/-! # The arena condition

`felt252_dict_squash` finds the start of a dictionary in the arena table, at an
index the prover supplies. What ties a dictionary to its own start is a check
that the caller makes after the program returned (`validate_segment_arena` in
upstream's executable wrapper, `WriteOnce.arenaCheck` here). The program's own
code does not contain it, so it is a premise about the caller.

`ArenaCondition` states it for one execution, with everything else the
dictionary theorem needs from outside the program. Unlike the two memory
contracts it does not describe an honest prover: the table indices and all
hint values stay arbitrary. A run that breaks it is
`HairyCairoChecker.V1.Adversary.dict_read`.

The opt-in id is `arena.validated`. It is declared in `tools/trust-policy.json`
and enabled nowhere.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Refine
open HairyCairoSpec.Refine.WriteOnce HairyCairoSpec.Refine.DictFlow
open HairyCairoSpec.Refine.Squash (Checked)

/-- The addresses one invocation uses are real (below `2^64`). For a squash,
its gas counter and the cells it consumed through its range-check pointer are
below `2^128`. -/
def RealCells (H : Heap) : Op → List Refine.Value → List Refine.Value → Prop
  | .new, [[p]], [_, [start]] => p.val < 2 ^ 64 ∧ start.val < 2 ^ 64
  | .get, [[p], _], _ => p.val < 2 ^ 64
  | .squash, [[rc], [gas], [p], _], [[rc'], _, _, [out, _]] =>
    rc.val < 2 ^ 64 ∧ p.val < 2 ^ 64 ∧ out.val < 2 ^ 64 ∧ gas.val < 2 ^ 128 ∧ Checked H rc.val rc'.val
  | _, _, _ => True

/-- **The arena condition.** The program was called with the arena pointer `p`
and returned `q`, and performed the invocations `es`. -/
structure ArenaCondition (op : Nat → Option Op) (H : Memory) (es : List Call) (p q : Felt) : Prop where
  /-- Memory is indexed by field elements. -/
  field : ∀ a, H a = H (a % PRIME)
  /-- The caller wrote the first arena record: a table, and no dictionary made or squashed. -/
  opened : ∃ info : Felt, info.val < 2 ^ 64 ∧ 3 ≤ p.val ∧ H (p.val - 3) = some info ∧
    H (p.val - 2) = some 0 ∧ H (p.val - 1) = some 0
  /-- `validate_segment_arena` ran on the returned pointer, in this memory, to its end. -/
  accepted : ∃ (k : Int) (steps : Nat) (s u : Registers), Loaded H s.pc (wordsOf (arenaCheck k)) ∧
    (arenaCheck k).all Instr.valid = true ∧ s.pc + 24 < 2 ^ 64 ∧
    RunIn H (InRange s.pc 24) steps s u ∧ ¬InRange s.pc 24 u.pc ∧ steps < 2 ^ 64 ∧
    CellRef.read H s ⟨.ap, -k⟩ = some q
  /-- Real addresses, a real gas counter, and the range-check builtin on each squash's own cells. -/
  real : ∀ e ∈ es, ∀ o, op e.site = some o → RealCells H o e.ins e.outs

end HairyCairoSpec.Trust
