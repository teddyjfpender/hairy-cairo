import HairyCairoChecker.SourceSierra.Claim

/-!
# Numbers that bound every run

`costs` proposes a number of statements for each Sierra statement: the longest path from it, with all
callees. `stops` checks the proposal with `Paid` and asks for a number at every function of the
table. A statement on a cycle, or one that calls a function on a cycle, gets none. So a source
without loops and recursion is not matched by a Sierra program that may run forever.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.SourceSierra
open HairyCairoChecker.V1.Target (Input)

variable {p : V1.Sierra} {md : Meta}

/-! ## The proposal -/

/-- The number of a statement from those of the statements after it. Zero if one is missing. -/
def costOf (w : Array Nat) (i : Nat) : Option PStmt → Nat
  | some (.invoke _ _ brs) =>
    let next := brs.map fun x => w.getD x.1 0
    if next.contains 0 then 0 else next.foldl max 0 + 1
  | some (.call entry _ _ _) =>
    if w.getD entry 0 == 0 || w.getD (i+1) 0 == 0 then 0 else w.getD entry 0 + w.getD (i+1) 0 + 1
  | some (.ret _) => 1
  | none => 0

/-- One round, from the last statement to the first. Compiled branches go forward, so a round settles
every function whose callees are settled. -/
def costRound (code : List (Nat × Option PStmt)) (w : Array Nat) : Array Nat :=
  code.foldl (fun w x => if w.getD x.1 0 == 0 then w.setIfInBounds x.1 (costOf w x.1 x.2) else w) w

/-- Rounds until nothing changes. -/
def costRounds (code : List (Nat × Option PStmt)) : Nat → Array Nat → Array Nat
  | 0, w => w
  | n + 1, w => let v := costRound code w; if v == w then w else costRounds code n v

/-- **The proposed numbers.** Untrusted. -/
def costs (p : V1.Sierra) (md : Meta) : Array Nat :=
  let code := ((List.range p.stmts.size).map fun i => (i, strictMeaning p md i)).reverse
  costRounds code (p.funcs.length + 1) (Array.replicate p.stmts.size 0)

/-! ## The check -/

/-- The numbers cover all statements, and every function of the table has one. -/
def stops (p : V1.Sierra) (md : Meta) (table : List (Nat × Nat)) (w : Array Nat) : Bool :=
  ((List.range w.size).all fun i =>
    w.getD i 0 == 0 || paidAt (fun k => w.getD k 0) i (strictMeaning p md i)) &&
  table.all fun x => (p.funcs[x.2]?).all fun f => w.getD f.entry 0 != 0

/-- Recorded appends do not change the control flow. -/
theorem paidAt_recorded (full : Prop) (w : Nat → Nat) (i : Nat) :
    paidAt w i (recorded full p md i) = paidAt w i (strictMeaning p md i) := by
  unfold recorded
  cases strictMeaning p md i with
  | none => rfl
  | some s => simp only [Option.map_some]; split <;> cases s <;> rfl

/-- **Checked numbers bound every run of every function in the table.** -/
theorem stops_sound {table : List (Nat × Nat)} {w : Array Nat} (ok : stops p md table w = true)
    {i : Input p} {e k : Nat} (at_ : table.lookup e = some k) (f : p.funcs[k]? = some i.f) :
    Stops p md i := by
  simp only [stops, Bool.and_eq_true] at ok
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp at_
  have named := List.all_eq_true.mp ok.2 (e, k) (by simp)
  simp only [f, Option.all_some, bne_iff_ne] at named
  refine ⟨w.getD i.f.entry 0, fun full H n run => run.short (w := fun k => w.getD k 0) ?_ named⟩
  intro x pos
  rw [paidAt_recorded]
  have small : x < w.size := by
    refine Nat.lt_of_not_le fun big => pos ?_
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none big, Option.getD_none]
  have row := List.all_eq_true.mp ok.1 x (List.mem_range.mpr small)
  rcases Bool.or_eq_true .. |>.mp row with zero | paid
  · exact absurd (eq_of_beq zero) pos
  · exact paid

/-- The refusal of a Sierra program that may run forever where the source does not. -/
def endless : String :=
  "the Sierra program has a cycle, and the source has no loop and no recursion"

end HairyCairoChecker.V1.SourceSierra
