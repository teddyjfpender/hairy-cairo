import HairyCairoSpec.EndToEnd.LinkControls
import HairyCairoSpec.Starknet.Controls
import HairyCairoSpec.Starknet.Link
import HairyCairoSpec.Starknet.Run

/-!
# Two proved artifacts behind the Starknet host

The premises of `linked` and `linked_sound` can be met. A caller calls another contract and catches
its panic. The callee writes to storage and panics. Both artifacts are one executed `ret`, and their
reader takes the reply from memory that no instruction constrains. They are test data: no compiled
contract is involved.
-/

namespace HairyCairoSpec.Starknet.LinkControls

open HairyCairoSpec.Source HairyCairoSpec.Casm HairyCairoSpec.EndToEnd HairyCairoSpec.Target
open HairyCairoSpec.EndToEnd.Controls (cell image image_loads cell_image only ret)

/-! ## A reply in memory -/

/-- Read a reply: gas, tag, length and words. Tag 3 is a success with one list. -/
def reply (mem : Memory) : Reply :=
  let words := (List.range (cell mem 232).val).map fun k => cell mem (233 + k)
  ⟨(cell mem 230).val,
    if cell mem 231 = 0 then .done [] else if cell mem 231 = 1 then .failed words
    else if cell mem 231 = 3 then .done [words] else .garbled⟩

/-- Write a reply down. -/
def record (gas tag : Felt) (words : List Felt) (a : Nat) : Felt :=
  if a = 230 then gas else if a = 231 then tag
  else if a = 232 then Felt.ofNat' words.length else words.getD (a - 233) 0

theorem reads (x gas tag : Felt) (words : List Felt) (short : words.length ≤ 8) :
    reply (image x (record gas tag words)) = ⟨gas.val, if tag = 0 then .done [] else
      if tag = 1 then .failed words else if tag = 3 then .done [words] else .garbled⟩ := by
  have len : (Felt.ofNat' words.length).val = words.length := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt short (by decide))]
  have data : ((List.range words.length).map fun k =>
      cell (image x (record gas tag words)) (233 + k)) = words := by
    refine List.ext_getElem (by simp) fun k h _ => ?_
    have lt : k < words.length := by simpa using h
    simp only [List.getElem_map, List.getElem_range, cell_image (show 201 < 233 + k by omega)]
    have a : 233 + k ≠ 230 := by omega
    have b : 233 + k ≠ 231 := by omega
    have c : 233 + k ≠ 232 := by omega
    simp [record, a, b, c, lt]
  simp only [reply, cell_image (show 201 < 230 by decide), cell_image (show 201 < 231 by decide),
    cell_image (show 201 < 232 by decide)]
  simp only [record, ite_true, show (231 : Nat) ≠ 230 by decide, show (232 : Nat) ≠ 230 by decide,
    show (232 : Nat) ≠ 231 by decide, ite_false, len] at data ⊢
  rw [data]

/-- Replies that this memory layout can hold. -/
def Fits (r : Reply) : Prop := r.gas < 2 ^ 64 ∧ match r.answer with
  | .done [] => True
  | .done [d] | .failed d => d.length ≤ 8
  | _ => False

theorem written (x : Felt) {r : Reply} (ok : Fits r) : ∃ more, reply (image x more) = r := by
  obtain ⟨g, answer⟩ := r
  obtain ⟨gas, fits⟩ := ok
  have back : (Felt.ofNat' g).val = g := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans gas (by decide))]
  match answer, fits with
  | .done [], _ => exact ⟨record (Felt.ofNat' g) 0 [], by rw [reads _ _ _ _ (by decide), back]; rfl⟩
  | .done [d], short => exact ⟨record (Felt.ofNat' g) 3 d, by rw [reads _ _ _ _ short, back]; rfl⟩
  | .failed d, short => exact ⟨record (Felt.ofNat' g) 1 d, by rw [reads _ _ _ _ short, back]; rfl⟩

/-! ## Contracts that make one request -/

/-- A contract that makes one request and turns the reply into an outcome. -/
structure Single where
  /-- The system call. -/
  op : Op
  /-- The outcome. -/
  finish : Reply → Outcome

/-- What a frame without the entry charge is told. -/
def poor (i : Frame 8) : Outcome := ⟨.refused [text "Out of gas"], i.gas.val⟩

/-- Its request, with the gas after the entry charge. -/
def Single.asks (p : Single) (i : Frame 8) : Request := p.op.request (i.gas.val - entryCost)

/-- Its source meaning. -/
def Single.tree (p : Single) : Code 8 := fun i =>
  if i.gas.val < entryCost then .done (poor i) else .ask (p.asks i) fun r => .done (p.finish r)

/-- Its artifact: one `ret`, with the reply in unconstrained memory. -/
def Single.machine (p : Single) :
    Platform Unit (Frame 8) Request Reply Outcome (Usage Unit) Unit where
  admissible _ := True
  refuses _ i := if i.gas.val < entryCost then some (poor i, fun _ => 0) else none
  fits _ _ _ := True
  start _ _ _ := ⟨1, 100, 100⟩
  cells _ _ _ := EndToEnd.Controls.cells ret 0
  halt _ := 200
  rules _ _ _ _ _ _ := True
  read _ i _ mem n _ := ([⟨p.asks i, reply mem⟩], p.finish (reply mem), fun _ => n)

/-- One step for a frame that starts, none for a refused one. -/
def single : Meter (trees (Frame 8) Request Reply Outcome) (Usage Unit) where
  cost p i t o k := (p i).takes t o ∧ k = fun _ => if i.gas.val < entryCost then 0 else 1
  exact := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- The exact step count. -/
abbrev same : Frame 8 → Usage Unit → Usage Unit → Prop := within fun _ _ => .exact

/-- **Contracts one by one**, against every host that respects `starknet 8`. -/
theorem Single.correct {p : Single}
    (fits : ∀ i r, (starknet 8).ok i [] (p.asks i) r → Fits r)
    (settled : ∀ i r, (starknet 8).ok i [] (p.asks i) r → (p.finish r).Settled) :
    Correct (starknet 8) same Outcome.Settled single p.machine p.tree () where
  real := ⟨trivial, trivial, ⟨Controls.frame 0⟩, fun _ => ⟨(), trivial⟩⟩
  sound := by
    intro i _ mem t o k c _ run
    cases run with
    | refused eq =>
      simp only [Single.machine] at eq
      split at eq
      · cases eq
        rename_i low
        exact ⟨trivial, _, ⟨by simp [Single.tree, low, Tree.takes], rfl⟩, fun _ => by
          simp [Allowance.Holds, low]⟩
      · cases eq
    | ran no run eq =>
      simp only [Single.machine] at no
      split at no
      · cases no
      rename_i high
      obtain ⟨rfl, -⟩ := only run.loaded run.run run.halted
      cases eq
      exact ⟨settled _ _ c.1, _, ⟨by simp [Single.tree, high, Tree.takes], rfl⟩, fun _ => by
        simp [Allowance.Holds, high]⟩
  provable := by
    intro i _ e meets _
    by_cases low : i.gas.val < entryCost
    · exact ⟨fun _ => none, [], _, _, .refused (by simp only [Single.machine, low, ite_true]; rfl),
        trivial⟩
    · obtain ⟨more, eq⟩ := written 0 (fits i _ (meets [] (p.asks i)))
      exact ⟨image 0 more, _, _, _,
        .ran (n := 1) (t := ⟨200, 100, 100⟩) (by simp [Single.machine, low])
          ⟨fun _ => rfl, image_loads 0 _, .step (by decide : (1 : Nat) ≠ 200)
            (EndToEnd.Controls.step (image_loads 0 _)) (.done _), rfl, trivial⟩ rfl, eq, trivial⟩

/-! ## The two contracts -/

/-- Calls entry point 5 of contract 7 and returns what came back: 1, or 0 and the revert data. -/
def caller : Single where
  op := .call 7 5 []
  finish r := ⟨match r.answer with
    | .done _ => .returned [1]
    | .failed e => .returned (0 :: e)
    | .garbled => .malformed, r.gas⟩

/-- Writes 9 to key 1 and panics. -/
def callee : Single := ⟨.write 0 1 9, fun r => ⟨.panicked [42], r.gas⟩⟩

theorem small {i : Frame 8} {q : Request} {r : Reply} (ok : r.gas ≤ q.gas)
    (le : q.gas ≤ i.gas.val) : r.gas < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans ok le) i.gas.isLt

theorem caller_correct :
    Correct (starknet 8) same Outcome.Settled single caller.machine caller.tree () := by
  refine Single.correct (fun i r ok => ?_) (fun i r ok => ?_) <;> obtain ⟨g, answer⟩ := r <;>
    obtain ⟨gas, body⟩ := ok
  · refine ⟨small (i := i) gas (Nat.sub_le _ _), ?_⟩
    cases answer with
    | done d =>
      simp only [Single.asks, caller, shape, decode_request] at body
      obtain ⟨d, rfl, short⟩ := body
      exact short
    | failed e => exact body
    | garbled => exact body.elim
  · cases answer <;> first | exact body.elim | trivial

theorem callee_correct :
    Correct (starknet 8) same Outcome.Settled single callee.machine callee.tree () := by
  refine Single.correct (fun i r ok => ?_) (fun _ _ _ => trivial)
  obtain ⟨g, answer⟩ := r
  obtain ⟨gas, body⟩ := ok
  refine ⟨small (i := i) gas (Nat.sub_le _ _), ?_⟩
  cases answer with
  | done d =>
    simp only [Single.asks, callee, shape, decode_request] at body
    subst body
    trivial
  | failed e => exact body
  | garbled => exact body.elim

/-- Class 1 is the callee, and every other class is the caller. -/
def pair (callee' : Bool) : Single := if callee' then callee else caller

/-- The contract of a frame. -/
def who (i : Frame 8) : Bool := i.cls = 1

theorem each (j : Bool) : Correct (starknet 8) same Outcome.Settled single (pair j).machine
    (pair j).tree () := by
  cases j
  · exact caller_correct
  · exact callee_correct

theorem totals : same (Controls.frame 0) (Tally.counts Unit).zero (Tally.counts Unit).zero ∧
    ∀ {a b c d}, same (Controls.frame 0) a c → same (Controls.frame 0) b d →
      same (Controls.frame 0) ((Tally.counts Unit).add a b) ((Tally.counts Unit).add c d) :=
  within_total fun _ => .exact

/-- **The premises of `linked` can be met.** -/
theorem demo : Linked (host 8 Controls.net) (.counts Unit) (same (Controls.frame 0))
    Outcome.Settled who (fun i => i) (fun _ => single) (fun j => (pair j).machine)
    (fun j => (pair j).tree) (fun _ => ()) :=
  linked (by decide) (Controls.frame 0) each (fun h => h) totals.1 totals.2

/-- The weaker claim links as well. Here all frames are covered. -/
theorem demo_sound : LinkedSound (host 8 Controls.net) (.counts Unit) (same (Controls.frame 0))
    Outcome.Settled who (fun i => i) (fun _ => single) (fun j => (pair j).machine)
    (fun _ _ => True) (fun j => (pair j).tree) (fun _ => ()) :=
  linked_sound (by decide) (fun j => (each j).soundOnly) (fun h => h) totals.1 totals.2

/-! ## What every accepted run shows -/

/-- Both sources, as code for the evaluator. -/
def sources : Code 8 := fun i => (pair (who i)).tree i

section
unseal text

theorem computed : exec Controls.net sources 100001 (Controls.outer 100000) Controls.world =
    some (⟨.returned [0, 42, text "ENTRYPOINT_FAILED"], 24000⟩, Controls.world) := by
  decide +kernel

end

/-- **Every accepted linked run**, whatever the provers of both frames do, returns the caught panic
with 24000 units of gas left and leaves the world unchanged. Such a run exists. -/
theorem certain :
    let shows := shown who (fun i => i) (fun j => (pair j).machine) (fun _ => ())
      (allowed who (fun i => i) (fun j => (pair j).machine) fun _ => ())
    (∃ o w k, Runs (host 8 Controls.net) (.counts Unit) shows (Controls.outer 100000)
      Controls.world o w k) ∧
    ∀ {o w k}, Runs (host 8 Controls.net) (.counts Unit) shows (Controls.outer 100000)
      Controls.world o w k →
        report o w = .ended ⟨.returned [0, 42, text "ENTRYPOINT_FAILED"], 24000⟩ Controls.world := by
  refine ⟨demo.run _ _, fun run => ?_⟩
  obtain ⟨-, _, run, -⟩ := demo.sound run
  obtain ⟨_, run, -⟩ := Runs.map (T' := .unit) (tot := fun _ _ => True) (ok := fun _ _ => True)
    (g := frames sources) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => ⟨(), h.1, trivial⟩) trivial (fun _ _ => trivial) run
  obtain ⟨rfl, rfl⟩ := runs_unique (by decide) run (exec_sound computed)
  rfl

end HairyCairoSpec.Starknet.LinkControls
