import HairyCairoSpec.Starknet.Exec
import HairyCairoSpec.Starknet.Laws

/-!
# The evaluator computes the linked runs

`exec_sound` and `exec_complete` relate `exec` to `Runs` of chapter 19, so what the differential test
observes is what the linking theorem speaks about. `runs_unique` follows: contracts given as trees
have one outcome and one final world.
-/

namespace HairyCairoSpec.Starknet

open HairyCairoSpec.EndToEnd

variable {cap : Nat} {n : Net} {code : Code cap}

/-- The behaviours of the code, as frames of a linked system without costs. -/
def frames (code : Code cap) : Frames (Frame cap) Request Reply Outcome Unit :=
  fun i t o _ => (code i).takes t o

theorem play_sound {call : Frame cap → World → Option (Outcome × World)}
    (good : ∀ j v o v', call j v = some (o, v') →
      Runs (host cap n) .unit (frames code) j v o v' ()) {i : Frame cap}
    (p : Tree Request Reply Outcome) : ∀ {w t o w'}, play n call i p w = some (t, o, w') →
      p.takes t o ∧ Play (host cap n) .unit (frames code) i w t w' () := by
  induction p with
  | done =>
    intro w t o w' h
    cases h
    exact ⟨rfl, .nil⟩
  | stuck =>
    intro w t o w' h
    cases h
  | ask q k ih =>
    intro w t o w' h
    simp only [play] at h
    cases s : step n i w q with
    | answer r v =>
      simp only [s, Option.map_eq_some_iff] at h
      obtain ⟨⟨u, z, y⟩, h, eq⟩ := h
      cases eq
      obtain ⟨a, b⟩ := ih _ h
      have srv : (host cap n).serve i w q = (r, v) := by simp [host, s]
      have c : (host cap n).child i w q = none := by simp [host, s]
      have := Play.serve (T := .unit) (beh := frames code) c (by rw [srv]; exact b)
      rw [srv] at this
      exact ⟨⟨rfl, a⟩, this⟩
    | enter j v =>
      simp only [s, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨o₁, v₁⟩, run, ⟨u, z, y⟩, h, eq⟩ := h
      cases eq
      obtain ⟨a, b⟩ := ih _ h
      exact ⟨⟨rfl, a⟩, Play.call (T := .unit) (host_child.mpr s) (good _ _ _ _ run) b⟩

/-- **What the evaluator computes is a linked run.** -/
theorem exec_sound : ∀ {d : Nat} {i : Frame cap} {w w' : World} {o : Outcome},
    exec n code d i w = some (o, w') → Runs (host cap n) .unit (frames code) i w o w' ()
  | 0, _, _, _, _, h => by cases h
  | d + 1, i, w, w', o, h => by
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨⟨t, z, y⟩, h, eq⟩ := h
    cases eq
    obtain ⟨a, b⟩ := play_sound (fun _ _ _ _ => exec_sound) _ h
    exact Runs.run (T := .unit) (k := ()) (n := ()) a b

mutual

/-- **Every linked run is found**, once the bound exceeds the gas of the frame. -/
theorem exec_complete (two : 2 ≤ cap) {i : Frame cap} {w w' : World} {o : Outcome} {k : Unit} :
    Runs (host cap n) .unit (frames code) i w o w' k → ∀ d, i.gas.val < d →
      exec n code d i w = some (o, w')
  | .run b p, d, lt => by
    cases d with
    | zero => cases lt
    | succ d => simp only [exec, play_complete two p d (by omega) _ b, Option.map_some]

/-- The same for the rest of a frame. -/
theorem play_complete (two : 2 ≤ cap) {i : Frame cap} {w w' : World} {t : Trace Request Reply}
    {k : Unit} : Play (host cap n) .unit (frames code) i w t w' k → ∀ d, i.gas.val ≤ d →
      ∀ p : Tree Request Reply Outcome, ∀ {o}, p.takes t o →
        play n (exec n code d) i p w = some (t, o, w')
  | .nil, d, le, p, o, h => by
    cases p with
    | done => cases h; rfl
    | stuck => cases h
    | ask => cases h
  | .serve (q := q) c r, d, le, p, o, h => by
    cases p with
    | done => cases h
    | stuck => cases h
    | ask q' k' =>
      obtain ⟨rfl, h⟩ := h
      cases s : step n i w q with
      | enter j v => rw [host_child.mpr s] at c; cases c
      | answer x v =>
        have srv : (host cap n).serve i w q = (x, v) := by simp [host, s]
        rw [srv] at r
        have := play_complete two r d le _ h
        simp only [srv] at this ⊢
        simp only [play, s, this, Option.map_some]
  | .call (q := q) c r p', d, le, p, o, h => by
    cases p with
    | done => cases h
    | stuck => cases h
    | ask q' k' =>
      obtain ⟨rfl, h⟩ := h
      have s := host_child.mp c
      have small := nesting two c
      simp only [play, s, exec_complete two r d (by omega), Option.bind_some,
        play_complete two p' d le _ h, Option.map_some]

end

/-- Outcome and final world of a system of trees are unique. -/
theorem runs_unique (two : 2 ≤ cap) {i : Frame cap} {w u v : World} {o p : Outcome} {k l : Unit}
    (h : Runs (host cap n) .unit (frames code) i w o u k)
    (g : Runs (host cap n) .unit (frames code) i w p v l) : o = p ∧ u = v := by
  have := (exec_complete two h _ (Nat.lt_succ_self _)).symm.trans
    (exec_complete two g _ (Nat.lt_succ_self _))
  cases this
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Starknet
