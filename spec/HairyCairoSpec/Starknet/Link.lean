import HairyCairoSpec.Starknet.Laws
import HairyCairoSpec.Target.EndToEnd

/-!
# Certified classes behind the Starknet host

`linked` and `linked_sound` apply the linking theorem of chapter 19 to this host. The only premise
about contracts is the claim of each class. `SoundOnly.link` is the linking theorem for the weaker
claim of chapter 21, which says nothing about the existence of runs.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Target

variable {I Q R O K W J : Type} {P P' X L : J → Type}

/-- Accepted runs of frames in `dom`. The restriction covers **every** frame of a linked run, not
only the first one: no claim is made about a run that enters a frame outside `dom`. -/
def covered (cls : I → J) (arg : (i : I) → X (cls i)) (dom : (j : J) → X j → Prop)
    (m : (j : J) → Platform (P j) (X j) Q R O K (L j)) (b : (j : J) → P j) : Frames I Q R O K :=
  fun i t o k => dom (cls i) (arg i) ∧ shown cls arg m b (allowed cls arg m b) i t o k

/-- **The linked claim without existence.** Whatever the provers of all frames do, a run whose
frames are all in `dom` has the outcome, the final world and an allowed cost of a source run. It
does not say that such a run exists. -/
structure LinkedSound (H : Host I Q R O W) (T : Tally K) (tot : K → K → Prop) (fine : O → Prop)
    (cls : I → J) (arg : (i : I) → X (cls i)) {s : (j : J) → Component (P j) (X j) Q R O}
    (src : (j : J) → Meter (s j) K) (m : (j : J) → Platform (P' j) (X j) Q R O K (L j))
    (dom : (j : J) → X j → Prop) (a : (j : J) → P j) (b : (j : J) → P' j) : Prop where
  /-- Sources and artifacts are legal. -/
  legal : ∀ j, (s j).admissible (a j) ∧ (m j).admissible (b j)
  /-- Every accepted run is a source run. -/
  sound : ∀ {i w o w' k}, Runs H T (covered cls arg dom m b) i w o w' k →
    fine o ∧ ∃ n, Runs H T (costs cls arg src a) i w o w' n ∧ tot k n

/-- **Linking for `SoundOnly`.** Compared with `Correct.link` there is no premise about nesting,
because nothing is claimed about the existence of runs. -/
theorem _root_.HairyCairoSpec.Target.SoundOnly.link {H : Host I Q R O W} {T : Tally K}
    {tot : K → K → Prop} {fine : O → Prop} {cls : I → J} {arg : (i : I) → X (cls i)}
    {A : (j : J) → Interface (X j) Q R} {rel : (j : J) → X j → K → K → Prop}
    {s : (j : J) → Component (P j) (X j) Q R O} {src : (j : J) → Meter (s j) K}
    {m : (j : J) → Platform (P' j) (X j) Q R O K (L j)} {dom : (j : J) → X j → Prop}
    {a : (j : J) → P j} {b : (j : J) → P' j}
    (each : ∀ j, SoundOnly (A j) (rel j) fine (src j) (m j) (dom j) (a j) (b j))
    (closed : Closed (route A cls arg) H T (costs cls arg src a))
    (le : ∀ {j i k n}, rel j i k n → tot k n) (zero : tot T.zero T.zero)
    (add : ∀ {a b c d}, tot a c → tot b d → tot (T.add a b) (T.add c d)) :
    LinkedSound H T tot fine cls arg src m dom a b := by
  have own : ∀ i t o k, (route A cls arg).Conforms i [] t → covered cls arg dom m b i t o k →
      ∃ n, costs cls arg src a i t o n ∧ tot k n := by
    intro i t o k c ⟨d, l, _, fits, run⟩
    obtain ⟨-, n, x, y⟩ := (each _).sound d (route_conforms.mp c) fits run
    exact ⟨n, x, le y⟩
  refine ⟨fun j => ⟨(each j).real.1, (each j).real.2.1⟩, fun {i w o w' k} run => ?_⟩
  refine ⟨?_, Runs.map (fun _ _ _ _ _ _ _ => closed _ _ _ _ _) own zero add run⟩
  cases run with
  | run beh play =>
    obtain ⟨d, _, _, fits, shows⟩ := beh
    obtain ⟨_, q, _⟩ := Play.map (fun _ _ _ _ _ _ _ => closed _ _ _ _ _) own zero add play
    exact ((each _).sound d (route_conforms.mp (closed _ _ _ _ _ q)) fits shows).1

end HairyCairoSpec.EndToEnd

namespace HairyCairoSpec.Starknet

open HairyCairoSpec.EndToEnd HairyCairoSpec.Target

variable {cap : Nat} {n : Net} {K J : Type} {T : Tally K} {tot : K → K → Prop} {P P' L : J → Type}
  {cls : Frame cap → J} {s : (j : J) → Component (P j) (Frame cap) Request Reply Outcome}
  {src : (j : J) → Meter (s j) K}
  {m : (j : J) → Platform (P' j) (Frame cap) Request Reply Outcome K (L j)}
  {a : (j : J) → P j} {b : (j : J) → P' j} {rel : J → Frame cap → K → K → Prop}

/-- All classes have the same interface, and `Closed` holds for whatever they do. -/
theorem closed_route (two : 2 ≤ cap) (f : Frames (Frame cap) Request Reply Outcome K) :
    Closed (route (fun _ => starknet cap) cls fun i => i) (host cap n) T f :=
  fun i w t w' k p => route_conforms.mpr (closed two T f i w t w' k p)

/-- **Certified classes behind the Starknet host.** The claim of each class is the only premise
about contracts. `le`, `zero` and `add` are about the cost relation. -/
theorem linked (two : 2 ≤ cap) (one : Frame cap)
    (each : ∀ j, Correct (starknet cap) (rel j) Outcome.Settled (src j) (m j) (a j) (b j))
    (le : ∀ {j i k l}, rel j i k l → tot k l) (zero : tot T.zero T.zero)
    (add : ∀ {a b c d}, tot a c → tot b d → tot (T.add a b) (T.add c d)) :
    Linked (host cap n) T tot Outcome.Settled cls (fun i => i) src m a b :=
  Correct.link (X := fun _ => Frame cap) (A := fun _ => starknet cap) (rel := rel)
    (lt := fun j i => j.gas.val < i.gas.val) ⟨one, {}⟩ each (closed_route two _)
    (InvImage.wf (fun i : Frame cap => i.gas.val) Nat.lt_wfRel.wf) (fun h => nesting two h)
    le zero add

/-- The same for classes with the weaker claim, on runs whose frames are all in `dom`. -/
theorem linked_sound (two : 2 ≤ cap) {dom : J → Frame cap → Prop}
    (each : ∀ j, SoundOnly (starknet cap) (rel j) Outcome.Settled (src j) (m j) (dom j) (a j) (b j))
    (le : ∀ {j i k l}, rel j i k l → tot k l) (zero : tot T.zero T.zero)
    (add : ∀ {a b c d}, tot a c → tot b d → tot (T.add a b) (T.add c d)) :
    LinkedSound (host cap n) T tot Outcome.Settled cls (fun i => i) src m dom a b :=
  SoundOnly.link (X := fun _ => Frame cap) (A := fun _ => starknet cap) (rel := rel) each
    (closed_route two _) le zero add

end HairyCairoSpec.Starknet
