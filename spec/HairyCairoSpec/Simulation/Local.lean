import HairyCairoSpec.Simulation.Transfer
import HairyCairoSpec.Simulation.Witness

/-! # Local obligations at a program point

A `Meaning` says which pairs of states belong to a node. `Local` is the obligation at one node. It
speaks about one block of driver moves and never about the rest of the run, about the depth of
the call stack or about termination of the program. `Local.matches` and `Local.settle` assemble
the obligations of an accepted witness into the two facts that a whole pass needs.

Loops are cycles of the graph. Recursion is a cycle through a call edge. Neither needs a rule of
its own.
-/

namespace HairyCairoSpec.Simulation

/-- A suspended activation: the node at which it resumes and its facts at that point. -/
structure Frame (C : Type) where
  /-- The resume node. -/
  node : Nat
  /-- What the caller knows. -/
  ctx : C

/-- Facts about all suspended activations. Only neighbours are related, so the depth never
matters. -/
def Chain {C : Type} (base : C → Prop) (link : Frame C → C → Prop) : C → List (Frame C) → Prop
  | c, [] => base c
  | c, f :: fs => link f c ∧ Chain base link f.ctx fs

/-- The effect of an edge on the stack. The facts about the frame below must be kept by a jump
and by the caller across a call. -/
inductive Move {C : Type} (base : C → Prop) (link : Frame C → C → Prop) :
    Control → C → List (Frame C) → Nat → C → List (Frame C) → Prop
  /-- Same activation, new facts. -/
  | jump {c c' fs k} : (∀ f, link f c → link f c') → (base c → base c') →
      Move base link (.jump k) c fs k c' fs
  /-- Suspend with facts `c₁` and enter with facts `c'`. -/
  | call {c c₁ c' fs k r} : (∀ f, link f c → link f c₁) → (base c → base c₁) → link ⟨r, c₁⟩ c' →
      Move base link (.call k r) c fs k c' (⟨r, c₁⟩ :: fs)
  /-- Resume the activation below. -/
  | ret {c f fs} : Move base link .ret c (f :: fs) f.node f.ctx fs

theorem Move.chain {C : Type} {base : C → Prop} {link : Frame C → C → Prop} {o c fs k c' fs'}
    (h : Move base link o c fs k c' fs') (ch : Chain base link c fs) : Chain base link c' fs' := by
  cases h with
  | jump g b => cases fs with
    | nil => exact b ch
    | cons f fs => exact ⟨g f ch.1, ch.2⟩
  | call g b l => cases fs with
    | nil => exact ⟨l, b ch⟩
    | cons f fs => exact ⟨l, g f ch.1, ch.2⟩
  | ret => exact ch.2

namespace Lts

variable {S E R : Type} (m : Lts S E R)

/-- A run whose states before the last all satisfy `inside`. -/
inductive Within (inside : S → Prop) : Nat → S → List E → S → Prop
  /-- No move. -/
  | refl (s : S) : Within inside 0 s [] s
  /-- One move from a state inside, then a run. -/
  | cons {n s e t es u} : inside s → m.step s e t → Within inside n t es u →
      Within inside (n + 1) s (e ++ es) u

variable {m}

theorem Within.snoc {inside : S → Prop} {n s es t e u} (h : m.Within inside n s es t)
    (ht : inside t) (a : m.step t e u) : m.Within inside (n + 1) s (es ++ e) u := by
  induction h with
  | refl => simpa using Within.cons ht a (.refl u)
  | cons hs b _ ih => rw [List.append_assoc]; exact .cons hs b (ih ht a)

/-- A run either stays inside or has a first state outside. -/
theorem cut (inside : S → Prop) {n s es t} (h : m.Steps n s es t) :
    (m.Within inside n s es t ∧ inside t) ∨
    ∃ i j u xs ys, i + j = n ∧ es = xs ++ ys ∧ m.Within inside i s xs u ∧ ¬ inside u ∧
      m.Steps j u ys t := by
  induction h with
  | refl s =>
    by_cases a : inside s
    · exact .inl ⟨.refl s, a⟩
    · exact .inr ⟨0, 0, s, [], [], rfl, rfl, .refl s, a, .refl s⟩
  | @cons n s e t es u st p ih =>
    by_cases a : inside s
    · rcases ih with ⟨w, b⟩ | ⟨i, j, v, xs, ys, hn, he, w, b, q⟩
      · exact .inl ⟨.cons a st w, b⟩
      · exact .inr ⟨i + 1, j, v, e ++ xs, ys, by omega, by simp [he], .cons a st w, b, q⟩
    · exact .inr ⟨0, n + 1, s, [], _, by omega, rfl, .refl s, a, .cons st p⟩

end Lts

variable {X Y E R A : Type}

/-- What the nodes mean for one invocation and one choice on each side. `driver` states come
first. -/
structure Meaning (X Y : Type) where
  /-- Facts about one activation. -/
  Ctx : Type
  /-- The outermost activation. -/
  base : Ctx → Prop
  /-- A suspended activation and the one directly above it. -/
  link : Frame Ctx → Ctx → Prop
  /-- Related states at a node. The stack is given so that a language with a stack in its state can
  equate the two. -/
  rel : Nat → Ctx → List (Frame Ctx) → X → Y → Prop

namespace Meaning

variable (m : Meaning X Y)

/-- The relation maintained along a run. Resume nodes exist and the frames are linked. -/
def Related (w : Witness A) (k : Nat) (x : X) (y : Y) : Prop :=
  k < w.nodes.size ∧ ∃ c fs, (∀ f ∈ fs, f.node < w.nodes.size) ∧ Chain m.base m.link c fs ∧
    m.rel k c fs x y

/-- The relation at the start of an invocation. -/
def Starts (w : Witness A) (x : X) (y : Y) : Prop :=
  ∃ k ∈ w.entries, ∃ c, m.base c ∧ m.rel k c [] x y

/-- The follower answers a block with events `es` along a listed edge. A claim that the follower
moves has to be true. If the driver stood still, the edge may not claim that it moved. -/
def Arrives (follower : Lts Y E R) (d : Side) (n : Node A) (c : m.Ctx) (fs : List (Frame m.Ctx))
    (y : Y) (moved : Bool) (es : List E) (x' : X) : Prop :=
  ∃ e ∈ n.edges, (moved = true ∨ e.moves d = false) ∧
    ∃ j y' k' c' fs', follower.Steps j y es y' ∧ (e.moves d.other = true → 0 < j) ∧
      Move m.base m.link e.control c fs k' c' fs' ∧ m.rel k' c' fs' x' y'

/-- The follower finishes with the same outcome and events `es`. -/
def Ends (_ : Meaning X Y) (follower : Lts Y E R) (y : Y) (es : List E) (r : R) : Prop :=
  ∃ j y', follower.Steps j y es y' ∧ follower.final y' r

/-- The obligation at one node for one pair of states. `Honest` marks what is needed only when
both choices are honest. -/
inductive Local (driver : Lts X E R) (follower : Lts Y E R) (d : Side) (Honest : Prop)
    (n : Node A) (c : m.Ctx) (fs : List (Frame m.Ctx)) (x : X) (y : Y) : Prop
  /-- The driver stands still. -/
  | stutter : m.Arrives follower d n c fs y false [] x → Local driver follower d Honest n c fs x y
  /-- The driver finishes, or moves until it leaves the interior of the block. The interior is
  chosen for this pair of states. A run that never leaves it is one that `Honest` must exclude. An
  outcome may be reached at any depth of the call stack. -/
  | block (inside : X → Prop) :
      (∀ r, driver.final x r → m.Ends follower y [] r) →
      (∀ e x₁ i es x', driver.step x e x₁ → driver.Within inside i x₁ es x' →
        (inside x' → ∀ r, driver.final x' r → m.Ends follower y (e ++ es) r) ∧
        (¬ inside x' → m.Arrives follower d n c fs y true (e ++ es) x')) →
      (Honest → ¬ driver.Stuck x ∧ ∃ bound, ∀ e x₁ i es x', driver.step x e x₁ →
        driver.Within inside i x₁ es x' →
        i ≤ bound ∧ (inside x' → ¬ driver.Stuck x')) →
      Local driver follower d Honest n c fs x y

variable {m} {driver : Lts X E R} {follower : Lts Y E R} {d : Side} {Honest : Prop}
  {w : Witness A} {guard : Y → Prop}

/-- An answered block reaches a related pair. A side that stood still has a smaller rank. -/
theorem Arrives.next (ok : w.faults = []) {k n c fs y moved es x'} (hn : w.nodes[k]? = some n)
    (frames : ∀ f ∈ fs, f.node < w.nodes.size) (ch : Chain m.base m.link c fs)
    (h : m.Arrives follower d n c fs y moved es x') :
    ∃ j k' y', follower.Steps j y es y' ∧ m.Related w k' x' y' ∧
      (moved = true ∨ w.rank d k' < w.rank d k) ∧
      (0 < j ∨ w.rank d.other k' < w.rank d.other k) := by
  obtain ⟨e, he, still, j, y', k', c', fs', p, moves, mv, r⟩ := h
  obtain ⟨closed, ranks⟩ := Witness.checked ok hn he
  generalize e.control = o at closed ranks mv
  have lower : ∀ s, e.moves s = true ∨ w.rank s k' < w.rank s k := by
    intro s
    rw [Witness.rank_of hn s]
    refine (ranks s).imp id fun low => ?_
    cases mv
    · exact low
    · exact low
    · exact low.elim
  refine ⟨j, k', y', p, ⟨?_, c', fs', ?_, mv.chain ch, r⟩, ?_, (lower d.other).imp moves id⟩
  · cases mv
    · exact closed
    · exact closed.1
    · exact frames _ (List.mem_cons_self ..)
  · cases mv
    · exact frames
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact closed.2
      · exact frames f hf
    · exact fun f hf => frames f (List.mem_cons_of_mem _ hf)
  · rcases still with a | a
    · exact .inl a
    · exact (lower d).imp (fun b => by rw [a] at b; cases b) id

/-- A block of one driver move. -/
theorem Local.single {n : Node A} {c fs x y}
    (stop : ∀ r, driver.final x r → m.Ends follower y [] r)
    (next : ∀ e x', driver.step x e x' → m.Arrives follower d n c fs y true e x')
    (live : Honest → ¬ driver.Stuck x) : m.Local driver follower d Honest n c fs x y := by
  refine .block (fun _ => False) stop (fun e x₁ i es x' a p => ⟨False.elim, fun _ => ?_⟩)
    fun h => ⟨live h, 0, fun e x₁ i es x' a p => ⟨?_, False.elim⟩⟩
  · cases p with
    | refl => simpa using next _ _ a
    | cons h => exact h.elim
  · cases p with
    | refl => exact Nat.le_refl _
    | cons h => exact h.elim

/-- The obligations of all nodes, for states where the follower satisfies `guard`. -/
def AllLocal (m : Meaning X Y) (driver : Lts X E R) (follower : Lts Y E R) (d : Side)
    (Honest : Prop) (w : Witness A) (guard : Y → Prop) : Prop :=
  ∀ k n c fs x y, w.nodes[k]? = some n → Chain m.base m.link c fs → m.rel k c fs x y → guard y →
    m.Local driver follower d Honest n c fs x y

/-- **Local obligations give a measured matching** in either direction. -/
theorem AllLocal.matches (ok : w.faults = [])
    (keep : ∀ {j y es y'}, guard y → follower.Steps j y es y' → guard y')
    (loc : m.AllLocal driver follower d Honest w guard) :
    Matches driver follower (fun k x y => m.Related w k x y ∧ guard y)
      (fun k' k => w.rank d k' < w.rank d k) := by
  rintro k x y n ⟨tr, r⟩ ⟨⟨hk, c, fs, frames, ch, rel⟩, g⟩ ⟨u, run, f⟩
  have hn : w.nodes[k]? = some w.nodes[k] := Array.getElem?_eq_getElem hk
  cases loc k _ c fs x y hn ch rel g with
  | stutter h =>
    obtain ⟨j, k', y', p, rel', small, _⟩ := h.next ok hn frames ch
    exact .inr ⟨[], tr, j, n, k', x, y', rfl, p, ⟨rel', keep g p⟩, ⟨u, run, f⟩,
      .inr ⟨rfl, small.resolve_left (by simp)⟩⟩
  | block inside stop next _ =>
    cases run with
    | refl => obtain ⟨j, y', q, h⟩ := stop r f; exact .inl ⟨j, y', q, h⟩
    | @cons n _ e t es _ a run =>
      rcases Lts.cut inside run with ⟨p, b⟩ | ⟨i, l, v, xs, ys, hl, rfl, p, b, rest⟩
      · obtain ⟨j, y', q, h⟩ := (next _ _ _ _ _ a p).1 b r f
        exact .inl ⟨j, y', q, h⟩
      · obtain ⟨j, k', y', q, rel', _⟩ := ((next _ _ _ _ _ a p).2 b).next ok hn frames ch
        exact .inr ⟨e ++ xs, ys, j, l, k', v, y', by simp, q, ⟨rel', keep g q⟩, ⟨u, rest, f⟩,
          .inl (by omega)⟩

/-- Termination in terms of blocks of moves. -/
theorem _root_.HairyCairoSpec.Simulation.Lts.Terminates.blocks {s : Y}
    (h : follower.Terminates s) :
    Acc (fun t s => ∃ n es, 0 < n ∧ follower.Steps n s es t) s := by
  induction h with
  | intro y _ ih =>
    refine .intro _ ?_
    rintro z ⟨n, es, pos, p⟩
    cases p with
    | refl => cases pos
    | cons a p =>
      have at_t := ih _ ⟨_, a⟩
      cases p with
      | refl => exact at_t
      | cons a' p => exact at_t.inv ⟨_, _, Nat.succ_pos _, .cons a' p⟩

/-- **Local obligations give safety and termination of the driver** for honest choices. The rank
of the follower excludes a cycle in which only the driver moves. -/
theorem AllLocal.settle (ok : w.faults = [])
    (keep : ∀ {j y es y'}, guard y → follower.Steps j y es y' → guard y')
    (loc : m.AllLocal driver follower d Honest w guard) (honest : Honest) {k x y}
    (rel : m.Related w k x y) (g : guard y) (fin : follower.Terminates y) :
    driver.Safe x ∧ driver.Terminates x := by
  replace fin := fin.blocks
  induction fin generalizing k x with
  | intro y _ outer =>
  induction k using (w.rank_wf d.other).induction generalizing x with
  | h k inner =>
  obtain ⟨hk, c, fs, frames, ch, rel⟩ := rel
  have hn : w.nodes[k]? = some w.nodes[k] := Array.getElem?_eq_getElem hk
  have arrive : ∀ {moved es x'}, m.Arrives follower d w.nodes[k] c fs y moved es x' →
      driver.Safe x' ∧ driver.Terminates x' := by
    intro moved es x' h
    obtain ⟨j, k', y', p, rel', _, dec⟩ := h.next ok hn frames ch
    by_cases pos : 0 < j
    · exact outer y' ⟨_, _, pos, p⟩ rel' (keep g p)
    · obtain rfl : j = 0 := by omega
      cases p
      exact inner k' (dec.resolve_left pos) rel'
  cases loc k _ c fs x y hn ch rel g with
  | stutter h => exact arrive h
  | block inside _ next live =>
    obtain ⟨go, bound, held⟩ := live honest
    refine Lts.settle_of_next go fun e x₁ a => ?_
    suffices ∀ left i es x', i + left = bound → driver.Within inside i x₁ es x' →
        driver.Safe x' ∧ driver.Terminates x' from
      this bound 0 [] x₁ (by omega) (.refl _)
    intro left
    induction left with
    | zero =>
      intro i es x' hi p
      by_cases b : inside x'
      · refine Lts.settle_of_next ((held _ _ _ _ _ a p).2 b) fun e' t a' => ?_
        have := (held _ _ _ _ _ a (p.snoc b a')).1
        omega
      · exact arrive ((next _ _ _ _ _ a p).2 b)
    | succ left ih =>
      intro i es x' hi p
      by_cases b : inside x'
      · exact Lts.settle_of_next ((held _ _ _ _ _ a p).2 b) fun e' t a' =>
          ih (i + 1) _ _ (by omega) (p.snoc b a')
      · exact arrive ((next _ _ _ _ _ a p).2 b)

end Meaning

end HairyCairoSpec.Simulation
