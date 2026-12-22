import HairyCairoSpec.EndToEnd.Observation
import HairyCairoSpec.EndToEnd.Statement

/-!
# Linking contracts

Each contract is proved once, against its own interface. This module puts proved contracts
behind one closed host that answers a call by running the called contract. If every reply that
arises in this way meets the caller's interface (`Closed`) and calls cannot nest for ever, the
claims about the single contracts give one claim about the whole system: `Correct.link` in the
form a deployer reads, `link_preserves` in the form that composes with other passes.

The host is a definition to review, not a consequence. Each frame is an accepted run of its own.
See docs/spec/19-end-to-end.md, section 19.8.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Source

variable {I Q R O K K' W : Type}

/-! ## The closed host -/

/-- A host that owns the world and resolves calls. `I` names a frame: contract, entry point,
arguments, budget and depth. `W` holds everything that outlives a frame, such as storage and the
table of deployed classes, so deployment is an ordinary change of state. -/
structure Host (I Q R O W : Type) where
  /-- The frame started by a request, or `none` if the host answers by itself. -/
  child : I → W → Q → Option I
  /-- The host's own answer, with the new world. -/
  serve : I → W → Q → R × W
  /-- What the caller is told about a finished callee. -/
  reply : I → Q → O → R
  /-- The world after a frame, from the world at its entry, the world at its end and its outcome.
  A failed frame must return the first of the two. -/
  commit : I → W → W → O → W

/-- How the costs of frames add up. -/
structure Tally (K : Type) where
  /-- Nothing used. -/
  zero : K
  /-- Two parts together. -/
  add : K → K → K

/-- Costs that are not looked at. -/
def Tally.unit : Tally Unit := ⟨(), fun _ _ => ()⟩

/-- Counter by counter. -/
def Tally.counts (C : Type) : Tally (Usage C) := ⟨fun _ => 0, fun u v c => u c + v c⟩

/-- What the code of each frame can show, and at which cost. -/
abbrev Frames (I Q R O K : Type) := I → Trace Q R → O → K → Prop

mutual
/-- `Runs H T beh i w o w' k`: frame `i` starts in world `w`, ends with `o` and leaves world `w'`.
It and all frames below it cost `k`. -/
inductive Runs (H : Host I Q R O W) (T : Tally K) (beh : Frames I Q R O K) :
    I → W → O → W → K → Prop where
  /-- One behaviour of the frame's own code, with the replies this host really gives. -/
  | run {i w t o w' k n} : beh i t o k → Play H T beh i w t w' n →
      Runs H T beh i w o (H.commit i w w' o) (T.add k n)

/-- `Play H T beh i w t w' n`: starting from `w` the host answers the requests of `t` with the
replies of `t`, and the world becomes `w'`. The called frames cost `n`. -/
inductive Play (H : Host I Q R O W) (T : Tally K) (beh : Frames I Q R O K) :
    I → W → Trace Q R → W → K → Prop where
  /-- No request. -/
  | nil {i w} : Play H T beh i w [] w T.zero
  /-- The host answers. -/
  | serve {i w q t w' n} : H.child i w q = none → Play H T beh i (H.serve i w q).2 t w' n →
      Play H T beh i w (⟨q, (H.serve i w q).1⟩ :: t) w' n
  /-- Another contract answers. Its frame sees the caller's writes, and the caller goes on in the
  world it leaves, so re-entrant calls are included. -/
  | call {i j w q o v t w' k n} : H.child i w q = some j → Runs H T beh j w o v k →
      Play H T beh i v t w' n → Play H T beh i w (⟨q, H.reply i q o⟩ :: t) w' (T.add k n)
end

variable {H : Host I Q R O W} {T : Tally K} {T' : Tally K'} {f : Frames I Q R O K}
  {g : Frames I Q R O K'} {ok : I → Trace Q R → Prop} {tot : K → K' → Prop}

mutual
/-- Replace the code of every frame. Only traces that this host can produce matter, and they may be
judged from either side. -/
theorem Runs.map (known : ∀ i w t w' n n', Play H T f i w t w' n → Play H T' g i w t w' n' → ok i t)
    (own : ∀ i t o k, ok i t → f i t o k → ∃ j, g i t o j ∧ tot k j) (zero : tot T.zero T'.zero)
    (add : ∀ {a b c d}, tot a c → tot b d → tot (T.add a b) (T'.add c d)) {i : I} {w w' : W} {o : O}
    {k : K} : Runs H T f i w o w' k → ∃ j, Runs H T' g i w o w' j ∧ tot k j
  | .run b p => by
    obtain ⟨n, q, y⟩ := Play.map known own zero add p
    obtain ⟨j, c, x⟩ := own _ _ _ _ (known _ _ _ _ _ _ p q) b
    exact ⟨_, .run c q, add x y⟩

/-- The same for the answers a frame receives. Frames further down are replaced first. -/
theorem Play.map (known : ∀ i w t w' n n', Play H T f i w t w' n → Play H T' g i w t w' n' → ok i t)
    (own : ∀ i t o k, ok i t → f i t o k → ∃ j, g i t o j ∧ tot k j) (zero : tot T.zero T'.zero)
    (add : ∀ {a b c d}, tot a c → tot b d → tot (T.add a b) (T'.add c d)) {i : I} {w w' : W}
    {t : Trace Q R} {k : K} : Play H T f i w t w' k → ∃ j, Play H T' g i w t w' j ∧ tot k j
  | .nil => ⟨_, .nil, zero⟩
  | .serve c p => by
    obtain ⟨n, q, y⟩ := Play.map known own zero add p
    exact ⟨n, .serve c q, y⟩
  | .call c r p => by
    obtain ⟨j, r', x⟩ := Runs.map known own zero add r
    obtain ⟨n, q, y⟩ := Play.map known own zero add p
    exact ⟨_, .call c r' q, add x y⟩
end

/-- A failed frame leaves the world as it found it, whatever its callees did, if the host's
`commit` says so. -/
theorem Runs.rollback {i : I} {w w' : W} {o : O} {k : K} (h : Runs H T f i w o w' k)
    (law : ∀ v, H.commit i w v o = w) : w' = w := by
  cases h
  exact law _

/-! ## Discharging the interfaces -/

/-- Every reply that this host gives, with these contracts behind it, is one the caller may
assume. It ranges over all requests the caller could make, not only those it does make. An
interface may therefore promise nothing for a request that its contract never makes. -/
def Closed (A : I → Interface I Q R) (H : Host I Q R O W) (T : Tally K) (beh : Frames I Q R O K) :
    Prop := ∀ i w t w' n, Play H T beh i w t w' n → (A i).Conforms i [] t

/-- One more allowed exchange. -/
theorem Interface.Conforms.snoc {A : Interface I Q R} {i : I} {x : Event Q R} :
    ∀ {t h}, A.Conforms i h t → A.ok i (h ++ t) x.request x.response → A.Conforms i h (t ++ [x])
  | [], _, _, last => ⟨by simpa using last, trivial⟩
  | _ :: _, _, c, last => ⟨c.1, Conforms.snoc c.2 (by simpa using last)⟩

/-- What must be shown about the host and about each contract alone. `Inv i w₀ h w` relates the
entry world, the history and the present world of a frame. `G i w o w'` is what a finished frame
guarantees to its caller. -/
structure Contracts (A : I → Interface I Q R) (H : Host I Q R O W) (f : Frames I Q R O K)
    (Inv : I → W → Trace Q R → W → Prop) (G : I → W → O → W → Prop) : Prop where
  /-- A frame starts without history. -/
  start : ∀ i w, Inv i w [] w
  /-- The host's own answers are allowed. -/
  serve : ∀ {i w₀ h w q}, Inv i w₀ h w → H.child i w q = none →
    (A i).ok i h q (H.serve i w q).1 ∧ Inv i w₀ (h ++ [⟨q, (H.serve i w q).1⟩]) (H.serve i w q).2
  /-- A callee that keeps its guarantee gives an allowed answer. -/
  call : ∀ {i w₀ h w q j o v}, Inv i w₀ h w → H.child i w q = some j → G j w o v →
    (A i).ok i h q (H.reply i q o) ∧ Inv i w₀ (h ++ [⟨q, H.reply i q o⟩]) v
  /-- Under allowed answers a contract keeps its guarantee. -/
  frame : ∀ {i w t o w' k}, (A i).Conforms i [] t → f i t o k → Inv i w t w' →
    G i w o (H.commit i w w' o)

section

variable {A : I → Interface I Q R} {Inv : I → W → Trace Q R → W → Prop} {G : I → W → O → W → Prop}

mutual
/-- Every finished frame keeps its guarantee. -/
theorem Contracts.keeps (c : Contracts A H f Inv G) {i : I} {w w' : W} {o : O} {k : K} :
    Runs H T f i w o w' k → G i w o w'
  | .run b p =>
    have h := Contracts.conforms c p (h := []) trivial (c.start _ _)
    c.frame h.1 b h.2

/-- Every answered history is allowed, and the invariant holds after it. -/
theorem Contracts.conforms (c : Contracts A H f Inv G) {i : I} {w₀ w w' : W} {t h : Trace Q R}
    {n : K} : Play H T f i w t w' n → (A i).Conforms i [] h → Inv i w₀ h w →
      (A i).Conforms i [] (h ++ t) ∧ Inv i w₀ (h ++ t) w'
  | .nil, a, v => by simpa using And.intro a v
  | .serve free p, a, v => by
    have s := c.serve v free
    simpa using Contracts.conforms c p (a.snoc (by simpa using s.1)) s.2
  | .call to r p, a, v => by
    have s := c.call v to (Contracts.keeps c r)
    simpa using Contracts.conforms c p (a.snoc (by simpa using s.1)) s.2
end

/-- **Contracts discharge interfaces.** Callers rely on their callees and the other way round. This
is sound, because every linked run is finite. -/
theorem Contracts.closed (c : Contracts A H f Inv G) : Closed A H T f := fun _ _ _ _ _ p =>
  (Contracts.conforms c p (h := []) trivial (c.start _ _)).1

end

/-! ## Progress -/

/-- If each frame can finish against every allowed host, the closed host gives allowed replies
only, and calls cannot nest for ever, then every frame finishes behind the closed host. `lt` is
typically the remaining call depth. -/
theorem live {A : I → Interface I Q R} (good : ∀ i e, (A i).Meets i e →
      ∃ t o k, f i t o k ∧ Follows e [] t)
    (closed : Closed A H T f) {lt : I → I → Prop} (wf : WellFounded lt)
    (less : ∀ {i w q j}, H.child i w q = some j → lt j i) (i : I) :
    ∀ w, ∃ o w' k, Runs H T f i w o w' k := by
  classical
  induction i using wf.induction with
  | _ i ih =>
  intro w
  -- After every history the host has an answer and a next world.
  have step : ∀ v q, ∃ r v', ∀ {t v'' n}, Play H T f i v' t v'' n →
      ∃ n', Play H T f i v (⟨q, r⟩ :: t) v'' n' := by
    intro v q
    cases c : H.child i v q with
    | none => exact ⟨_, _, fun p => ⟨_, .serve c p⟩⟩
    | some j =>
      obtain ⟨o, v', k, r⟩ := ih j (less c) v
      exact ⟨_, v', fun p => ⟨_, .call c r p⟩⟩
  let said v q := (step v q).choose
  let next v q := (step v q).choose_spec.choose
  have cons : ∀ {v q t v'' n}, Play H T f i (next v q) t v'' n →
      ∃ n', Play H T f i v (⟨q, said v q⟩ :: t) v'' n' :=
    fun {v q} => (step v q).choose_spec.choose_spec
  let after (h : Trace Q R) : W := h.foldl (fun v x => next v x.request) w
  let Real (h : Trace Q R) : Prop := ∀ t v n, Play H T f i (after h) t v n →
    ∃ n', Play H T f i w (h ++ t) v n'
  have grow : ∀ {h} q, Real h → Real (h ++ [⟨q, said (after h) q⟩]) := by
    intro h q real t v n p
    rw [show after (h ++ [⟨q, said (after h) q⟩]) = next (after h) q by simp [after]] at p
    obtain ⟨_, p⟩ := cons p
    simpa using real _ _ _ p
  -- These answers form an allowed host.
  let e : Env Q R := fun h q => if Real h then said (after h) q else (A i).answer i h q
  have last : ∀ {h k : Trace Q R} {x}, (A i).Conforms i k (h ++ [x]) →
      (A i).ok i (k ++ h) x.request x.response := by
    intro h
    induction h with
    | nil => intro k x c; simpa using c.1
    | cons y h ih => intro k x c; simpa using ih c.2
  have meets : (A i).Meets i e := by
    intro h q
    by_cases real : Real h
    · simp only [e, real, ite_true]
      obtain ⟨_, p⟩ := grow q real _ _ _ .nil
      exact last (k := []) (closed _ _ _ _ _ (by simpa using p))
    · simp only [e, real, ite_false]
      exact (A i).answer_ok i h q
  -- The frame's run against it is answered by the closed host.
  obtain ⟨t, o, k, own, follows⟩ := good i e meets
  have all : ∀ {t h : Trace Q R}, Real h → Follows e h t → Real (h ++ t) := by
    intro t
    induction t with
    | nil => intro h real _; simpa using real
    | cons x t ih =>
      intro h real ⟨a, b⟩
      have eq : x = ⟨x.request, said (after h) x.request⟩ := by
        cases x
        simpa [e, real] using a
      have real' : Real (h ++ [x]) := by
        rw [eq]
        exact grow _ real
      simpa using ih real' b
  obtain ⟨_, p⟩ := all (h := []) (fun _ _ _ p => ⟨_, p⟩) follows _ _ _ .nil
  exact ⟨o, _, _, .run own (by simpa using p)⟩

/-! ## The linked system in the form a deployer reads -/

/-- Contracts by class `J`. Classes may differ in language, artifact format and placement. -/
def costs {J : Type} {P : J → Type} (cls : I → J) {s : (j : J) → Component (P j) I Q R O}
    (src : (j : J) → Meter (s j) K) (a : (j : J) → P j) : Frames I Q R O K :=
  fun i t o k => (src (cls i)).cost (a (cls i)) i t o k

/-- What accepted runs of the artifacts show, each frame at the placement chosen for it. -/
def shown {J : Type} {P : J → Type} {L : J → Type} (cls : I → J)
    (m : (j : J) → Platform (P j) I Q R O K (L j)) (b : (j : J) → P j) (l : (i : I) → L (cls i)) :
    Frames I Q R O K :=
  fun i t o k => ∃ mem, Shows (m (cls i)) (b (cls i)) i (l i) mem t o k

variable {J : Type} {P P' : J → Type} {L : J → Type} {cls : I → J}

/-- **The linked claim.** Contracts call each other behind the host `H`. -/
structure Linked (H : Host I Q R O W) (T : Tally K) (tot : K → K → Prop) (fine : O → Prop)
    (cls : I → J) {s : (j : J) → Component (P j) I Q R O} (src : (j : J) → Meter (s j) K)
    (m : (j : J) → Platform (P' j) I Q R O K (L j)) (a : (j : J) → P j) (b : (j : J) → P' j) :
    Prop where
  /-- There is a frame and a world to start with. -/
  real : Nonempty (I × W)
  /-- Some placement of every frame is allowed. -/
  room : ∃ l : (i : I) → L (cls i), ∀ i, (m (cls i)).fits (b (cls i)) i (l i)
  /-- Whatever the provers of all frames do, the outcome and the final world are those of a linked
  source run, at an allowed total cost. -/
  sound : ∀ {l : (i : I) → L (cls i)}, (∀ i, (m (cls i)).fits (b (cls i)) i (l i)) →
    ∀ {i w o w' k}, Runs H T (shown cls m b l) i w o w' k →
      fine o ∧ ∃ n, Runs H T (costs cls src a) i w o w' n ∧ tot k n
  /-- Every frame in every world has a complete run in which all frames are accepted. -/
  provable : ∀ {l : (i : I) → L (cls i)}, (∀ i, (m (cls i)).fits (b (cls i)) i (l i)) →
    ∀ i w, ∃ o w' k, Runs H T (shown cls m b l) i w o w' k

/-- **Horizontal composition.** Each contract has its own claim, under its own interface `A j`.
The other premises speak only about the source contracts and the host. -/
theorem Correct.link {A : J → Interface I Q R} {rel : J → I → K → K → Prop} {fine : O → Prop}
    {tot : K → K → Prop} {s : (j : J) → Component (P j) I Q R O} {src : (j : J) → Meter (s j) K}
    {m : (j : J) → Platform (P' j) I Q R O K (L j)} {a : (j : J) → P j} {b : (j : J) → P' j}
    (one : Nonempty (I × W)) (each : ∀ j, Correct (A j) (rel j) fine (src j) (m j) (a j) (b j))
    (closed : Closed (fun i => A (cls i)) H T (costs cls src a))
    {lt : I → I → Prop} (wf : WellFounded lt)
    (less : ∀ {i w q j}, H.child i w q = some j → lt j i)
    (le : ∀ {j i k n}, rel j i k n → tot k n) (zero : tot T.zero T.zero)
    (add : ∀ {a b c d}, tot a c → tot b d → tot (T.add a b) (T.add c d)) :
    Linked H T tot fine cls src m a b := by
  classical
  have own : ∀ {l : (i : I) → L (cls i)}, (∀ i, (m (cls i)).fits (b (cls i)) i (l i)) →
      ∀ i t o k, (A (cls i)).Conforms i [] t → shown cls m b l i t o k →
        ∃ n, costs cls src a i t o n ∧ tot k n := by
    intro l fits i t o k c ⟨_, run⟩
    obtain ⟨-, n, x, y⟩ := (each _).sound c (fits i) run
    exact ⟨n, x, le y⟩
  have closed' : ∀ {l : (i : I) → L (cls i)}, (∀ i, (m (cls i)).fits (b (cls i)) i (l i)) →
      Closed (fun i => A (cls i)) H T (shown cls m b l) := fun fits _ _ _ _ _ p =>
    have ⟨_, q, _⟩ := Play.map (fun _ _ _ _ _ _ _ => closed _ _ _ _ _) (own fits) zero add p
    closed _ _ _ _ _ q
  refine ⟨one, ?_, ?_, ?_⟩
  · exact ⟨fun i => ((each (cls i)).real.2.2.2 i).choose,
      fun i => ((each (cls i)).real.2.2.2 i).choose_spec⟩
  · intro l fits i w o w' k run
    refine ⟨?_, Runs.map (fun _ _ _ _ _ _ _ => closed _ _ _ _ _) (own fits) zero add run⟩
    cases run with
    | run beh play =>
      obtain ⟨_, shows⟩ := beh
      exact ((each _).sound (closed' fits _ _ _ _ _ play) (fits i) shows).1
  · intro l fits i
    refine live (fun i e meets => ?_) (closed' fits) wf less i
    obtain ⟨mem, t, o, k, run, follows⟩ := (each _).provable meets (fits i)
    exact ⟨t, o, k, ⟨mem, run⟩, follows⟩

/-! ## The linked system as a representation -/

/-- What accepted runs show, without costs. -/
def Component.witnessed (cls : I → J) (s : (j : J) → Component (P j) I Q R O) (a : (j : J) → P j) :
    Frames I Q R O Unit :=
  fun i t o _ => (s (cls i)).accepts (a (cls i)) i t o

/-- HONEST ONLY. What honest runs show against some allowed host. -/
def Component.honestly (cls : I → J) (s : (j : J) → Component (P j) I Q R O)
    (A : J → Interface I Q R) (a : (j : J) → P j) : Frames I Q R O Unit :=
  fun i t o _ => ∃ e, (A (cls i)).Meets i e ∧ (s (cls i)).honest (a (cls i)) i e (some (t, o))

/-- The linked system observes the outcome of the first frame and the final world. It is stuck if
any frame can get stuck against an allowed host, or if no honest run ends, which includes endless
nesting. -/
def link (cls : I → J) (s : (j : J) → Component (P j) I Q R O) (A : J → Interface I Q R)
    (H : Host I Q R O W) : Semantics ((j : J) → P j) (I × W) (O × W) where
  admissible a := ∀ j, (s j).admissible (a j)
  possible a x y := Runs H .unit (Component.witnessed cls s a) x.1 x.2 y.1 y.2 ()
  honest a x
    | some y => Runs H .unit (Component.honestly cls s A a) x.1 x.2 y.1 y.2 ()
    | none => (∃ i e, (A (cls i)).Meets i e ∧ (s (cls i)).honest (a (cls i)) i e none) ∨
        ¬ ∃ o w' k, Runs H .unit (Component.honestly cls s A a) x.1 x.2 o w' k
  honest_possible h := by
    obtain ⟨_, run, _⟩ := Runs.map (ok := fun _ _ => True) (tot := fun _ _ => True)
      (T' := .unit) (g := Component.witnessed cls s _) (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ ⟨_, _, run⟩ => ⟨(), (s _).honest_accepts run, trivial⟩) trivial
      (fun _ _ => trivial) h
    exact run

/-- **Horizontal composition of passes.** The result is `Preserves`, so it composes with every
earlier or later pass over whole systems. -/
theorem link_preserves {A : J → Interface I Q R} {s : (j : J) → Component (P j) I Q R O}
    {t : (j : J) → Component (P' j) I Q R O} {a : (j : J) → P j} {b : (j : J) → P' j}
    (one : Nonempty (I × W)) (each : ∀ j, Refines (A j) (s j) (t j) (a j) (b j))
    (closed : Closed (fun i => A (cls i)) H .unit (Component.witnessed cls s a))
    {lt : I → I → Prop} (wf : WellFounded lt)
    (less : ∀ {i w q j}, H.child i w q = some j → lt j i) :
    Preserves (link cls s A H) (link cls t A H) a b := by
  have down : ∀ i tr o k, (A (cls i)).Conforms i [] tr → Component.witnessed cls s a i tr o k →
      ∃ j : Unit, Component.honestly cls t A b i tr o j ∧ True :=
    fun _ _ _ _ c run => ⟨(), (each _).realize_trace c run, trivial⟩
  have up : ∀ i tr o k, (A (cls i)).Conforms i [] tr → Component.witnessed cls t b i tr o k →
      ∃ j : Unit, Component.witnessed cls s a i tr o j ∧ True :=
    fun _ _ _ _ c run => ⟨(), (each _).reflect_trace c run, trivial⟩
  have self : ∀ {i tr o k}, Component.honestly cls s A a i tr o k →
      Component.witnessed cls s a i tr o k := fun ⟨_, _, run⟩ => (s _).honest_accepts run
  have closed' : Closed (fun i => A (cls i)) H .unit (Component.honestly cls s A a) :=
    fun _ _ _ _ _ p =>
    have ⟨_, q, _⟩ := Play.map (ok := fun _ _ => True) (tot := fun _ _ => True) (T' := .unit)
      (g := Component.witnessed cls s a) (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ x => ⟨(), self x, trivial⟩)
      trivial (fun _ _ => trivial) p
    closed _ _ _ _ _ q
  have ends := live (T := .unit) (f := Component.honestly cls s A a) (fun i e meets => by
    obtain ⟨⟨tr, o⟩, run⟩ := (each (cls i)).source.total ⟨(i, e), meets⟩
    exact ⟨tr, o, (), ⟨e, meets, run⟩, (s _).honest_follows run⟩) closed' wf less
  have push : ∀ {i w o w' k}, Runs H .unit (Component.witnessed cls s a) i w o w' k →
      Runs H .unit (Component.honestly cls t A b) i w o w' () := fun h =>
    have ⟨_, run, _⟩ := Runs.map (T' := .unit) (fun _ _ _ _ _ _ p _ => closed _ _ _ _ _ p) down
      trivial (fun _ _ => trivial) h
    run
  have back : ∀ {i w o w' k}, Runs H .unit (Component.honestly cls s A a) i w o w' k →
      Runs H .unit (Component.witnessed cls s a) i w o w' () := fun h =>
    (link cls s A H).honest_possible (p := a) (i := (_, _)) (o := (_, _)) h
  refine ⟨⟨one, fun j => (each j).source.legal, ?_, ?_⟩, fun j => (each j).legal, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨o, w, _, run⟩ := ends x.1 x.2
    exact ⟨(o, w), run⟩
  · rintro x (⟨i, e, meets, no⟩ | no)
    · exact (each _).source.safe ⟨(i, e), meets⟩ no
    · exact no (ends x.1 x.2)
  · rintro x (⟨i, e, meets, no⟩ | no)
    · exact (each _).safe ⟨(i, e), meets⟩ no
    · obtain ⟨o, w, _, run⟩ := ends x.1 x.2
      exact no ⟨o, w, _, push (back run)⟩
  · intro x y h
    obtain ⟨_, run, _⟩ := Runs.map (T' := .unit) (fun _ _ _ _ _ _ _ q => closed _ _ _ _ _ q) up
      trivial (fun _ _ => trivial) h
    exact run
  · exact fun x y h => push h

/-- Receipts link in both forms. Each brings its own prover, and no common one is needed. -/
theorem EndToEnd.link {A : J → Interface I Q R} {rel : J → I → K → K → Prop} {fine : O → Prop}
    {s : (j : J) → Component (P j) I Q R O} {src : (j : J) → Meter (s j) K}
    {m : (j : J) → Platform (P' j) I Q R O K (L j)} {a : (j : J) → P j} {b : (j : J) → P' j}
    (one : Nonempty (I × W)) (each : ∀ j, EndToEnd (A j) (rel j) fine (src j) (m j) (a j) (b j))
    (closed : Closed (fun i => A (cls i)) H .unit (Component.witnessed cls s a))
    {lt : I → I → Prop} (wf : WellFounded lt)
    (less : ∀ {i w q j}, H.child i w q = some j → lt j i) :
    ∃ w : (j : J) → Prover (P' j) I Q R (L j),
      Preserves (link cls s A H) (link cls (fun j => (m j).component (w j)) A H) a b :=
  ⟨fun j => (each j).observe.choose,
    link_preserves one (fun j => (each j).observe.choose_spec) closed wf less⟩

/-- `Closed` may be proved without looking at costs. -/
theorem Closed.metered {A : J → Interface I Q R} {s : (j : J) → Component (P j) I Q R O}
    {src : (j : J) → Meter (s j) K} {a : (j : J) → P j}
    (closed : Closed (fun i => A (cls i)) H .unit (Component.witnessed cls s a)) :
    Closed (fun i => A (cls i)) H T (costs cls src a) := fun _ _ _ _ _ p =>
  have ⟨_, q, _⟩ := Play.map (ok := fun _ _ => True) (tot := fun _ _ => True) (T' := .unit)
    (g := Component.witnessed cls s a) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ x => ⟨(), (src _).exact.mpr ⟨_, x⟩, trivial⟩) trivial (fun _ _ => trivial) p
  closed _ _ _ _ _ q

/-- Totals of counters: equal where every frame is exact, bounded otherwise. The mode of a counter
is one for all frames. -/
theorem within_total {C : Type} (mode : C → Allowance) {i i' : I} :
    within (fun _ => mode) i (Tally.counts C).zero (Tally.counts C).zero ∧
    ∀ {a b c d}, within (fun _ => mode) i a c → within (fun _ => mode) i' b d →
      within (fun _ => mode) i ((Tally.counts C).add a b) ((Tally.counts C).add c d) := by
  refine ⟨within_refl _ i _, fun {a b c d} x y n => ?_⟩
  have x := x n
  have y := y n
  cases eq : mode n <;> simp only [eq, Allowance.Holds, Tally.counts] at x y ⊢ <;> omega

end HairyCairoSpec.EndToEnd
