import HairyCairoSpec.Simulation.Programs
import HairyCairoSpec.Simulation.Validate

/-! # A validator for the two control languages

One `Checker` and one `Justification` for all programs of `Programs` and all witnesses. The payload
of a node is a pair of positions and the register of each variable that is still needed.
`validated` is then an instance of `Justification.sound`. The example programs and the forgeries
are in `ControlsProgram`.
-/

namespace HairyCairoSpec.Simulation.Programs

open Controls (Outcome)

/-- Variable and register. -/
abbrev Places := List (Nat × Nat)

/-- What a node says. -/
structure Point where
  /-- Source position. -/
  src : Nat
  /-- Target position. -/
  tgt : Nat
  /-- Where the variables are. Variables that are not listed may not be used any more. -/
  places : Places
deriving DecidableEq, Repr

/-- Listed variables have the value of their register. -/
def Agree (l : Places) (env regs : Vars) : Prop := ∀ e ∈ l, env.get e.1 = regs.get e.2

/-- `l'` is justified after both sides wrote the same value to `d` and `d'`. -/
def Written (l : Places) (d d' : Nat) (l' : Places) : Prop :=
  ∀ e ∈ l', (e.1 = d ∧ e.2 = d') ∨ (e.1 ≠ d ∧ e.2 ≠ d' ∧ e ∈ l)

/-- `l'` is justified after the target copied `a` to `d`. -/
def Copied (l : Places) (d a : Nat) (l' : Places) : Prop :=
  ∀ e ∈ l', (e.2 = d ∧ (e.1, a) ∈ l) ∨ (e.2 ≠ d ∧ e ∈ l)

/-- `l'` is justified when nothing was written. -/
def Kept (l l' : Places) : Prop := ∀ e ∈ l', e ∈ l

/-- At the entry of a function number 0 holds the argument and all others hold 0. -/
def Entry (l : Places) : Prop := ∀ e ∈ l, e.1 = 0 ↔ e.2 = 0

instance (l d d' l') : Decidable (Written l d d' l') := by unfold Written; infer_instance
instance (l d a l') : Decidable (Copied l d a l') := by unfold Copied; infer_instance
instance (l l') : Decidable (Kept l l') := by unfold Kept; infer_instance
instance (l) : Decidable (Entry l) := by unfold Entry; infer_instance

theorem Agree.written {l d d' l' env regs x} (h : Agree l env regs) (w : Written l d d' l') :
    Agree l' (env.set d x) (regs.set d' x) := by
  intro e he
  rw [Vars.get_set, Vars.get_set]
  rcases w e he with ⟨a, b⟩ | ⟨a, b, m⟩
  · simp [a, b]
  · simp [a, b, h e m]

theorem Agree.copied {l d a l' env regs} (h : Agree l env regs) (w : Copied l d a l') :
    Agree l' env (regs.set d (regs.get a)) := by
  intro e he
  rw [Vars.get_set]
  rcases w e he with ⟨b, m⟩ | ⟨b, m⟩
  · simp [b, h _ m]
  · simp [b, h e m]

theorem Agree.kept {l l' env regs} (h : Agree l env regs) (w : Kept l l') : Agree l' env regs :=
  fun e he => h e (w e he)

theorem Agree.entry {l x} (w : Entry l) : Agree l [x] [x] := by
  rintro ⟨a, b⟩ he
  have := w _ he
  cases a <;> cases b <;> simp_all [Vars.get]

/-- The wrong variable or register. -/
def location := "OBL-CONTROLS-LOCATION"
/-- The successor node describes other positions. -/
def position := "OBL-CONTROLS-POSITION"
/-- The instructions or the edges do not form a known block. -/
def shape := "OBL-CONTROLS-SHAPE"

/-- The operand is where the witness says. -/
def operand (l : Places) (a a' : Nat) : List (Option Nat × String) :=
  require ((a, a') ∈ l) (none, location)

/-- The edge at position `j` leads to node `k`, which has these positions and places that `ok`
accepts. -/
def leads (w : Witness Point) (j k src tgt : Nat) (ok : Places → Prop) [DecidablePred ok] :
    List (Option Nat × String) :=
  match w.nodes[k]? with
  | none => [(some j, position)]
  | some n => require (n.data.src = src ∧ n.data.tgt = tgt) (some j, position) ++
      require (ok n.data.places) (some j, location)

/-- The check at one node. Every case reads both programs, so nothing is believed about them. -/
def checkNode (p : Array Src) (q : Array Tgt) (w : Witness Point) (n : Node Point) :
    List (Option Nat × String) :=
  let l := n.data.places
  match p[n.data.src]?, q[n.data.tgt]?, n.edges with
  | some _, some (.mov d a t), [⟨.jump k, false, _⟩] => leads w 0 k n.data.src t (Copied l d a)
  | some (.nop s), some _, [⟨.jump k, _, false⟩] => leads w 0 k s n.data.tgt (Kept l)
  | some (.add d a b s), some (.add d' a' b' t), [⟨.jump k, _, _⟩] =>
    operand l a a' ++ (operand l b b' ++ leads w 0 k s t (Written l d d'))
  | some (.emit a s), some (.emit a' t), [⟨.jump k, _, _⟩] =>
    operand l a a' ++ leads w 0 k s t (Kept l)
  | some (.tick s), some (.tick t), [⟨.jump k, _, _⟩] => leads w 0 k s t (Kept l)
  | some (.dec d a z s), some (.jz a' z' m), [⟨.jump k, _, _⟩, ⟨.jump k', _, _⟩] =>
    operand l a a' ++ (leads w 0 k z z' (Kept l) ++
    match q[m]? with
    | some (.dec d' b t) => require (b = a') (none, location) ++ leads w 1 k' s t (Written l d d')
    | _ => [(some 1, shape)])
  | some (.call f a d s), some (.call f' a' d' t), [⟨.call k r, _, _⟩] =>
    operand l a a' ++ (leads w 0 k f f' Entry ++ leads w 0 r s t (Written l d d'))
  | some (.ret a), some (.ret a'), [⟨.ret, _, _⟩] => operand l a a'
  | some (.panic a), some (.panic a'), [] => operand l a a'
  | _, _, _ => [(none, shape)]

/-- The validator. -/
def checker : Checker (Array Src) (Array Tgt) Point where
  format := "hc-cert/controls/v1"
  whole _ q w :=
    require (∀ k : Fin q.size, q[k].InRange q.size) shape ++
    match w.entries with
    | [k] => (leads w 0 k 0 0 Entry).map (·.2)
    | _ => [position]
  node p q w _ n := checkNode p q w n

theorem operand_ok {l : Places} {a a' env regs} (h : operand l a a' = []) (g : Agree l env regs) :
    env.get a = regs.get a' := g _ (require_nil.mp h)

theorem leads_ok {w : Witness Point} {j k src tgt} {ok : Places → Prop} [DecidablePred ok]
    (h : leads w j k src tgt ok = []) : ∃ n, w.nodes[k]? = some n ∧ n.data.src = src ∧
      n.data.tgt = tgt ∧ ok n.data.places := by
  unfold leads at h
  split at h
  · cases h
  · rename_i n hn
    obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp h
    obtain ⟨a, a'⟩ := require_nil.mp a
    exact ⟨n, hn, a, a', require_nil.mp b⟩

/-- One activation: its frame cell, and its suspended source state if it is waiting. -/
structure Activation where
  /-- The target's frame pointer. -/
  fp : Nat
  /-- The source frame. -/
  saved : Saved

/-- A suspended activation agrees with the cell that the next one returns through, for whatever
value is returned. This is a fact about memory, which never changes. -/
def Linked (w : Witness Point) (mem : Nat → Cell) (f : Frame Activation) (c : Activation) : Prop :=
  c.fp ≠ 0 ∧ ∃ n, w.nodes[f.node]? = some n ∧ f.ctx.saved.pc = n.data.src ∧
    (mem c.fp).pc = n.data.tgt ∧ (mem c.fp).fp = f.ctx.fp ∧
    ∀ x, Agree n.data.places (f.ctx.saved.env.set f.ctx.saved.dst x)
      ((mem c.fp).regs.set (mem c.fp).dst x)

/-- Related states at node `k`. -/
def Related (q : Array Tgt) (w : Witness Point) (i : Nat × Nat) (mem : Nat → Cell) (k : Nat)
    (c : Activation) (fs : List (Frame Activation)) (y : TgtState) (x : SrcState) : Prop :=
  (∃ n, w.nodes[k]? = some n ∧ x.pc = n.data.src ∧ y.pc = n.data.tgt ∧
    Agree n.data.places x.env y.regs) ∧
  x.gas = y.gas ∧ y.fp = c.fp ∧ x.stack = fs.map (·.ctx.saved) ∧ y.clock ≠ 0 ∧
  (mem = honest q i → ∃ m, y = (exec q i m).1)

/-- The meaning of a witness. -/
def meaning (q : Array Tgt) (w : Witness Point) (i : Nat × Nat) (mem : Nat → Cell) :
    Meaning TgtState SrcState where
  Ctx := Activation
  base c := c.fp = 0
  link := Linked w mem
  rel := Related q w i mem

theorem honest_after {q i mem y e y'} (h : mem = honest q i → ∃ m, y = (exec q i m).1)
    (a : tgtNext q mem y = .go e y') : mem = honest q i → ∃ m, y' = (exec q i m).1 := by
  intro g
  obtain ⟨m, rfl⟩ := h g
  subst g
  exact ⟨m + 1, honest_next a⟩

theorem honest_cell {q i mem y} (h : mem = honest q i → ∃ m, y = (exec q i m).1)
    (g : mem = honest q i) : mem y.clock = write q y := by
  obtain ⟨m, rfl⟩ := h g
  rw [g]; exact honest_write q i m

section Step

variable {p : Array Src} {q : Array Tgt} {w : Witness Point} {i : Nat × Nat} {mem : Nat → Cell}
  {n : Node Point} {c : Activation} {fs : List (Frame Activation)} {y y' : TgtState}
  {x x' : SrcState} {H : Prop} {es : List Nat}

/-- The obligation at a node, for these languages. -/
abbrev Here (p : Array Src) (q : Array Tgt) (w : Witness Point) (i : Nat × Nat)
    (mem : Nat → Cell) (H : Prop) (n : Node Point) (c : Activation)
    (fs : List (Frame Activation)) (y : TgtState) (x : SrcState) : Prop :=
  (meaning q w i mem).Local (.ofNext (tgtNext q mem)) (.ofNext (srcNext p)) .target H n c fs y x

/-- Both sides make one move. -/
theorem lock {e : Edge} {k' c' fs'} (hy : tgtNext q mem y = .go es y')
    (hx : srcNext p x = .go es x') (he : e ∈ n.edges)
    (mv : Move (meaning q w i mem).base (meaning q w i mem).link e.control c fs k' c' fs')
    (r : Related q w i mem k' c' fs' y' x') : Here p q w i mem H n c fs y x := by
  refine .single (fun r h => nomatch hy.symm.trans h) (fun e' t h => ?_)
    fun _ st => nomatch hy.symm.trans (Lts.ofNext_stuck.mp st)
  cases hy.symm.trans h
  exact ⟨e, he, .inl rfl, 1, x', k', c', fs', .one hx, fun _ => Nat.one_pos, mv, r⟩

/-- Both sides finish. -/
theorem finish {r : Outcome} (hy : tgtNext q mem y = .done r) (hx : srcNext p x = .done r) :
    Here p q w i mem H n c fs y x :=
  .single (fun r' h => by cases hy.symm.trans h; exact ⟨0, x, .refl _, hx⟩)
    (fun _ _ h => nomatch hy.symm.trans h)
    fun _ st => nomatch hy.symm.trans (Lts.ofNext_stuck.mp st)

/-- Staying in the activation. -/
theorem stay {k'} : Move (meaning q w i mem).base (meaning q w i mem).link (.jump k') c fs k' c fs :=
  .jump (fun _ h => h) id

/-- A call. The frame cell was asserted by the target and is then a fact about memory. -/
theorem call_ok {a a' d d' f f' s t k r u v} (he : n.edges = [⟨.call k r, u, v⟩])
    (hp : p[x.pc]? = some (.call f a d s)) (hq : q[y.pc]? = some (.call f' a' d' t))
    (l : Agree n.data.places x.env y.regs) (op : operand n.data.places a a' = [])
    (enter : leads w 0 k f f' Entry = []) (back : leads w 0 r s t (Written n.data.places d d') = [])
    (gas : x.gas = y.gas) (fp : y.fp = c.fp) (stack : x.stack = fs.map (·.ctx.saved))
    (clock : y.clock ≠ 0) (hon : mem = honest q i → ∃ m, y = (exec q i m).1)
    (hH : H → mem = honest q i) : Here p q w i mem H n c fs y x := by
  by_cases ok : (mem y.clock).pc = t ∧ (mem y.clock).fp = y.fp ∧ (mem y.clock).dst = d' ∧
      (mem y.clock).regs = y.regs
  · have hy : tgtNext q mem y = .go [] ⟨f', [y.regs.get a'], y.gas, y.clock, y.clock + 1⟩ := by
      simp [tgtNext, hq, ok]
    have hx : srcNext p x = .go [] ⟨f, [x.env.get a], x.gas, ⟨s, x.env, d⟩ :: x.stack⟩ := by
      simp [srcNext, hp]
    obtain ⟨m, hm, e₁, e₂, e₃⟩ := leads_ok enter
    obtain ⟨m', hm', b₁, b₂, b₃⟩ := leads_ok back
    refine lock (e := ⟨.call k r, u, v⟩) (c' := ⟨y.clock, ⟨s, x.env, d⟩⟩)
      (fs' := ⟨r, ⟨c.fp, ⟨s, x.env, d⟩⟩⟩ :: fs) hy hx (by simp [he])
      (.call (fun _ h => h) id ?_) ?_
    · refine ⟨clock, m', hm', b₁.symm, ok.1.trans b₂.symm, ok.2.1.trans fp, fun z => ?_⟩
      rw [ok.2.2.1, ok.2.2.2]
      exact l.written b₃
    · refine ⟨⟨m, hm, e₁.symm, e₂.symm, ?_⟩, gas, rfl, by rw [stack]; rfl, by simp,
        honest_after hon hy⟩
      rw [operand_ok op l]; exact Agree.entry e₃
  · have hy : tgtNext q mem y = .stuck := by simp [tgtNext, hq, ok]
    refine .single (fun _ h => nomatch hy.symm.trans h) (fun _ _ h => nomatch hy.symm.trans h)
      fun h => (ok ?_).elim
    rw [honest_cell hon (hH h)]
    simp [write, hq]

/-- A return, or the end of the outermost activation. -/
theorem ret_ok {a a' u v} (he : n.edges = [⟨.ret, u, v⟩]) (hp : p[x.pc]? = some (.ret a))
    (hq : q[y.pc]? = some (.ret a')) (ch : Chain (meaning q w i mem).base (Linked w mem) c fs)
    (l : Agree n.data.places x.env y.regs) (op : operand n.data.places a a' = [])
    (gas : x.gas = y.gas) (fp : y.fp = c.fp) (stack : x.stack = fs.map (·.ctx.saved))
    (hon : mem = honest q i → ∃ m, y = (exec q i m).1) : Here p q w i mem H n c fs y x := by
  have same := operand_ok op l
  cases fs with
  | nil =>
    have bottom : y.fp = 0 := fp.trans ch
    exact finish (r := .ret (y.regs.get a')) (by simp [tgtNext, hq, bottom])
      (by simp [srcNext, hp, stack, same])
  | cons f fs =>
    obtain ⟨⟨nz, m, hm, h₁, h₂, h₃, h₄⟩, _⟩ := ch
    have hy : tgtNext q mem y = .go [] ⟨(mem y.fp).pc,
        (mem y.fp).regs.set (mem y.fp).dst (y.regs.get a'), y.gas, (mem y.fp).fp,
        y.clock + 1⟩ := by simp [tgtNext, hq, fp, nz]
    refine lock (e := ⟨.ret, u, v⟩) (x' := ⟨f.ctx.saved.pc, f.ctx.saved.env.set f.ctx.saved.dst (x.env.get a), x.gas,
      fs.map (·.ctx.saved)⟩) hy (by simp [srcNext, hp, stack]) (by simp [he]) .ret ?_
    refine ⟨⟨m, hm, h₁, by simp [fp, h₂], ?_⟩, gas, by simp [fp, h₃], rfl, by simp,
      honest_after hon hy⟩
    simp only [same, fp]; exact h₄ _

/-- A decrement. The target's block has two moves, with a check of a hinted value in the second.
If the check fails the run is stuck, which only a dishonest memory can cause. -/
theorem dec_ok {a a' b d d' s t z z' m k k' o₁ o₂ o₃ o₄}
    (he : n.edges = [⟨.jump k, o₁, o₂⟩, ⟨.jump k', o₃, o₄⟩])
    (hp : p[x.pc]? = some (.dec d a z s)) (hq : q[y.pc]? = some (.jz a' z' m))
    (hq' : q[m]? = some (.dec d' b t)) (hb : b = a')
    (l : Agree n.data.places x.env y.regs) (op : operand n.data.places a a' = [])
    (zero : leads w 0 k z z' (Kept n.data.places) = [])
    (next : leads w 1 k' s t (Written n.data.places d d') = [])
    (gas : x.gas = y.gas) (fp : y.fp = c.fp) (stack : x.stack = fs.map (·.ctx.saved))
    (hon : mem = honest q i → ∃ m, y = (exec q i m).1)
    (hH : H → mem = honest q i) : Here p q w i mem H n c fs y x := by
  subst hb
  have same := operand_ok op l
  by_cases nz : y.regs.get b = 0
  · obtain ⟨m, hm, e₁, e₂, e₃⟩ := leads_ok zero
    have hy : tgtNext q mem y = .go [] ⟨z', y.regs, y.gas, y.fp, y.clock + 1⟩ := by
      simp [tgtNext, hq, nz]
    exact lock (x' := ⟨z, x.env, x.gas, x.stack⟩) hy (by simp [srcNext, hp, same, nz])
      (e := ⟨.jump k, o₁, o₂⟩) (by simp [he]) stay
      ⟨⟨m, hm, e₁.symm, e₂.symm, l.kept e₃⟩, gas, fp, stack, by simp, honest_after hon hy⟩
  · let mid : TgtState := ⟨m, y.regs, y.gas, y.fp, y.clock + 1⟩
    let v := (mem mid.clock).value
    let last : TgtState := ⟨t, y.regs.set d' v, y.gas, y.fp, y.clock + 1 + 1⟩
    have hy : tgtNext q mem y = .go [] mid := by simp [tgtNext, hq, nz, mid]
    have hmid : tgtNext q mem mid = if v + 1 = y.regs.get b then .go [] last else .stuck := by
      simp [tgtNext, hq', mid, last, v]
    have hx : srcNext p x = .go [] ⟨s, x.env.set d (x.env.get a - 1), x.gas, x.stack⟩ := by
      simp [srcNext, hp, same, nz]
    have outside : last ≠ mid := fun h => by
      have := congrArg TgtState.clock h; simp [last, mid] at this
    -- Runs of the block after its first move.
    have runs : ∀ {j es y'}, (Lts.ofNext (tgtNext q mem)).Within (· = mid) j mid es y' →
        (j = 0 ∧ es = [] ∧ y' = mid) ∨
        (j = 1 ∧ es = [] ∧ y' = last ∧ v + 1 = y.regs.get b) := by
      intro j es y' h
      cases h with
      | refl => exact .inl ⟨rfl, rfl, rfl⟩
      | cons _ a r =>
        have a := hmid.symm.trans a
        split at a
        · rename_i good
          cases a
          cases r with
          | refl => exact .inr ⟨rfl, rfl, rfl, good⟩
          | cons h => exact (outside h).elim
        · cases a
    refine .block (· = mid) (fun _ h => nomatch hy.symm.trans h) (fun e y₁ j es y' h r => ?_)
      fun h => ⟨fun st => (nomatch hy.symm.trans (Lts.ofNext_stuck.mp st)), 1,
        fun e y₁ j es y' h' r => ?_⟩
    · cases hy.symm.trans h
      rcases runs r with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, good⟩
      · refine ⟨fun _ r h => ?_, fun h => (h rfl).elim⟩
        have h := hmid.symm.trans h
        split at h <;> cases h
      · refine ⟨fun h => (outside h).elim, fun _ => ?_⟩
        obtain ⟨m', hm, e₁, e₂, e₃⟩ := leads_ok next
        refine ⟨⟨.jump k', o₃, o₄⟩, by simp [he], .inl rfl, 1, _, k', c, fs, .one hx,
          fun _ => Nat.one_pos, stay, ⟨m', hm, e₁.symm, e₂.symm, ?_⟩, gas, fp, stack,
          by simp [last], ?_⟩
        · rw [show x.env.get a - 1 = v by omega]; exact l.written e₃
        · exact honest_after (honest_after hon hy) (hmid.trans (ite_eq_left good))
    · cases hy.symm.trans h'
      rcases runs r with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, good⟩
      · refine ⟨by omega, fun _ st => ?_⟩
        have cell := honest_cell (honest_after hon hy) (hH h)
        have : v + 1 = y.regs.get b := by
          simp only [v, cell]
          simp only [write, mid, hq']
          omega
        have st := Lts.ofNext_stuck.mp st
        rw [hmid] at st
        simp [this] at st
      · exact ⟨by omega, fun h => (outside h).elim⟩

/-- **The local check is sound.** -/
theorem node_sound (ok : checkNode p q w n = []) (hH : H → mem = honest q i)
    (ch : Chain (meaning q w i mem).base (Linked w mem) c fs) (hx : x.pc = n.data.src)
    (hy : y.pc = n.data.tgt) (l : Agree n.data.places x.env y.regs) (gas : x.gas = y.gas)
    (fp : y.fp = c.fp) (stack : x.stack = fs.map (·.ctx.saved)) (clock : y.clock ≠ 0)
    (hon : mem = honest q i → ∃ m, y = (exec q i m).1) : Here p q w i mem H n c fs y x := by
  unfold checkNode at ok
  rw [← hx, ← hy] at ok
  simp only at ok
  split at ok
  · -- The target copies a register.
    rename_i ins d a t k flag hp hq he
    obtain ⟨m, hm, e₁, e₂, e₃⟩ := leads_ok ok
    have go : tgtNext q mem y =
        .go [] ⟨t, y.regs.set d (y.regs.get a), y.gas, y.fp, y.clock + 1⟩ := by simp [tgtNext, hq]
    refine .single (fun _ h => nomatch go.symm.trans h) (fun e' y' h => ?_)
      fun _ st => nomatch go.symm.trans (Lts.ofNext_stuck.mp st)
    cases go.symm.trans h
    exact ⟨⟨.jump k, false, flag⟩, by simp [he], .inl rfl, 0, x, k, c, fs, .refl _, nofun, stay,
      ⟨m, hm, e₁.symm, e₂.symm, l.copied e₃⟩, gas, fp, stack, by simp, honest_after hon go⟩
  · -- The source does nothing.
    rename_i s ins k flag _ hp hq he
    obtain ⟨m, hm, e₁, e₂, e₃⟩ := leads_ok ok
    exact .stutter ⟨⟨.jump k, flag, false⟩, by simp [he], .inr rfl, 1,
      ⟨s, x.env, x.gas, x.stack⟩, k, c, fs, .one (by simp [Lts.ofNext, srcNext, hp]),
      fun _ => Nat.one_pos, stay, ⟨m, hm, e₁.symm, e₂.symm, l.kept e₃⟩, gas, fp, stack, clock, hon⟩
  · rename_i d a b s d' a' b' t k f₁ f₂ hp hq he
    obtain ⟨o₁, ok⟩ := List.append_eq_nil_iff.mp ok
    obtain ⟨o₂, ok⟩ := List.append_eq_nil_iff.mp ok
    obtain ⟨m, hm, e₁, e₂, e₃⟩ := leads_ok ok
    have go : tgtNext q mem y = .go [] ⟨t, y.regs.set d' (y.regs.get a' + y.regs.get b'), y.gas,
      y.fp, y.clock + 1⟩ := by simp [tgtNext, hq]
    exact lock (e := ⟨.jump k, f₁, f₂⟩) (x' := ⟨s, x.env.set d (y.regs.get a' + y.regs.get b'),
      x.gas, x.stack⟩) go (by simp [srcNext, hp, operand_ok o₁ l, operand_ok o₂ l]) (by simp [he])
      stay ⟨⟨m, hm, e₁.symm, e₂.symm, l.written e₃⟩, gas, fp, stack, by simp, honest_after hon go⟩
  · rename_i a s a' t k f₁ f₂ hp hq he
    obtain ⟨o₁, ok⟩ := List.append_eq_nil_iff.mp ok
    obtain ⟨m, hm, e₁, e₂, e₃⟩ := leads_ok ok
    have go : tgtNext q mem y = .go [y.regs.get a'] ⟨t, y.regs, y.gas, y.fp, y.clock + 1⟩ := by
      simp [tgtNext, hq]
    exact lock (e := ⟨.jump k, f₁, f₂⟩) (x' := ⟨s, x.env, x.gas, x.stack⟩) go
      (by simp [srcNext, hp, operand_ok o₁ l]) (by simp [he])
      stay ⟨⟨m, hm, e₁.symm, e₂.symm, l.kept e₃⟩, gas, fp, stack, by simp, honest_after hon go⟩
  · rename_i s t k f₁ f₂ hp hq he
    obtain ⟨m, hm, e₁, e₂, e₃⟩ := leads_ok ok
    by_cases none : y.gas = 0
    · exact finish (r := .outOfGas) (by simp [tgtNext, hq, none]) (by simp [srcNext, hp, gas, none])
    · have go : tgtNext q mem y = .go [] ⟨t, y.regs, y.gas - 1, y.fp, y.clock + 1⟩ := by
        simp [tgtNext, hq, none]
      exact lock (e := ⟨.jump k, f₁, f₂⟩) (x' := ⟨s, x.env, x.gas - 1, x.stack⟩) go
        (by simp [srcNext, hp, gas, none]) (by simp [he]) stay
        ⟨⟨m, hm, e₁.symm, e₂.symm, l.kept e₃⟩, by simp [gas], fp, stack, by simp,
          honest_after hon go⟩
  · rename_i d a z s a' z' m k o₁ o₂ k' o₃ o₄ hp hq he
    obtain ⟨op, ok⟩ := List.append_eq_nil_iff.mp ok
    obtain ⟨zero, ok⟩ := List.append_eq_nil_iff.mp ok
    split at ok
    · rename_i d' b t hq'
      obtain ⟨hb, next⟩ := List.append_eq_nil_iff.mp ok
      exact dec_ok he hp hq hq' (require_nil.mp hb) l op zero next gas fp stack hon hH
    · cases ok
  · rename_i f a d s f' a' d' t k r u v hp hq he
    obtain ⟨op, ok⟩ := List.append_eq_nil_iff.mp ok
    obtain ⟨enter, back⟩ := List.append_eq_nil_iff.mp ok
    exact call_ok he hp hq l op enter back gas fp stack clock hon hH
  · rename_i a a' u v hp hq he
    exact ret_ok he hp hq ch l ok gas fp stack hon
  · rename_i a a' hp hq he
    exact finish (r := .panic [y.regs.get a']) (by simp [tgtNext, hq])
      (by simp [srcNext, hp, operand_ok ok l])
  · cases ok

end Step

theorem start_ok {p q w i mem y} (ok : checker.refusals p q w = []) (hy : y = begin i) :
    (meaning q w i mem).Starts w y ⟨0, [i.1], i.2, []⟩ := by
  have h := (List.append_eq_nil_iff.mp (Checker.whole_ok ok)).2
  split at h
  · rename_i k he
    obtain ⟨n, hn, e₁, e₂, e₃⟩ := leads_ok (List.map_eq_nil_iff.mp h)
    subst hy
    exact ⟨k, by simp [he], ⟨0, ⟨0, [], 0⟩⟩, rfl, ⟨n, hn, e₁.symm, e₂.symm, Agree.entry e₃⟩,
      rfl, rfl, rfl, Nat.one_ne_zero, fun _ => ⟨0, rfl⟩⟩
  · cases h

/-- The one proof for these languages. -/
def justification : Justification checker S T where
  meaning _ q w i _ mem := meaning q w i mem
  legal ok := by
    have h := (List.append_eq_nil_iff.mp (Checker.whole_ok ok)).1
    rw [require_nil] at h
    exact h
  init ok i mem y _ hy := by
    refine ⟨(), _, trivial, rfl, fun _ => trivial, ?_⟩
    exact start_ok ok hy
  starts _ _ _ _ _ := ⟨_, rfl⟩
  prepare ok i _ x _ hx := ⟨_, _, rfl, rfl, by cases hx; exact start_ok ok rfl⟩
  step ok i v mem k n c fs y x hn ch r _ := by
    obtain ⟨⟨n', hn', hx, hy, l⟩, gas, fp, stack, clock, hon⟩ := r
    cases hn.symm.trans hn'
    exact node_sound (Checker.node_ok ok hn) (fun h => h.1) ch hx hy l gas fp stack clock hon

/-- **Every accepted witness proves preservation**, for all inputs, budgets and memories. Its
length does not matter, nor does the depth of recursion. -/
theorem validated {p : Array Src} {rank : Array Nat} {q : Array Tgt} {w : Witness Point}
    (legal : Metered p rank) (ok : checker.refusals p q w = []) :
    Source.Preserves S.semantics T.semantics p q :=
  justification.sound ok (defined legal) (S.settled_of_closed p fun _ _ => id)
    fun _ _ _ => Lts.ofNext_determinate _

end HairyCairoSpec.Simulation.Programs
