import HairyCairoSpec.Refine.Implements
import HairyCairoSpec.Casm.Deterministic

/-! # The range-check segment invariant

The AIR's range-check builtin guarantees one thing about memory: every cell of the builtin's
segment `[start, stop)` that the execution used holds a value below `2^128`, where `start` is the
pointer the program received and `stop` the pointer it returned. `RcSegment mem start stop`
states exactly that, together with the bound on real addresses.

Each libfunc that reads range-checked cells assumes `RcHyp` at its entry: the cells
`[P, P + k + n)` behind its pointer argument `P` are checked, where `n = rcUses.eval` counts the
cells the path taken from that entry relies on. This file reduces those
per-site premises to the single segment premise:

* `RcSegment.rcHyp`: one site's `RcHyp` from the segment, when the site's window lies inside it;
* `RcChain lo a sites b`: the value-free shape of a whole execution's use of the pointer. The
  pointer moves monotonically from `a` to `b`, and each site's window
  `[base, base + need)` starts at or above the floor `lo` and ends by the pointer after the
  site's advance (`need ≤ k + advance`). A path that relies on a cell past the pointer it hands
  on cannot be a chain step (`RcChain.not_short`): nothing would oblige the builtin to have
  checked that cell. Branches that advance by different amounts are covered because the need is
  counted per path (`RcUses`);
* `RcChain.append` and `RcChain.call`: chains compose across sequencing, and across a call and
  its return (the callee's chain is spliced between the caller's halves). Branches need no
  rule: each executed path is one chain;
* `RcSegment.rcHyp_of_chain`: on a chain from the received pointer whose final pointer is at
  most the returned one, every site's `RcHyp` holds;
* `RcSegment.advance_val`: the pointer arithmetic in the field never wraps inside a segment;
* `Run.prefix` (`Casm/Deterministic.lean`): every state reached from the entry lies on the
  terminal run the AIR proves, so per-site premises along any prefix are premises along it.

`Refine/RcFlow.lean` shows that the compiled code's executions follow such a pointer, for
programs that pass a decidable certificate check (`rcValidB`), and derives every reachable
invocation's `RcHyp` from the one segment premise (`Annot.rc_of_segment`).
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- The AIR's range-check builtin contract on one execution: the segment from the received
pointer `start` to the returned pointer `stop` holds only values below `2^128`. -/
structure RcSegment (mem : Memory) (start stop : Nat) : Prop where
  /-- The builtin pointer never moves backwards. -/
  le : start ≤ stop
  /-- The returned pointer is a real address. -/
  bound : stop < 2 ^ 64
  /-- Every cell in the segment that holds a value holds one below `2^128`. -/
  valid : ∀ a, start ≤ a → a < stop → ∀ v, mem a = some v → v.val < 2 ^ 128

namespace RcSegment

variable {mem : Memory} {start stop : Nat}

/-- A segment restricts to any sub-window. -/
theorem sub (seg : RcSegment mem start stop) {start' stop' : Nat} (h₁ : start ≤ start')
    (h₂ : start' ≤ stop') (h₃ : stop' ≤ stop) : RcSegment mem start' stop' :=
  ⟨h₂, Nat.lt_of_le_of_lt h₃ seg.bound, fun a ha hb v hv => seg.valid a (by omega) (by omega) v hv⟩

/-- Any window inside the segment is range-checked. -/
theorem window (seg : RcSegment mem start stop) {p : Felt} {n : Nat} (h₁ : start ≤ p.val)
    (h₂ : p.val + n ≤ stop) : RcValid mem p n :=
  fun j hj v hv => seg.valid (p.val + j) (by omega) (by omega) v hv

/-- **One site.** A libfunc whose pointer argument reads `P`, with `k` cells already consumed
and `c.rcUses.eval mem s` more relied on by the path from `s`, has its range-check premise when
that window lies inside the segment. -/
theorem rcHyp (seg : RcSegment mem start stop) {s : Registers} {c : Compiled} {cell : CellRef}
    {k : Nat} {P : Felt} (hb : c.rcBase = some (cell, k)) (hr : cell.read mem s = some P)
    (lo : start ≤ P.val) (hi : P.val + k + c.rcUses.eval mem s ≤ stop) : RcHyp mem s c := by
  intro cell' k' hb' p hp
  rw [hb] at hb'
  cases hb'
  rw [hr] at hp
  cases hp
  exact seg.window lo (by omega)

/-- A libfunc that declares no range-check pointer has its premise outright. -/
theorem rcHyp_none {s : Registers} {c : Compiled} (hb : c.rcBase = none) : RcHyp mem s c := by
  intro cell k h
  rw [hb] at h
  cases h

/-- **No wrap.** Inside the segment, field addition on the pointer is natural addition. -/
theorem advance_val (seg : RcSegment mem start stop) {p : Felt} {n : Nat}
    (h : p.val + n ≤ stop) : (p + Felt.ofNat' n).val = p.val + n := by
  have hs := seg.bound
  have hp : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide
  have hn : (Felt.ofNat' n).val = n := by
    rw [Felt.val_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [Felt.val_add_of_lt (by omega), hn]

end RcSegment

/-- A range-check window: the cells `[base, base + need)` one site reads. -/
structure RcSite where
  /-- The pointer value the site reads through. -/
  base : Nat
  /-- How many cells from `base` the executed path relies on (`k + rcUses.eval`). -/
  need : Nat
  deriving DecidableEq, Repr

/-- The value-free shape of an execution's use of the range-check pointer, with floor `lo`:
the pointer goes from `a` to `b` monotonically, and each site's window starts at or above `lo`,
at or below the current pointer, and ends by the pointer after the site's advance. -/
inductive RcChain (lo : Nat) : Nat → List RcSite → Nat → Prop where
  /-- No sites: the pointer stays. -/
  | nil (a : Nat) : RcChain lo a [] a
  /-- A site reading `[base, base + need)` that then advances the pointer by `adv`. -/
  | site {a b : Nat} {xs : List RcSite} (base need adv : Nat) (hlo : lo ≤ base) (hle : base ≤ a)
      (hneed : base + need ≤ a + adv) (rest : RcChain lo (a + adv) xs b) :
      RcChain lo a (⟨base, need⟩ :: xs) b

namespace RcChain

variable {lo : Nat}

/-- **Monotone.** The pointer never moves backwards along a chain. -/
theorem le {a b : Nat} {xs : List RcSite} (h : RcChain lo a xs b) : a ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | site _ _ _ _ _ _ _ ih => omega

/-- **Sequence.** Chains compose end to end. -/
theorem append {a b c : Nat} {xs ys : List RcSite} (h : RcChain lo a xs b)
    (h' : RcChain lo b ys c) : RcChain lo a (xs ++ ys) c := by
  induction h with
  | nil => exact h'
  | site base need adv hlo hle hneed _ ih => exact .site base need adv hlo hle hneed (ih h')

/-- **Call and return.** The caller's chain up to the call, the callee's chain from the pointer
it receives to the pointer it returns, and the caller's chain from that returned pointer
compose into one chain. -/
theorem call {a p q r : Nat} {xs ys zs : List RcSite} (pre : RcChain lo a xs p)
    (callee : RcChain lo p ys q) (post : RcChain lo q zs r) :
    RcChain lo a (xs ++ ys ++ zs) r :=
  (pre.append callee).append post

/-- **Floor.** Lowering the floor keeps a chain. -/
theorem lower {lo' a b : Nat} {xs : List RcSite} (h : RcChain lo a xs b) (hlo : lo' ≤ lo) :
    RcChain lo' a xs b := by
  induction h with
  | nil => exact .nil _
  | site base need adv hl hle hneed _ ih => exact .site base need adv (by omega) hle hneed ih

/-- Every site's window lies between the floor and the chain's final pointer. -/
theorem within {a b : Nat} {xs : List RcSite} (h : RcChain lo a xs b) {x : RcSite}
    (hx : x ∈ xs) : lo ≤ x.base ∧ x.base + x.need ≤ b := by
  induction h with
  | nil => cases hx
  | site base need adv hlo _ hneed rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hlo, Nat.le_trans hneed rest.le⟩
    · exact ih hx

/-- **One libfunc step.** A site with pointer `P`, already consumed offset `k`, current
pointer `P + k` and a branch advance `u` no smaller than the cells that branch relies on is a
chain step. This is the per-branch usage law (`u ≥ uses`). -/
theorem invoke {b : Nat} {xs : List RcSite} {P k uses u : Nat} (hlo : lo ≤ P) (hu : uses ≤ u)
    (rest : RcChain lo (P + k + u) xs b) : RcChain lo (P + k) (⟨P, k + uses⟩ :: xs) b :=
  .site P (k + uses) u hlo (by omega) (by omega) rest

/-- **Short branches are rejected.** A site that relies on more cells than its branch
advances the pointer past cannot end a chain at that pointer: a branch that advances
`rcUses - 1` never certifies its window. -/
theorem not_short {a need adv : Nat} (h : adv < need) :
    ¬ RcChain lo a [⟨a, need⟩] (a + adv) := by
  intro hc
  have := (hc.within (List.mem_singleton.mpr rfl)).2
  simp only at this
  omega

end RcChain

namespace RcSegment

variable {mem : Memory} {start stop : Nat}

/-- **Whole executions.** On a chain from the received pointer whose final pointer is at most
the returned one, every site's window is range-checked. -/
theorem valid_of_chain (seg : RcSegment mem start stop) {a b : Nat} {xs : List RcSite}
    (h : RcChain start a xs b) (hb : b ≤ stop) {x : RcSite} (hx : x ∈ xs) {p : Felt}
    (hp : p.val = x.base) : RcValid mem p x.need := by
  have ⟨h₁, h₂⟩ := h.within hx
  exact seg.window (by omega) (by omega)

/-- **Whole executions, per libfunc.** Every libfunc site recorded on the chain has its
`RcHyp`. -/
theorem rcHyp_of_chain (seg : RcSegment mem start stop) {a b : Nat} {xs : List RcSite}
    (h : RcChain start a xs b) (hb : b ≤ stop) {s : Registers} {c : Compiled} {cell : CellRef}
    {k : Nat} {P : Felt} (hc : c.rcBase = some (cell, k)) (hr : cell.read mem s = some P)
    (hx : (⟨P.val, k + c.rcUses.eval mem s⟩ : RcSite) ∈ xs) : RcHyp mem s c := by
  have ⟨h₁, h₂⟩ := h.within hx
  exact seg.rcHyp hc hr h₁ (by simp only at h₂; omega)

end RcSegment

/-- Every state a run from `s` reaches after `m ≤ N` steps lies on any run of `N` steps from
`s`: the terminal run continues from it. Site premises along a prefix are therefore premises
along the terminal run. -/
theorem runOnPath {mem : Memory} {m N : Nat} {s u t : Registers} (hu : Run mem m s u)
    (ht : Run mem N s t) (hle : m ≤ N) : Run mem (N - m) u t :=
  hu.prefix ht hle

end HairyCairoSpec.Refine
