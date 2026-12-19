import HairyCairoSpec.Host.ERC20

/-! # Checked storage footprints for arbitrary token batches

Resolve each logical path once conceptually, in its own contract. Verify
separation only for this finite batch, including any initial funded slot.
The resolver is a parameter. No property of an address hash is assumed.
-/

namespace HairyCairoSpec.Host.Token.Footprint
open Cells

/-- Contract and logical path, before assigning the two storage cells. -/
abbrev Key := Nat × Slot

/-- Low-limb address in the contract's storage. -/
abbrev Resolve := Nat → Slot → Nat

/-- Each primitive uses at most one stored amount. -/
def keys : Instr → List Key
  | .check .. | .log .. => []
  | .debit t a _ | .credit t a _ => [(t, .balance a)]
  | .spend t a c _ | .set t a c _ => [(t, .allowance a c)]

/-- The caller may add paths to observe, but cannot omit an access. -/
def paths (p : List (Nat × Action)) (extra : List Key := []) : List Key :=
  (extra ++ p.flatMap fun row => (lower row.2).flatMap keys).eraseDups

/-- Project exactly the enumerated paths. -/
def layout (f : Resolve) (ks : List Key) : Layout :=
  ⟨f, fun t k => decide ((t, k) ∈ ks)⟩

/-- Every cell is below the exclusive bound. Repeated reads of the same
path and reuse in a different contract are permitted. -/
def safe (limit : Nat) (f : Resolve) (ks : List Key) : Bool :=
  ks.all fun a => f a.1 a.2 + 1 < limit && ks.all fun b =>
    decide (a.1 ≠ b.1 ∨ a.2 = b.2 ∨
      f a.1 a.2 + 1 < f b.1 b.2 ∨ f b.1 b.2 + 1 < f a.1 a.2)

variable {limit : Nat} {f : Resolve} {ks : List Key}

theorem separate (ok : safe limit f ks) : (layout f ks).Separate := by
  intro t a b ha hb ne
  simp only [layout, decide_eq_true_eq] at ha hb
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (t,a) ha)
  have pair := of_decide_eq_true (List.all_eq_true.mp row.2 (t,b) hb)
  exact (pair.resolve_left (fun h => h rfl)).resolve_left ne

theorem bounded (ok : safe limit f ks) (t : Nat) (k : Slot) (h : (layout f ks).listed t k) :
    f t k + 1 < limit := by
  simp only [layout, decide_eq_true_eq] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (t,k) h)).1

theorem covers (f : Resolve) (p : List (Nat × Action)) (extra : List Key) :
    Covers (layout f (paths p extra)) p := by
  intro a ha i hi
  have mem : ∀ k ∈ keys i, k ∈ paths p extra := by
    intro k hk
    apply List.mem_eraseDups.mpr
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a, ha, List.mem_flatMap.mpr ⟨i, hi, hk⟩⟩)
  cases i <;> simp [keys, live, layout] at mem ⊢ <;> exact mem

/-- Check both limbs separately. A noncanonical low limb can otherwise
decode to the same natural as a carry into the high limb. -/
def canonical (s : State) (f : Resolve) (ks : List Key) : Bool :=
  ks.all fun a =>
    s.mem a.1 (f a.1 a.2) < 2^128 && s.mem a.1 (f a.1 a.2 + 1) < 2^128

theorem valid {s : State} (ok : canonical s f ks) : (view (layout f ks) s).Valid := by
  have small (t : Nat) (k : Slot) : read (layout f ks) s t k < 2^256 := by
    by_cases h : (t,k) ∈ ks
    · have limbs := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (t,k) h)
      have lo : s.mem t (f t k) < 2^128 := of_decide_eq_true limbs.1
      have hi : s.mem t (f t k + 1) < 2^128 := of_decide_eq_true limbs.2
      simp only [Cells.read, layout, decide_eq_true_eq, h, ite_true]
      omega
    · simp [Cells.read, layout, h]
  exact ⟨fun t a => small t (.balance a), fun t a b => small t (.allowance a b)⟩

/-- The address is outside the two cells for every listed path of this asset. -/
def Outside (l : Layout) (u q : Nat) : Prop :=
  ∀ t k, l.listed t k → u ≠ t ∨ (q ≠ l.base t k ∧ q ≠ l.base t k + 1)

private theorem run_frame {l : Layout} {u q : Nat} (far : Outside l u q)
    (s : State) (code : List Instr) (cover : ∀ i ∈ code, live l i)
    {r : State} (ok : run l s code = .ok r) : r.mem u q = s.mem u q := by
  induction code generalizing s with
  | nil => simp only [run, Except.ok.injEq] at ok; rw [ok]
  | cons i tail ih =>
    have head := cover _ (.head _)
    have next := fun s => ih s (fun j h => cover j (.tail _ h))
    cases i <;> simp only [run] at ok
    · split at ok
      · contradiction
      exact next _ ok
    · split at ok
      · contradiction
      exact (next _ ok).trans (frame _ _ _ _ _ _ _ (far _ _ head))
    · split at ok
      · exact (next _ ok).trans (frame _ _ _ _ _ _ _ (far _ _ head))
      contradiction
    · exact (next _ ok).trans (frame _ _ _ _ _ _ _ (far _ _ head))
    · split at ok
      · contradiction
      split at ok
      · exact next _ ok
      exact (next _ ok).trans (frame _ _ _ _ _ _ _ (far _ _ head))
    · exact (next _ ok).trans rfl

/-- Frame property over raw storage, including internal failure and exhaustion. -/
theorem untouched {l : Layout} {u q : Nat} (far : Outside l u q) (prior s : State)
    (p : List (Nat × Action)) (g : Nat) (cover : Covers l p) (same : s.mem u q = prior.mem u q) :
    (execute l prior (compile p) s g).world.mem u q = prior.mem u q := by
  induction p generalizing s g with
  | nil => exact same
  | cons a tail ih =>
    obtain ⟨fee,a⟩ := a
    simp only [compile, List.map_cons, execute]
    split
    · cases h : run l s (lower a) with
      | error => rfl
      | ok next =>
        exact ih next _ (fun b hb => cover b (.tail _ hb))
          ((run_frame far s _ (cover _ (.head _)) h).trans same)
    · rfl

/-- Run only after checking the entire batch. An invalid footprint is
distinct from a transaction that executes and reverts. -/
def checked (limit : Nat) (f : Resolve) (s : State) (p : List (Nat × Action))
    (g : Nat) (extra : List Key := []) : Option Result :=
  let ks := paths p extra
  if safe limit f ks && canonical s f ks then
    some (execute (layout f ks) s (compile p) s g)
  else none

/-- A returned receipt fixes the complete logical action result and the
contents of every other physical cell. Any failure restores all storage. -/
theorem sound {s : State} {p : List (Nat × Action)} {g : Nat} {extra : List Key}
    {r : Result} (ok : checked limit f s p g extra = some r) :
    let l := layout f (paths p extra)
    observe l r = batch step (view l s) p (view l s) g ∧
    (∀ u q, Outside l u q → r.world.mem u q = s.mem u q) ∧
    (r.failure ≠ none → r.world = s) := by
  simp only [checked] at ok
  split at ok
  · rename_i checks
    obtain ⟨sep, limbs⟩ := Bool.and_eq_true_iff.mp checks
    cases ok
    exact ⟨execute_correct (separate sep) _ _ _ _ (valid limbs) (covers _ _ _),
      fun _ _ far => untouched far _ _ _ _ (covers _ _ _) rfl, raw_rollback _ _ _ _ _⟩
  · contradiction

/-- Issuance at an arbitrary holder, with all token cells initially empty.
The original holder remains in the projection even for an empty batch. -/
theorem issued (limit : Nat) (f : Resolve) (t owner : Nat) (n : Amount)
    (p : List (Nat × Action)) (g : Nat)
    (ok : safe limit f (paths p [(t, .balance owner)])) :
    let l := layout f (paths p [(t, .balance owner)])
    let s := write l ERC20.empty t (.balance owner) n.val
    let r := execute l s (compile p) s g
    observe l r = batch step (funded t owner n) p (funded t owner n) g ∧
    Supply (observe l r).world t n.val ∧
    (∀ u q, Outside l u q → r.world.mem u q = 0) := by
  let l := layout f (paths p [(t, .balance owner)])
  let s := write l ERC20.empty t (.balance owner) n.val
  have sep : l.Separate := separate ok
  have liveOwner : l.listed t (.balance owner) := by simp [l, layout, paths]
  have init : view l s = funded t owner n := by
    simp only [s, view, funded, Ledger.mk.injEq]
    refine ⟨?_, ?_, rfl⟩
    · funext u a
      rw [read_write sep ERC20.empty _ _ liveOwner]
      simp [Cells.read, ERC20.empty]
    · funext u a b
      rw [read_write sep ERC20.empty _ _ liveOwner]
      simp [Cells.read, ERC20.empty]
  have v : (view l s).Valid := by rw [init]; exact funded_valid ..
  have cover : Covers l p := covers _ _ _
  refine ⟨?_, Cells.supply sep s p g t n.val v cover ?_, fun u q far => ?_⟩
  · exact (execute_correct sep s s p g v cover).trans (by rw [init])
  · rw [init]; exact funded_supply ..
  · exact (untouched far s s p g cover rfl).trans (frame _ _ _ _ _ _ _ (far _ _ liveOwner))

/-- Wallet authorization and ordered calls use the same derived working set. -/
theorem authorized (limit : Nat) (f : Resolve) (s : State) (w : Wallet) (votes : List Nat)
    (calls : List (Nat × Request)) (g : Nat)
    (ok : safe limit f (paths (account w.address calls)))
    (limbs : canonical s f (paths (account w.address calls))) :
    let l := layout f (paths (account w.address calls))
    observe l (wallet l s w votes calls g) = invoke w votes calls (view l s) g :=
  wallet_correct (separate ok) s w votes calls g (valid limbs) (covers _ _ _)

private theorem sameRun {l m : Layout} (base : l.base = m.base) (s : State)
    (code : List Instr) (left : ∀ i ∈ code, live l i) (right : ∀ i ∈ code, live m i) :
    run l s code = run m s code := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have next := fun s => ih s (fun j h => left j (.tail _ h)) (fun j h => right j (.tail _ h))
    have a := left _ (.head _)
    have b := right _ (.head _)
    cases i <;> simp only [live] at a b <;>
      simp only [run, Cells.read, a, b, ite_true, allow, write, base, next]

private theorem sameExecution {l m : Layout} (base : l.base = m.base)
    (p : List (Nat × Action)) (prior s : State) (g : Nat) (left : Covers l p) (right : Covers m p) :
    execute l prior (compile p) s g = execute m prior (compile p) s g := by
  induction p generalizing s g with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨fee,a⟩ := a
    have h := sameRun base s _ (left _ (.head _)) (right _ (.head _))
    simp only [compile, List.map_cons, execute, h]
    split
    · cases run m s (lower a) with
      | error => rfl
      | ok next => exact ih next _ (fun j hj => left j (.tail _ hj)) (fun j hj => right j (.tail _ hj))
    · rfl

/-- A successful preflight fixes the raw result for any larger ledger
using the same address resolution. Extra observations need their own
separation and validity evidence before interpreting the larger view. -/
theorem extend {s : State} {p : List (Nat × Action)} {g : Nat} {extra : List Key}
    {r : Result} (ok : checked limit f s p g extra = some r) (l : Layout)
    (base : f = l.base) (cover : Covers l p) :
    r = execute l s (compile p) s g := by
  simp only [checked] at ok
  split at ok
  · cases ok
    exact sameExecution base _ _ _ _ (covers _ _ _) cover
  · contradiction

/-- Conservation in a wider valid ledger, including balances never
accessed in this batch. No zero balance assumption on other holders. -/
theorem widerSupply {s : State} {p : List (Nat × Action)} {g : Nat} {extra : List Key}
    {r : Result} (ok : checked limit f s p g extra = some r) (l : Layout)
    (base : f = l.base) (cover : Covers l p) (sep : l.Separate) (v : (view l s).Valid)
    (t total : Nat) (initial : Supply (view l s) t total) :
    Supply (observe l r).world t total := by
  rw [extend ok l base cover]
  exact Cells.supply sep s p g t total v cover initial

end HairyCairoSpec.Host.Token.Footprint
