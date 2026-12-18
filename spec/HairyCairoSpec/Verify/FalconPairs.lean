import HairyCairoSpec.Verify.FalconPublic

/-! # The register layouts of the public SHAKE verifier

Model the 12 packed words plus the separate lane exchanged between the
release round functions. This includes the two distinct intermediate
orders, the special placement of lanes 14, 19 and 24, and the switch
at round 15. The operations use the same lane grouping as the published
Cairo functions. The proof compares them with the scalarized permutation
in FalconRounds. This is an arithmetic model of the source, with no
assumption about a particular message or state.
-/

namespace HairyCairoSpec.Verify.Falcon.Pairs

open Lane Rounds

/-- In each row the first and second pairs use the given columns, low
lane first. Column four is ordered by rows 0,1,2,r,g. -/
structure Layout where
  /-- Low column in each of the first five words. -/
  ul : Axis
  /-- High column in each of the first five words. -/
  uh : Axis
  /-- Low column in each of the next five words. -/
  vl : Axis
  /-- High column in each of the next five words. -/
  vh : Axis
  /-- Row paired with row two in the last column. -/
  r : Axis
  /-- Row held in the separate register. -/
  g : Axis
  deriving DecidableEq

/-- Boundary state used by both absorption and squeezing. -/
def publicLayout : Layout := ⟨0, 1, 2, 3, 3, 4⟩

/-- Intermediate output of rounds 0 through 14. -/
def stageOne : Layout := ⟨2, 0, 3, 1, 4, 3⟩

/-- Intermediate output of rounds 15 through 22. -/
def stageTwo : Layout := ⟨0, 2, 1, 3, 4, 3⟩

/-- Layout consumed by theta. -/
def incoming : Stage → Layout
  | .first => publicLayout
  | .one | .bridge => stageOne
  | .two | .last => stageTwo

/-- Layout produced by chi and iota. -/
def outgoing : Stage → Layout
  | .first | .one => stageOne
  | .bridge | .two => stageTwo
  | .last => publicLayout

/-- The packed register file. Natural components let us state the u128
bounds as theorems instead of truncating oversized values. -/
@[ext] structure Registers where
  /-- Slots 0 to 4. -/
  u : Axis → Nat
  /-- Slots 5 to 9. -/
  v : Axis → Nat
  /-- Slot 10. -/
  col4 : Nat
  /-- Slot 11. -/
  col14 : Nat
  /-- Slot 12. -/
  single : W64

/-- Store all 25 lanes using a selected order. -/
def save (l : Layout) (s : State) : Registers where
  u y := pair (s l.ul y) (s l.uh y)
  v y := pair (s l.vl y) (s l.vh y)
  col4 := pair (s 4 0) (s 4 1)
  col14 := pair (s 4 2) (s 4 l.r)
  single := s 4 l.g

/-- All twelve pairs fit a u128. The singleton fits a u64 by construction. -/
def Fits (z : Registers) : Prop :=
  (∀ y, z.u y < 2^128 ∧ z.v y < 2^128) ∧ z.col4 < 2^128 ∧ z.col14 < 2^128

/-- Every state stored in one of these layouts passes the width checks. -/
theorem save_fits (l : Layout) (s : State) : Fits (save l s) :=
  ⟨fun _ => ⟨pair_bound _ _, pair_bound _ _⟩, pair_bound _ _, pair_bound _ _⟩

private def splitPair (w : Nat) : W64 × W64 :=
  (BitVec.ofNat 64 (w % base), BitVec.ofNat 64 (w / base))

private theorem splitPair_eq (a b : W64) : splitPair (pair a b) = (a,b) := by
  rw [splitPair, (unpair _ _).1, (unpair _ _).2]
  simp

private def splitOne (a b c d : Axis) (u v : W64 × W64) (last : W64) (x : Axis) : W64 :=
  if x = a then u.1 else if x = b then u.2 else
  if x = c then v.1 else if x = d then v.2 else last

private abbrev Covers (a b c d e : Axis) : Prop :=
  ∀ x : Axis, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e

private theorem covers (p : Stage) :
    let l := incoming p
    Covers l.ul l.uh l.vl l.vh 4 ∧ Covers 0 1 2 l.r l.g ∧
      ((l.r = 3 ∧ l.g = 4) ∨ (l.r = 4 ∧ l.g = 3)) := by
  dsimp only [Covers]
  cases p <;> decide +kernel

private theorem split_one {a b c d e : Axis} (h : Covers a b c d e)
    (s : Axis → W64) (x : Axis) :
    splitOne a b c d (s a, s b) (s c, s d) (s e) x = s x := by
  unfold splitOne
  split
  · rename_i eq
    exact congrArg s eq.symm
  · rename_i h1
    split
    · rename_i eq
      exact congrArg s eq.symm
    · rename_i h2
      split
      · rename_i eq
        exact congrArg s eq.symm
      · rename_i h3
        split
        · rename_i eq
          exact congrArg s eq.symm
        · rename_i h4
          have last := ((((h x).resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4
          exact congrArg s last.symm

private def gather (l : Layout) (u v : Axis → W64 × W64) (c d : W64 × W64)
    (g : W64) : State := fun x y =>
  splitOne l.ul l.uh l.vl l.vh (u y) (v y) (splitOne 0 1 2 l.r c d g y) x

private theorem gather_eq (p : Stage) (s : State) :
    let l := incoming p
    gather l (fun y => (s l.ul y, s l.uh y)) (fun y => (s l.vl y, s l.vh y))
      (s 4 0, s 4 1) (s 4 2, s 4 l.r) (s 4 l.g) = s := by
  dsimp only
  funext x y
  rw [gather, split_one (covers p).2.1 (s 4)]
  exact split_one (covers p).1 (fun i => s i y) x

/-- Ordinary lane splitting, without an early rotation. -/
def restore (l : Layout) (z : Registers) : State :=
  gather l (fun y => splitPair (z.u y)) (fun y => splitPair (z.v y))
    (splitPair z.col4) (splitPair z.col14) z.single

/-- All three layouts exchange complete states. -/
theorem restore_save (p : Stage) (s : State) :
    restore (incoming p) (save (incoming p) s) = s := by
  simp only [restore, save, splitPair_eq]
  exact gather_eq p s

/-! ## The five column parities -/

private def xor5 (f : Axis → Nat) : Nat := f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 ^^^ f 4

private def fifth (z : Registers) : W64 :=
  let t := z.col4 ^^^ z.col14
  BitVec.ofNat 64 ((t / base ^^^ t % base) ^^^ z.single.toNat)

/-- Obtain all column parities using only two five-word XORs and the
one fold across the last column. -/
def columns (l : Layout) (z : Registers) : Axis → W64 :=
  splitOne l.ul l.uh l.vl l.vh (splitPair (xor5 z.u)) (splitPair (xor5 z.v)) (fifth z)

private theorem fifth_eq (p : Stage) (s : State) :
    fifth (save (incoming p) s) = parity s 4 := by
  simp only [fifth, save, parity_column, parity]
  rcases (covers p).2.2 with ⟨r,g⟩ | ⟨r,g⟩
  · rw [r,g]
    simp
  · rw [r,g]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.xor_assoc, BitVec.xor_comm (s 4 4) (s 4 3), ← BitVec.xor_assoc]

/-- The high and low slots route to the right columns in all phases. -/
theorem columns_eq (p : Stage) (s : State) :
    columns (incoming p) (save (incoming p) s) = parity s := by
  funext x
  rw [columns, fifth_eq]
  simp only [xor5, save, pair_xor, splitPair_eq]
  exact split_one (covers p).1 (parity s) x

/-! ## Packed theta corrections -/

private def twoDeltas (c : Axis → W64) (x y : Axis) : Nat :=
  pair (c (x+4)) (c (y+4)) ^^^ (rotPair (c (x+1)).toNat (c (y+1)).toNat).val

private theorem two_deltas (s : State) (x y : Axis) :
    twoDeltas (parity s) x y = pair (delta s x) (delta s y) := by
  rw [twoDeltas, pair_rotation, pair_xor]
  rfl

private def lastDelta (c : Axis → W64) : W64 :=
  c 3 ^^^ BitVec.ofNat 64 (rotOne (c 0).toNat)

private theorem last_delta (s : State) : lastDelta (parity s) = delta s 4 := by
  rw [lastDelta, rot_one (parity s 0).isLt, rotate_val, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rfl

private def duplicate (w : W64) : Nat := w.toNat * 0x10000000000000001

private theorem duplicate_eq (w : W64) : duplicate w = pair w w := duplicate_lane _

private def update (flip : Bool) (w d : Nat) : Nat :=
  w ^^^ (if flip then 0xffffffffffffffffffffffffffffffff - d else d)

private theorem update_eq (flip : Bool) (a b c d : W64) :
    update flip (pair a b) (pair c d) =
      pair (a ^^^ toggle flip c) (b ^^^ toggle flip d) := by
  cases flip <;>
    simp only [update, toggle, Bool.false_eq_true, ite_false, ite_true, pair_not, pair_xor]

private def update14 (p : Stage) (w d : Nat) : Nat :=
  if p = .first then
    let z := splitPair (w ^^^ d)
    pair (~~~z.1) z.2
  else update (decide (p = .last)) w d

private theorem last_flags (p : Stage) :
    thetaFlip p 4 2 = (if p = .first then true else decide (p = .last)) ∧
    thetaFlip p 4 (incoming p).r = decide (p = .last) ∧
    thetaFlip p 4 (incoming p).g = decide (p = .first) := by
  cases p <;> decide +kernel

private theorem update14_eq (p : Stage) (a b d : W64) :
    update14 p (pair a b) (pair d d) =
      pair (a ^^^ toggle (thetaFlip p 4 2) d)
        (b ^^^ toggle (thetaFlip p 4 (incoming p).r) d) := by
  rw [(last_flags p).1, (last_flags p).2.1]
  by_cases h : p = .first
  · have different : p ≠ .last := by rw [h]; decide
    simp only [update14, ite_eq_left h, ite_true, pair_xor, splitPair_eq,
      BitVec.not_xor_right, toggle, decide_eq_false different, Bool.false_eq_true, ite_false]
  · rw [update14, ite_eq_right h, ite_eq_right h, update_eq]

private def updateLast (p : Stage) (w d : W64) : W64 :=
  if p = .first then ~~~(w ^^^ d) else w ^^^ d

private theorem updateLast_eq (p : Stage) (a d : W64) :
    updateLast p a d = a ^^^ toggle (thetaFlip p 4 (incoming p).g) d := by
  rw [(last_flags p).2.2]
  by_cases h : p = .first
  · rw [updateLast, ite_eq_left h, BitVec.not_xor_right, decide_eq_true h]
    simp only [toggle, ite_true]
  · rw [updateLast, ite_eq_right h, decide_eq_false h]
    simp only [toggle, Bool.false_eq_true, ite_false]

private theorem mask_pairs (p : Stage) :
    let l := incoming p
    (∀ y, thetaFlip p l.ul y = thetaFlip p l.uh y) ∧
    (∀ y, thetaFlip p l.vl y = thetaFlip p l.vh y) ∧
    thetaFlip p 4 0 = false ∧ thetaFlip p 4 1 = false := by
  cases p <;> decide +kernel

/-- The two row corrections use one packed rotate-by-one each. The
remaining correction is duplicated for slots 10 and 11. In column four
the first round complements the low half of slot 11 and the singleton. -/
def thetaRegisters (p : Stage) (z : Registers) : Registers :=
  let l := incoming p
  let c := columns l z
  let du := twoDeltas c l.ul l.uh
  let dv := twoDeltas c l.vl l.vh
  let d := lastDelta c
  { u := fun y => update (thetaFlip p l.ul y) (z.u y) du
    v := fun y => update (thetaFlip p l.vl y) (z.v y) dv
    col4 := z.col4 ^^^ duplicate d
    col14 := update14 p z.col14 (duplicate d)
    single := updateLast p z.single d }

/-- Scalar theta result just before the carry split and single rotation. -/
def corrected (p : Stage) (s : State) : State :=
  fun x y => s x y ^^^ toggle (thetaFlip p x y) (delta s x)

/-- Every packed update, including both masks of the two last-column pairs,
produces exactly the declared scalar corrections. -/
theorem theta_registers (p : Stage) (s : State) :
    thetaRegisters p (save (incoming p) s) = save (incoming p) (corrected p s) := by
  obtain ⟨u,v,c,d⟩ := mask_pairs p
  simp only [thetaRegisters, columns_eq, two_deltas, last_delta, duplicate_eq]
  apply Registers.ext
  · funext y
    simp only [save, corrected, update_eq, u]
  · funext y
    simp only [save, corrected, update_eq, v]
  · simp only [save, corrected, pair_xor, c, d, toggle, Bool.false_eq_true, ite_false]
  · simp only [save, corrected, update14_eq]
  · simp only [save, corrected, updateLast_eq]

/-! ## The two turns hidden in the lane splits -/

private def turnBack (p : Stage) (x y : Axis) : Bool :=
  early (firstSchedule p) x y == 63

private theorem upper_only (p : Stage) :
    (∀ y, turnBack p (incoming p).ul y = false) ∧
    (∀ y, turnBack p (incoming p).vl y = false) ∧
    (∀ y, turnBack p 4 y = false) := by
  cases p <;> decide +kernel

private def splitAt (carry : Bool) (w : Nat) : W64 × W64 :=
  if carry then
    let z := splitCarry w
    (BitVec.ofNat 64 z.1, BitVec.ofNat 64 z.2)
  else splitPair w

private theorem split_at (a b : W64) (carry : Bool) :
    splitAt carry (pair a b) = (a, if carry then b.rotateLeft 63 else b) := by
  cases carry <;>
    simp only [splitAt, Bool.false_eq_true, ite_true, ite_false, pair_carry, splitPair_eq,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Split the selected pair at bit 65 instead of bit 64. In the first
round this is u0, then v0 during stage one and u2 during stage two. -/
def readPairs (p : Stage) (z : Registers) : State :=
  let l := incoming p
  gather l (fun y => splitAt (turnBack p l.uh y) (z.u y))
    (fun y => splitAt (turnBack p l.vh y) (z.v y))
    (splitPair z.col4) (splitPair z.col14) z.single

private def afterCarry (p : Stage) (s : State) : State :=
  fun x y => if turnBack p x y then (s x y).rotateLeft 63 else s x y

private theorem read_pairs (p : Stage) (s : State) :
    readPairs p (save (incoming p) s) = afterCarry p s := by
  obtain ⟨u,v,last⟩ := upper_only p
  have h := gather_eq p (afterCarry p s)
  simp only [afterCarry, u, v, last, Bool.false_eq_true, ite_false] at h
  simp only [readPairs, save, split_at, splitPair_eq]
  exact h

private def turnForward (n : Nat) (w : W64) : W64 :=
  if n = 1 then BitVec.ofNat 64 (rotOne w.toNat) else w

private theorem no_turn (a : W64) : a.rotateLeft 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem small_turn {n : Nat} (hn : n = 0 ∨ n = 1 ∨ n = 63) (w : W64) :
    turnForward n (if n == 63 then w.rotateLeft 63 else w) = w.rotateLeft n := by
  rcases hn with rfl | rfl | rfl
  · simp [turnForward, no_turn]
  · have one : ((1 : Nat) == 63) = false := by decide
    simp only [turnForward, one, Bool.false_eq_true, ite_false, ite_true, rot_one w.isLt,
      rotate_val, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp [turnForward]

private theorem early_angles (p : Stage) : ∀ x y,
    let n := early (firstSchedule p) x y
    n = 0 ∨ n = 1 ∨ n = 63 := by
  cases p <;> decide +kernel

/-- Finish the split with the forward turn in rotl1_lane_and_pair or
rotl1_pair_split. This scalar operation acts on one lane only. -/
def unpackTheta (p : Stage) (z : Registers) : State := fun x y =>
  turnForward (early (firstSchedule p) x y) (readPairs p z x y)

/-- Exact state entering the release rho schedule. -/
theorem unpack_theta (p : Stage) (s : State) :
    unpackTheta p (thetaRegisters p (save (incoming p) s)) = thetaStep p s := by
  funext x y
  rw [unpackTheta, theta_registers, read_pairs]
  rw [afterCarry, turnBack, small_turn (early_angles p x y), corrected, thetaStep]

/-! ## The individual rotate operations after theta -/

private def lookup (first : Bool) (x y : Axis) : Nat × Nat :=
  ((if first then rhoPi1 else rhoPi2)[x.val + 5*y.val]?).getD (25,64)

private theorem divisors (first : Bool) : ∀ x y,
    let n := (lookup first x y).2
    n = 0 ∨ (n, 2^(64-n)) ∈ rotConstants := by
  cases first <;> decide +kernel

private def rotateBy (w : W64) (n : Nat) : W64 :=
  if n = 0 then w else BitVec.ofNat 64 (w.toNat % 2^(64-n) * 2^n + w.toNat / 2^(64-n))

private theorem rotate_by (w : W64) (n : Nat) (h : n = 0 ∨ (n, 2^(64-n)) ∈ rotConstants) :
    rotateBy w n = w.rotateLeft n := by
  by_cases z : n = 0
  · subst n
    exact (no_turn w).symm
  · have entry := h.resolve_left z
    rw [rotateBy, ite_eq_right z, (rot_constants w.isLt entry).2,
        rotate_val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Read the named lane and implement each nonzero rotation with the
divisor, remainder, multiplication and addition of the release helpers. -/
def rhoCalls (p : Stage) (s : State) : State := fun x y =>
  let r := lookup (firstSchedule p) x y
  rotateBy (s ⟨r.1 % 5, Nat.mod_lt _ (by decide)⟩
    ⟨r.1 / 5 % 5, Nat.mod_lt _ (by decide)⟩) r.2

/-- Every used rotation distance has the required release divisor. -/
theorem rho_calls (p : Stage) (s : State) : rhoCalls p s = rhoStep p s := by
  funext x y
  rw [rhoCalls]
  dsimp only
  rw [rotate_by _ _ (divisors (firstSchedule p) x y)]
  rfl

/-! ## Packed chi writes

A pair of output cells shares one bitwise selector. The two source
cells in each lane are its next two neighbors on the same row. Slot 11
uses the alternate selector for rows 2 and 4 at intermediate boundaries.
-/

private inductive Selector where
  | standard
  | even
  | odd
  | alternate
  deriving DecidableEq

private def choose (p : Stage) (x y : Axis) : Selector :=
  if decide (p = .last) then .standard
  else if x == 0 || x == 2 then .even
  else if x == 1 || x == 3 then .odd
  else if special y then .alternate else .standard

private def one : Selector → W64 → W64 → W64 → W64
  | .standard, a,b,c => chi a b c
  | .even, a,b,c => a ^^^ (b ||| c)
  | .odd, a,b,c => a ^^^ (b &&& c)
  | .alternate, a,b,c => a ^^^ (b ||| ~~~c)

private def two : Selector → Nat → Nat → Nat → Nat
  | .standard, a,b,c => packedChi a b c
  | .even, a,b,c => a ^^^ (b ||| c)
  | .odd, a,b,c => a ^^^ (b &&& c)
  | .alternate, a,b,c => a ^^^ (b ||| (0xffffffffffffffffffffffffffffffff - c))

private theorem two_eq (kind : Selector) (a b c d e f : W64) :
    two kind (pair a b) (pair c d) (pair e f) =
      pair (one kind a c e) (one kind b d f) := by
  cases kind <;>
    simp only [one, two, pair_chi, pair_not, pair_or, pair_and, pair_xor]

private theorem one_if (p : Prop) [Decidable p] (t f : Selector) (a b c : W64) :
    one (if p then t else f) a b c = if p then one t a b c else one f a b c := by
  split <;> rfl

private theorem select_lane (p : Stage) (s : State) (x y : Axis) :
    chiStep p s x y = one (choose p x y) (s x y) (s (x+1) y) (s (x+2) y) := by
  simp only [choose, one_if]
  simp only [one]
  rfl

private def firstSelector (p : Stage) : Selector :=
  if p = .last then .standard else .even

private def secondSelector (p : Stage) : Selector :=
  if p = .last then .standard else .odd

private def columnSelector (p : Stage) : Selector :=
  if p = .last then .standard else .alternate

private theorem selections (p : Stage) :
    let l := outgoing p
    (∀ y, choose p l.ul y = firstSelector p) ∧
    (∀ y, choose p l.uh y = firstSelector p) ∧
    (∀ y, choose p l.vl y = secondSelector p) ∧
    (∀ y, choose p l.vh y = secondSelector p) ∧
    choose p 4 0 = .standard ∧ choose p 4 1 = .standard ∧
    choose p 4 2 = columnSelector p ∧ choose p 4 l.r = columnSelector p ∧
    choose p 4 l.g = .standard := by
  cases p <;> decide +kernel

private def writeTwo (mode : Selector) (s : State) (x y x' y' : Axis) : Nat :=
  two mode (pair (s x y) (s x' y')) (pair (s (x+1) y) (s (x'+1) y'))
    (pair (s (x+2) y) (s (x'+2) y'))

/-- Arithmetic of the four chi routines. The final row is evaluated
alongside the first four, since its append only reads its own five lanes. -/
def chiRegisters (p : Stage) (s : State) : Registers :=
  let l := outgoing p
  { u := fun y => writeTwo (firstSelector p) s l.ul y l.uh y
    v := fun y => writeTwo (secondSelector p) s l.vl y l.vh y
    col4 := writeTwo .standard s 4 0 4 1
    col14 := writeTwo (columnSelector p) s 4 2 4 l.r
    single := chi (s 4 l.g) (s 0 l.g) (s 1 l.g) }

/-- All 13 register values are exactly the next layout of the scalar
chi result. In particular, slots 10 and 11 pair different rows. -/
theorem chi_registers (p : Stage) (s : State) :
    chiRegisters p s = save (outgoing p) (chiStep p s) := by
  obtain ⟨ul,uh,vl,vh,a,b,c,d,g⟩ := selections p
  apply Registers.ext
  · funext y
    simp only [chiRegisters, writeTwo, two_eq, save, select_lane, ul, uh]
  · funext y
    simp only [chiRegisters, writeTwo, two_eq, save, select_lane, vl, vh]
  · simp only [chiRegisters, writeTwo, two_eq, save, select_lane, a, b]
  · simp only [chiRegisters, writeTwo, two_eq, save, select_lane, c, d]
  · simp only [chiRegisters, save, select_lane, g, one,
      show (4 + 1 : Axis) = 0 by decide, show (4 + 2 : Axis) = 1 by decide]

/-- Apply the release's packed constant to slot zero. -/
def inject (rc : Nat) (z : Registers) : Registers :=
  { z with u := fun y => if y = 0 then z.u y ^^^ rc else z.u y }

private theorem injection_layout (p : Stage) (rc : W64) :
    stored p rc = pair (if (outgoing p).ul = 0 then rc else 0)
      (if (outgoing p).uh = 0 then rc else 0) := by
  cases p <;> rfl

private theorem xor_if (a b : W64) (p : Prop) [Decidable p] :
    a ^^^ (if p then b else 0) = if p then a ^^^ b else a := by
  split
  · rfl
  · exact BitVec.xor_zero

private theorem rest_nonzero (p : Stage) : (outgoing p).vl ≠ 0 ∧ (outgoing p).vh ≠ 0 := by
  cases p <;> decide +kernel

private theorem inject_save (p : Stage) (rc : W64) (s : State) :
    inject (stored p rc) (save (outgoing p) s) = save (outgoing p) (iota rc s) := by
  obtain ⟨vl,vh⟩ := rest_nonzero p
  have h4 : (4 : Axis) ≠ 0 := by decide
  apply Registers.ext
  · funext y
    by_cases h : y = 0
    · subst y
      simp only [inject, save, injection_layout, iota, ite_true, and_true, pair_xor, xor_if]
    · simp [inject, save, iota, h]
  · funext y
    simp [inject, save, iota, vl, vh]
  · simp [inject, save, iota, h4]
  · simp [inject, save, iota, h4]
  · simp [inject, save, iota, h4]

/-- A release round on the registers in the current layout. Only the
rho/chi interface is expanded to 25 independent lanes. -/
def executeRound (p : Stage) (rc : Nat) (z : Registers) : Registers :=
  inject rc (chiRegisters p (rhoCalls p (unpackTheta p (thetaRegisters p z))))

/-- A register round agrees with the scalarized release round at all
positions when the constant occupies its declared half. -/
theorem execute_round (p : Stage) (rc : W64) (s : State) :
    executeRound p (stored p rc) (save (incoming p) s) =
      save (outgoing p) (releaseRound p (stored p rc) s) := by
  rw [executeRound, unpack_theta, rho_calls, chi_registers, inject_save, releaseRound, iota_step]

/-! ## Simulating the register exchange at every round boundary -/

/-- Layout after n executed rounds. -/
def layout : Nat → Layout
  | 0 => publicLayout
  | n+1 => outgoing (phase n)

private theorem adjacent : ∀ n : Fin 24, layout n.val = incoming (phase n.val) := by
  decide +kernel

/-- Execute n release rounds directly on the 13 registers. -/
def execute : Nat → Registers → Registers
  | 0, z => z
  | n+1, z => executeRound (phase n) (packedAt n) (execute n z)

/-- Register contents at any intermediate boundary, including the
two transitions into the second layout and back to the public one. -/
theorem execute_eq (n : Nat) (h : n ≤ 24) (s : State) :
    execute n (save publicLayout s) = save (layout n) (releaseN n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have order : layout n = incoming (phase n) := adjacent ⟨n,h⟩
    have align : packedAt n =
        stored (phase n) ((standardAt n).rotateLeft (orientation (n+1))) :=
      constant_alignment ⟨n,h⟩
    rw [execute, ih (by omega), order, layout, releaseN, align, execute_round]

/-- No intermediate boundary relies on truncating a pair to u128. -/
theorem execute_fits (n : Nat) (h : n ≤ 24) (s : State) :
    Fits (execute n (save publicLayout s)) := by
  rw [execute_eq n h]
  exact save_fits _ _

/-- The complete packed call returns in the public layout. -/
def permute (s : State) : State :=
  restore publicLayout (execute 24 (save publicLayout s))

/-- Equality with the release lane model over all 1600 bits. -/
theorem permute_eq (s : State) : permute s = Rounds.release s := by
  rw [permute, execute_eq 24 (Nat.le_refl _), show layout 24 = publicLayout by decide +kernel]
  exact restore_save .first (releaseN 24 s)

/-- Equality with 24 conventional rounds using the independently
generated rotation and injection tables. -/
theorem reference_eq (s : State) : permute s = Tables.generated 24 s :=
  (permute_eq s).trans (Tables.release_eq s)

/-- Feed all 13 register values back after each permutation. -/
def implementation : Sampling.Squeeze := Sponge.squeeze permute

/-- No hypothesis about the absorbed state, number of Keccak calls,
or statistical properties of the output stream is required here. -/
theorem stream_eq : Sampling.SameStream implementation Public.reference :=
  Sponge.squeeze_eq reference_eq

/-- Public verification down to the 13-register permutation model.
The direct path accepts exactly the standard predicate. A successful
body has exactly one accepted extension, and the hint path requires
the canonical product suffix. No retry limit is assumed. -/
theorem submission (hash : Felt) (key body : List Felt) :
    (Public.DirectSHAKE implementation hash key body ↔ Public.Standard hash key body) ∧
    (Public.DirectSHAKE implementation hash key body ↔ Public.UniqueExtension implementation hash key body) ∧
    (∀ sig, Public.HintedSHAKE implementation hash key sig ↔ Public.StandardHinted hash key sig) :=
  ⟨Public.direct_iff stream_eq hash key body, Public.unique_extension_iff stream_eq hash key body,
    Public.hinted_iff stream_eq hash key⟩

end HairyCairoSpec.Verify.Falcon.Pairs
