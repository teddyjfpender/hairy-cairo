import HairyCairoSpec.Verify.FalconLane

/-! # Scalarized schedule of the public Falcon SHAKE permutation

The OpenZeppelin Cairo 4.0.1 release uses two internal packed layouts.
After expanding the paired operations, it also carries rotated and
complemented lanes across rounds. This module compares that 24-round
schedule with the ordinary Keccak-f[1600] round equations.

The statement is over every 25-lane input, independently of a public
message or how many rate blocks will be read. The arithmetic identities
for lowering pairs and rotations to lanes are in FalconLane. The schedule
here is a transcription. Binding the source and compiled instructions to
that transcription remains a separate obligation.
-/

namespace HairyCairoSpec.Verify.Falcon.Rounds

open Lane

/-- Coordinates in the 5 × 5 Keccak state. -/
abbrev Axis := Fin 5

/-- Lane at column x and row y has linear index x + 5y. -/
abbrev State := Axis → Axis → W64

/-- Which lanes are carried in complemented form. -/
abbrev Mask := Axis → Axis → Bool

/-- Round boundaries at which the release switches the order of the packed
pairs, its rotation offsets, or the set of complemented lanes. -/
inductive Stage where
  /-- Round 0. -/
  | first
  /-- Rounds 1 to 14. -/
  | one
  /-- Round 15 uses the first rho schedule and the second pair order. -/
  | bridge
  /-- Rounds 16 to 22. -/
  | two
  /-- Round 23. -/
  | last
  deriving DecidableEq

/-- Flip all 64 bits of a lane when its complement flag is set. -/
def toggle (flag : Bool) (w : W64) : W64 := if flag then ~~~w else w

/-- Apply the lane complements of one layout. -/
def paint (m : Mask) (s : State) : State := fun x y => toggle (m x y) (s x y)

/-- Uniformly rotate every lane. -/
def turn (k : Nat) (s : State) : State := fun x y => (s x y).rotateLeft k

private theorem toggle_twice (p q : Bool) (a : W64) :
    toggle p (toggle q a) = toggle (p ^^ q) a := by
  cases p <;> cases q
  · rfl
  · rfl
  · rfl
  · exact BitVec.not_not

private theorem xor_toggles (p q : Bool) (a b : W64) :
    toggle p a ^^^ toggle q b = toggle (p ^^ q) (a ^^^ b) := by
  cases p <;> cases q
  · rfl
  · exact BitVec.not_xor_right.symm
  · exact BitVec.not_xor_left.symm
  · change ~~~a ^^^ ~~~b = a ^^^ b
    rw [← BitVec.not_xor_left, ← BitVec.not_xor_right, BitVec.not_not]

private theorem rotate_at (a : W64) (k i : Nat) (hi : i < 64) :
    (a.rotateLeft k).getLsbD i = a.getLsbD ((64 + i - k%64) % 64) := by
  rw [BitVec.getLsbD_rotateLeft]
  split
  · exact congrArg a.getLsbD (by omega)
  · rw [decide_eq_true hi, Bool.true_and]
    exact congrArg a.getLsbD (by omega)

/-- Sequential rotations add, including turns which cross a word boundary. -/
theorem rotate_sum (a : W64) (i j : Nat) :
    (a.rotateLeft i).rotateLeft j = a.rotateLeft (i+j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [rotate_at _ j _ hk, rotate_at a i _ (Nat.mod_lt _ (by decide : 0 < 64)),
      rotate_at a (i+j) _ hk]
  exact congrArg a.getLsbD (by omega)

private theorem rotate_multiple (a : W64) {k : Nat} (h : k % 64 = 0) :
    a.rotateLeft k = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotate_at a k i hi]
  exact congrArg a.getLsbD (by omega)

private theorem rotate_xor (a b : W64) (k : Nat) :
    (a ^^^ b).rotateLeft k = a.rotateLeft k ^^^ b.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotate_at _ _ _ hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotate_at _ _ _ hi, rotate_at _ _ _ hi]

private theorem rotate_and (a b : W64) (k : Nat) :
    (a &&& b).rotateLeft k = a.rotateLeft k &&& b.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotate_at _ _ _ hi, BitVec.getLsbD_and, BitVec.getLsbD_and,
      rotate_at _ _ _ hi, rotate_at _ _ _ hi]

private theorem rotate_not (a : W64) (k : Nat) :
    (~~~a).rotateLeft k = ~~~(a.rotateLeft k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotate_at _ _ _ hi, BitVec.getLsbD_not, BitVec.getLsbD_not,
      decide_eq_true hi, decide_eq_true (Nat.mod_lt _ (by decide : 0 < 64)),
      rotate_at _ _ _ hi]

private theorem rotate_toggle (p : Bool) (a : W64) (k : Nat) :
    (toggle p a).rotateLeft k = toggle p (a.rotateLeft k) := by
  cases p
  · rfl
  · exact rotate_not a k

/-! ## Theta, including the absorb-fused entry and the final cleanup -/

/-- XOR of a whole column. -/
def parity (s : State) (x : Axis) : W64 :=
  s x 0 ^^^ s x 1 ^^^ s x 2 ^^^ s x 3 ^^^ s x 4

/-- Standard neighboring-column correction. -/
def delta (s : State) (x : Axis) : W64 :=
  parity s (x+4) ^^^ (parity s (x+1)).rotateLeft 1

/-- Standard theta. -/
def theta (s : State) : State := fun x y => s x y ^^^ delta s x

private def parityMask (m : Mask) (x : Axis) : Bool :=
  m x 0 ^^ m x 1 ^^ m x 2 ^^ m x 3 ^^ m x 4

private def deltaMask (m : Mask) (x : Axis) : Bool :=
  parityMask m (x+4) ^^ parityMask m (x+1)

private theorem delta_paint (m : Mask) (s : State) (x : Axis) :
    delta (paint m s) x = toggle (deltaMask m x) (delta s x) := by
  simp only [delta, parity, paint, xor_toggles, rotate_toggle, deltaMask, parityMask]

private theorem theta_turn (k : Nat) (s : State) (x y : Axis) :
    theta (turn k s) x y = (theta s x y).rotateLeft k := by
  have turnParity (j : Axis) : parity (turn k s) j = (parity s j).rotateLeft k := by
    simp only [parity, turn, rotate_xor]
  have turnDelta : delta (turn k s) x = (delta s x).rotateLeft k := by
    rw [delta, turnParity, turnParity, delta, rotate_xor, rotate_sum, rotate_sum,
        Nat.add_comm k 1]
  rw [theta, turnDelta, theta, rotate_xor]
  rfl

/-- The standard boundary orientation, with no complements. -/
def plain : Mask := fun _ _ => false

/-- Columns 2 and 4 after pi come from rows 2 and 4 before pi. -/
def special (i : Axis) : Bool := i == 2 || i == 4

/-- At each internal boundary column 0 and three positions of column
4 are complemented. -/
def internalMask : Mask := fun x y => x == 0 || (x == 4 && !special y)

/-- Only the initial theta receives a state in the standard layout. -/
def inputMask : Stage → Mask
  | .first => plain
  | _ => internalMask

/-- Only the final chi emits a state in the standard layout. -/
def outputMask : Stage → Mask
  | .last => plain
  | _ => internalMask

/-- Extra complements in absorb_round and the three theta variants.
The high and low halves of a pair use the same delta flag. The separate
last-column operations are included here. -/
def thetaFlip : Stage → Mask
  | .first => fun _ y => special y
  | .last => fun x y => x == 1 || x == 3 || (x == 4 && special y)
  | _ => fun x y =>
    if x == 0 || x == 2 then special y
    else if x == 1 || x == 3 then !special y else false

private def beforeRho : Stage → Mask
  | .last => plain
  | _ => fun _ y => special y

/-- The two published rho schedules differ in the placement of the
adjusted rotations and in the increment to the global orientation. -/
def firstSchedule : Stage → Bool
  | .two | .last => false
  | _ => true

/-- Two positions have already turned by one bit during theta. One
turns forward in rotl1_lane_and_pair or rotl1_pair_split. The other
turns back in split_pair_carry or rotl1_pair_split. -/
def early (first : Bool) (x y : Axis) : Nat :=
  let pos := x.val + 5 * y.val
  if first then
    if pos == 10 then 1 else if pos == 1 then 63 else 0
  else
    if pos == 16 then 1 else if pos == 12 then 63 else 0

/-- Scalarized theta, including the two rotations embedded in the splits. -/
def thetaStep (p : Stage) (s : State) : State := fun x y =>
  (s x y ^^^ toggle (thetaFlip p x y) (delta s x)).rotateLeft (early (firstSchedule p) x y)

private theorem theta_mask (p : Stage) :
    ∀ x y, (inputMask p x y ^^ (thetaFlip p x y ^^ deltaMask (inputMask p) x)) =
      beforeRho p x y := by
  cases p <;> decide +kernel

/-- Every variant gives standard theta with exactly the declared
complements, the previous rotation, and the two early turns. -/
theorem theta_step (p : Stage) (s : State) (k : Nat) (x y : Axis) :
    thetaStep p (paint (inputMask p) (turn k s)) x y =
      toggle (beforeRho p x y)
        ((theta s x y).rotateLeft (k + early (firstSchedule p) x y)) := by
  rw [thetaStep, delta_paint, paint, toggle_twice, xor_toggles, theta_mask, rotate_toggle]
  change toggle _ ((theta (turn k s) x y).rotateLeft _) = _
  rw [theta_turn, rotate_sum]

/-! ## Rho and pi

The standard table is indexed by input lane. The two release tables are
indexed by output lane. Each entry names the source position and the
rotation still to be done after theta.
-/

/-- Standard Keccak rotation offsets in x + 5y order. -/
def rhoOffsets : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
   41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- Source and remaining rotation in rho_pi_stage1. -/
def rhoPi1 : List (Nat × Nat) :=
  [(0,62), (6,42), (12,41), (18,19), (24,12),
   (3,26), (9,18), (10,0), (16,43), (22,59),
   (1,0), (7,4), (13,23), (19,6), (20,16),
   (4,25), (5,34), (11,8), (17,13), (23,54),
   (2,60), (8,53), (14,37), (15,39), (21,0)]

/-- Source and remaining rotation in rho_pi. -/
def rhoPi2 : List (Nat × Nat) :=
  [(0,20), (6,0), (12,0), (18,41), (24,34),
   (3,48), (9,40), (10,23), (16,0), (22,17),
   (1,21), (7,26), (13,45), (19,28), (20,38),
   (4,47), (5,56), (11,30), (17,35), (23,12),
   (2,18), (8,11), (14,59), (15,61), (21,22)]

private def index (x y : Axis) : Nat := x.val + 5 * y.val

private def coordinate (i : Nat) : Axis := ⟨i%5, Nat.mod_lt _ (by decide)⟩

private def sourceX (x y : Axis) : Axis := x + 3 * y

/-- The inverse indexing expression reads the right source for every
destination of the standard map (a,b) ↦ (b,2a+3b). -/
theorem pi_order : ∀ x y : Axis, 2 * sourceX x y + 3 * x = y := by decide +kernel

private def offsetAt (x y : Axis) : Nat :=
  (rhoOffsets[index x y]?).getD 64

/-- Ordinary rho rotations followed by pi. -/
def rhoPi (s : State) : State := fun x y =>
  (s (sourceX x y) x).rotateLeft (offsetAt (sourceX x y) x)

private def path (first : Bool) (x y : Axis) : Nat × Nat :=
  ((if first then rhoPi1 else rhoPi2)[index x y]?).getD (25, 64)

/-- Net extra rotation per round, measured modulo 64. -/
def advance (first : Bool) : Nat := if first then 62 else 20

private theorem paths (first : Bool) : ∀ x y,
    let r := path first x y
    r.1 < 25 ∧ r.2 < 64 ∧ offsetAt (sourceX x y) x < 64 ∧
    coordinate r.1 = sourceX x y ∧ coordinate (r.1 / 5) = x ∧
    (early first (sourceX x y) x + r.2) % 64 =
      (offsetAt (sourceX x y) x + advance first) % 64 := by
  cases first <;> decide +kernel

/-- Release rho and pi after the early rotations in the lane splits. -/
def rhoStep (p : Stage) (s : State) : State := fun x y =>
  let r := path (firstSchedule p) x y
  (s (coordinate r.1) (coordinate (r.1 / 5))).rotateLeft r.2

private def beforeChi (p : Stage) : Mask := fun x y => beforeRho p (sourceX x y) x

private theorem combined_rotation (a : W64) (k h r t d : Nat)
    (ok : (h+r)%64 = (t+d)%64) :
    (a.rotateLeft (k+h)).rotateLeft r = (a.rotateLeft t).rotateLeft (k+d) := by
  rw [rotate_sum, rotate_sum]
  have eq : (k+h+r)%64 = (t+(k+d))%64 := by omega
  rw [← BitVec.rotateLeft_mod_eq_rotateLeft, eq, BitVec.rotateLeft_mod_eq_rotateLeft]

/-- On all 25 lanes, pi takes the correct source and the early and
late rotations combine into the standard rotation plus one uniform turn. -/
theorem rho_step (p : Stage) (s : State) (k : Nat) :
    rhoStep p (thetaStep p (paint (inputMask p) (turn k s))) =
      paint (beforeChi p) (turn (k + advance (firstSchedule p)) (rhoPi (theta s))) := by
  funext x y
  obtain ⟨_, _, _, col, row, shift⟩ := paths (firstSchedule p) x y
  simp only [rhoStep, col, row, theta_step, rotate_toggle]
  unfold paint beforeChi turn rhoPi
  exact congrArg (toggle _) (combined_rotation _ _ _ _ _ _ shift)

/-! ## Chi

Both pair orders use the same per-lane selections. The paired OR and
AND operations and the repeated final column have independent proofs
in Lane.pair_chi_or, Lane.pair_chi_and and Lane.pair_chi_column.
-/

/-- Standard row-wise chi. -/
def rows (s : State) : State := fun x y => chi (s x y) (s (x+1) y) (s (x+2) y)

private def select (last : Bool) (x : Axis) (alternate : Bool) (a b c : W64) : W64 :=
  if last then chi a b c
  else if x == 0 || x == 2 then a ^^^ (b ||| c)
  else if x == 1 || x == 3 then a ^^^ (b &&& c)
  else if alternate then a ^^^ (b ||| ~~~c)
  else chi a b c

private def switchBit (flag a : Bool) : Bool := if flag then !a else a

private def chiBit (a b c : Bool) : Bool := a ^^ (!b && c)

private def selectBit (last : Bool) (x : Axis) (alt a b c : Bool) : Bool :=
  if last then chiBit a b c
  else if x == 0 || x == 2 then a ^^ (b || c)
  else if x == 1 || x == 3 then a ^^ (b && c)
  else if alt then a ^^ (b || !c)
  else chiBit a b c

private theorem select_table (p : Stage) : ∀ (x y : Axis) (a b c : Bool),
    selectBit (decide (p = .last)) x (special y)
      (switchBit (beforeChi p x y) a) (switchBit (beforeChi p (x+1) y) b)
      (switchBit (beforeChi p (x+2) y) c) =
      switchBit (outputMask p x y) (chiBit a b c) := by
  cases p <;> decide +kernel

private theorem read_if (p : Prop) [Decidable p] (a b : W64) (i : Nat) :
    (if p then a else b).getLsbD i = if p then a.getLsbD i else b.getLsbD i := by
  split <;> rfl

/-- Scalarized chi for each output position, including the final row. -/
def chiStep (p : Stage) (s : State) : State := fun x y =>
  select (decide (p = .last)) x (special y) (s x y) (s (x+1) y) (s (x+2) y)

/-- Each release chi transforms its input masks to precisely the masks
required at the next boundary, without changing the underlying result. -/
theorem chi_step (p : Stage) (s : State) :
    chiStep p (paint (beforeChi p) s) = paint (outputMask p) (rows s) := by
  funext x y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have table := select_table p x y ((s x y).getLsbD i) ((s (x+1) y).getLsbD i)
    ((s (x+2) y).getLsbD i)
  simp only [selectBit, switchBit, chiBit] at table
  simp only [chiStep, paint, rows, select, toggle, chi, read_if, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
  exact table

private theorem rows_turn (k : Nat) (s : State) :
    rows (turn k s) = turn k (rows s) := by
  funext x y
  simp only [rows, turn, chi, rotate_xor, rotate_and, rotate_not]

/-! ## Packed iota

The first 15 constants target the upper lane of (2,0), the next eight
target the lower lane of (0,2), and the final one targets (0,1). The
other lane must stay unchanged in all three cases.
-/

/-- Ordinary iota injects one constant only at the origin. -/
def iota (rc : W64) (s : State) : State := fun x y =>
  if x = 0 ∧ y = 0 then s x y ^^^ rc else s x y

private def highConstant : Stage → Bool
  | .first | .one => true
  | _ => false

private def neighbor : Stage → Axis
  | .last => 1
  | _ => 2

/-- Desired placement in the actual 128-bit round constant. -/
def stored (p : Stage) (rc : W64) : Nat :=
  if highConstant p then pair 0 rc else pair rc 0

private def unpack (w : Nat) : W64 × W64 :=
  (BitVec.ofNat 64 (w % base), BitVec.ofNat 64 (w / base))

private theorem unpack_pair (a b : W64) : unpack (pair a b) = (a,b) := by
  rw [unpack, (unpair _ _).1, (unpair _ _).2]
  simp

private def writePair (s : State) (j : Axis) (a b : W64) : State := fun x y =>
  if x = 0 ∧ y = 0 then a else if x = j ∧ y = 0 then b else s x y

private theorem write_pair (s : State) (j : Axis) (rc : W64) :
    writePair s j (s 0 0 ^^^ rc) (s j 0) = iota rc s := by
  funext x y
  unfold writePair iota
  split
  · rename_i h
    rw [h.1, h.2]
  · split
    · rename_i h
      rw [h.1, h.2]
    · rfl

/-- The actual XOR on the first 128-bit pair, with the two results
routed back to their separate lanes. -/
def iotaStep (p : Stage) (rc : Nat) (s : State) : State :=
  let j := neighbor p
  if highConstant p then
    let z := unpack (pair (s j 0) (s 0 0) ^^^ rc)
    writePair s j z.2 z.1
  else
    let z := unpack (pair (s 0 0) (s j 0) ^^^ rc)
    writePair s j z.1 z.2

private theorem xor_zero_lane (a : W64) : a ^^^ (0 : W64) = a := BitVec.xor_zero

/-- The packed XOR has no effect on the neighboring lane. -/
theorem iota_step (p : Stage) (rc : W64) (s : State) :
    iotaStep p (stored p rc) s = iota rc s := by
  cases h : highConstant p <;>
    simp only [iotaStep, stored, h, Bool.false_eq_true, ite_false, ite_true, pair_xor,
      unpack_pair, xor_zero_lane, write_pair]

private theorem iota_paint (m : Mask) (k : Nat) (rc : W64) (s : State) :
    iota (rc.rotateLeft k) (paint m (turn k s)) = paint m (turn k (iota rc s)) := by
  funext x y
  simp only [iota, paint, turn]
  split
  · rw [rotate_xor]
    cases m x y
    · rfl
    · exact BitVec.not_xor_left.symm
  · rfl

/-- Reference round in theta, rho, pi, chi, iota order. -/
def standardRound (rc : W64) (s : State) : State := iota rc (rows (rhoPi (theta s)))

/-- Release round in the current layout, using the packed constant. -/
def releaseRound (p : Stage) (rc : Nat) (s : State) : State :=
  iotaStep p rc (chiStep p (rhoStep p (thetaStep p s)))

/-- A release round implements one standard round for all incoming states
and orientations whenever its constant is in the correct position. -/
theorem round_correct (p : Stage) (rc : W64) (s : State) (k : Nat) :
    let k' := k + advance (firstSchedule p)
    releaseRound p (stored p (rc.rotateLeft k')) (paint (inputMask p) (turn k s)) =
      paint (outputMask p) (turn k' (standardRound rc s)) := by
  dsimp only
  rw [releaseRound, iota_step, rho_step, chi_step, rows_turn, iota_paint, standardRound]

/-! ## All 24 public round constants and the schedule transitions -/

/-- Standard Keccak-f[1600] round constants, least significant bit first. -/
def standardConstants : List Nat :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- ROUND_CONSTANTS as 128-bit numbers in release order. -/
def packedConstants : List Nat :=
  [0x40000000000000000000000000000000, 0x20000000000008080000000000000000,
   0x2a000000000002020000000000000000, 0x800000008000800000000000000000,
   0x22c00000000000200000000000000000, 0x100000000800000000000000000000,
   0x2060000000200020000000000000000, 0x80098000000000000000000000000000,
   0x228000000000000000000000000000, 0x88000000000000000000000000000,
   0x2002400000002000000000000000000, 0xa00000000800000000000000000,
   0x2022c0000000200000000000000000, 0x8b8000000000000000000000000,
   0x20226000000000000000000000000, 0x800380000000, 0x28000000000008, 0x8080, 0x800a0000000,
   0xa800000008000, 0x800080818, 0x8080800000, 0x100000000800, 0x8000000080008008]

/-- The five call sites in run_rounds. -/
def phase (n : Nat) : Stage :=
  if n = 0 then .first else if n < 15 then .one else if n = 15 then .bridge
  else if n < 23 then .two else .last

/-- Total extra rotation after n completed rounds. -/
def orientation : Nat → Nat
  | 0 => 0
  | n+1 => orientation n + advance (firstSchedule (phase n))

/-- Complement convention between completed rounds. -/
def boundary (n : Nat) : Mask :=
  if 0 < n ∧ n < 24 then internalMask else plain

/-- Representation of a standard state after n completed rounds. -/
def encodeState (n : Nat) (s : State) := paint (boundary n) (turn (orientation n) s)

/-- The ordinary 64-bit injection for round n. -/
def standardAt (n : Nat) : W64 := BitVec.ofNat 64 ((standardConstants[n]?).getD 0)

/-- The literal 128-bit injection at the release call site for round n. -/
def packedAt (n : Nat) : Nat := (packedConstants[n]?).getD 0

/-- Both literal tables have exactly 24 entries and every entry fits
the corresponding width. -/
theorem tables_complete :
    standardConstants.length = 24 ∧ packedConstants.length = 24 ∧
    standardConstants.all (fun c => decide (c < 2^64)) = true ∧
    packedConstants.all (fun c => decide (c < 2^128)) = true := by decide +kernel

/-- The release constants have exactly the cumulative rotation and
pair placement required by iota_step, including rounds 15 and 23. -/
theorem constant_alignment : ∀ n : Fin 24,
    packedAt n.val = stored (phase n.val) ((standardAt n.val).rotateLeft (orientation (n.val+1))) :=
  by decide +kernel

private theorem transitions : ∀ n : Fin 24,
    (∀ x y, boundary n.val x y = inputMask (phase n.val) x y) ∧
    (∀ x y, boundary (n.val+1) x y = outputMask (phase n.val) x y) := by
  decide +kernel

/-- One step with the actual constant and incoming and outgoing layouts. -/
theorem step (n : Nat) (h : n < 24) (s : State) :
    releaseRound (phase n) (packedAt n) (encodeState n s) =
      encodeState (n+1) (standardRound (standardAt n) s) := by
  have enter : boundary n = inputMask (phase n) :=
    funext fun x => funext ((transitions ⟨n,h⟩).1 x)
  have leave : boundary (n+1) = outputMask (phase n) :=
    funext fun x => funext ((transitions ⟨n,h⟩).2 x)
  have rc : packedAt n = stored (phase n) ((standardAt n).rotateLeft (orientation (n+1))) :=
    constant_alignment ⟨n,h⟩
  rw [encodeState, encodeState, enter, leave, rc, orientation]
  exact round_correct (phase n) (standardAt n) s (orientation n)

/-- The first n rounds in standard order. -/
def standardN : Nat → State → State
  | 0, s => s
  | n+1, s => standardRound (standardAt n) (standardN n s)

/-- The first n rounds of the scalarized packed implementation. -/
def releaseN : Nat → State → State
  | 0, s => s
  | n+1, s => releaseRound (phase n) (packedAt n) (releaseN n s)

private theorem unencoded (n : Nat) (clean : boundary n = plain)
    (angle : orientation n % 64 = 0) (s : State) : encodeState n s = s := by
  funext x y
  rw [encodeState, clean, paint, turn, rotate_multiple _ angle]
  rfl

/-- Simulation at every intermediate state, for every input. -/
theorem prefix_eq (n : Nat) (h : n ≤ 24) (s : State) :
    releaseN n s = encodeState n (standardN n s) := by
  induction n with
  | zero => exact (unencoded 0 rfl (by decide) s).symm
  | succ n ih =>
    rw [releaseN, standardN, ih (by omega)]
    exact step n h _

/-- The final boundary has no remaining orientation change. -/
theorem restored (s : State) : encodeState 24 s = s :=
  unencoded 24 rfl (by decide +kernel) s

/-- Standard Keccak-f[1600] modeled with 24 ordinary rounds. -/
def standard (s : State) : State := standardN 24 s

/-- The scalarized release permutation including the special first,
transition and final rounds. -/
def release (s : State) : State := releaseN 24 s

/-- The full schedule emits exactly the standard state. The comparison
covers all 1600 bits, including the capacity carried to the next squeeze. -/
theorem permutation_eq (s : State) : release s = standard s :=
  (prefix_eq 24 (Nat.le_refl _) s).trans (restored _)

end HairyCairoSpec.Verify.Falcon.Rounds
