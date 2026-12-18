import HairyCairoSpec.Sierra.Libfuncs.Dictionary

/-! # The dictionary squash protocol

Each output record summarizes a nonempty chain of input records. A
chain begins with zero and carries its most recent value through all
the updates of that key. The checked gaps are in record units, never
in cell units. An output group consumes one first-index cell, one
range-check cell per repeated access and one final slack cell.

The relation keeps every checked field equation, including the three
ways of proving order of two large keys. The natural address, segment
arena and range-check conditions are distinguished from these equations.
-/

namespace HairyCairoSpec.Sierra.Dictionary

/-- The exact three-cell layout of an access and of a summary record. -/
def Record (H : Heap) (p key previous value : Felt) : Prop :=
  H p.val = some key ∧ H (p.val+1) = some previous ∧ H (p.val+2) = some value

/-- A repeated-access loop. The indices are the first pointer, value
and RC, then the final pointer, value and RC, followed by the number
of additional accesses. The positive increments are checked as
gap-minus-one in the range-check segment. -/
inductive Trail (H : Heap) (key : Felt) :
    Felt → Felt → Felt → Felt → Felt → Felt → Nat → Prop where
  /-- No additional access for this key. -/
  | done {p x rc} : Trail H key p x rc p x rc 0
  /-- One checked forward gap and an access carrying the old value. -/
  | next {p x rc gap y last z endRc count} :
    H rc.val = some gap → Record H (p + (gap+1)*3) key x y →
    Trail H key (p + (gap+1)*3) y (rc+1) last z endRc count →
    Trail H key p x rc last z endRc (count+1)

/-- A single group, ending at the RC cell containing the slack. -/
def Group (H : Heap) (start endMinusOne key rc out slackRc : Felt) (r : Nat) : Prop :=
  ∃ idx first last final slack,
    H rc.val = some idx ∧ Record H (start + idx*3) key 0 first ∧
    Trail H key (start + idx*3) first (rc+1) last final slackRc r ∧
    H slackRc.val = some slack ∧ endMinusOne = slack + last ∧
    Record H out key 0 final

/-- Which comparison is executed on the way to the next distinct key. -/
inductive Comparison where
  /-- Difference-minus-one is charged to a single RC cell. -/
  | small
  /-- Two short arcs are checked. The first or second arc is omitted. -/
  | long
  /-- Two short arcs are checked. The third arc is omitted. -/
  | short
  deriving DecidableEq, Repr

/-- Steps through comparison and alignment, before pushing the last
two inner-call arguments. -/
def Comparison.steps : Comparison → Nat
  | .small => 10
  | .long => 25
  | .short => 23

/-- Cells allocated for comparison and alignment. -/
def Comparison.space : Comparison → Nat
  | .small => 7
  | _ => 20

/-- The equations for the checked pair of arcs. The two lengths are
constrained by their sum and product. -/
def Arcs (H : Heap) (rc a b : Felt) (route : Comparison) : Prop :=
  ∃ x y u v, H (rc.val+1) = some x ∧ H (rc.val+2) = some y ∧
    H (rc.val+3) = some u ∧ H (rc.val+4) = some v ∧
    let s := x + y * 3544607988759775765608368578435044694
    let t := u + v * 5316911983139663648412552867652567041
    a ≠ b ∧ ((route = .long ∧
      ((s+t = -a-1 ∧ s*t = (a-b)*(b+1)) ∨ (s+t = a+(-b-1) ∧ s*t = a*(-b-1)))) ∨
      (route = .short ∧ s+t = b ∧ s*t = a*(b-a)))

/-- Starting from the slack cell, either one or four more cells
constrain the next key. -/
def Ordered (H : Heap) (big rc a b nextRc : Felt) (route : Comparison) : Prop :=
  (big = 0 ∧ route = .small ∧ nextRc = rc+2 ∧
    ∃ gap, H (rc.val+1) = some gap ∧ b = gap+(a+1)) ∨
  (big ≠ 0 ∧ nextRc = rc+5 ∧ Arcs H rc a b route)

/-- Resource accounting extracted from an actual execution. -/
structure Usage where
  /-- Number of summary records. -/
  keys : Nat
  /-- Input accesses beyond the first access to each key. -/
  repeated : Nat
  /-- Actual VM steps. -/
  steps : Nat
  /-- Actual AP movement. -/
  space : Nat

/-- Total number of input records. -/
def Usage.count (u : Usage) := u.keys + u.repeated

/-- The deepest invocation of the recursive group processor. -/
def Usage.last (r : Nat) : Usage := ⟨1, r, 20 + 9*r, 13 + 7*r⟩

/-- Add a group and its comparison with the next key. -/
def Usage.push (r : Nat) (route : Comparison) (u : Usage) : Usage :=
  ⟨u.keys+1, u.repeated+r, u.steps+21+9*r+route.steps, u.space+15+7*r+route.space⟩

/-- A sequence of groups and all its comparison witnesses. -/
inductive Groups (H : Heap) (start endMinusOne big : Felt) :
    Felt → Felt → Felt → Felt → Felt → Usage → Prop where
  /-- Final key, returning the next RC and output pointers. -/
  | last {rc out key slackRc r} :
    Group H start endMinusOne key rc out slackRc r →
    Groups H start endMinusOne big rc out key (slackRc+1) (out+3) (.last r)
  /-- Current group and an ordered, nonempty suffix. -/
  | more {rc out key slackRc r key' nextRc route endRc stop used} :
    Group H start endMinusOne key rc out slackRc r →
    Ordered H big slackRc key key' nextRc route →
    Groups H start endMinusOne big nextRc (out+3) key' endRc stop used →
    Groups H start endMinusOne big rc out key endRc stop (.push r route used)

/-- Finalize exactly one registered dictionary, recording the start and
the terminal dictionary pointer at that arena index. -/
def Finalize (H : Heap) (rc arena last start : Felt) : Prop :=
  ∃ info count closed idx gap, 3 ≤ arena.val ∧
    H (arena.val-3) = some info ∧ H (arena.val-2) = some count ∧ H (arena.val-1) = some closed ∧
    H arena.val = some info ∧ H (arena.val+1) = some count ∧ H (arena.val+2) = some (closed+1) ∧
    H rc.val = some idx ∧ H (rc.val+1) = some gap ∧ count = gap + idx + 1 ∧
    H (info+idx*3).val = some start ∧ H ((info+idx*3).val+1) = some last ∧
    H ((info+idx*3).val+2) = some closed

/-- The empty path has no comparison. A short-key path range-checks
the first key before performing any access. -/
def Core (H : Heap) (rc start last endRc out stop : Felt) (u : Usage) : Prop :=
  (start = last ∧ endRc = rc ∧ out = stop ∧ u = ⟨0, 0, 7, 7⟩) ∨
  (start ≠ last ∧ ∃ big first nextRc v,
    ((big = 0 ∧ H rc.val = some first ∧ nextRc = rc+1) ∨ (big ≠ 0 ∧ nextRc = rc)) ∧
    Groups H start (last-1) big nextRc out first endRc stop v ∧
    last = Felt.ofNat' v.count * 3 + start ∧
    u = { v with steps := v.steps + (if big = 0 then 17 else 15), space := v.space + 15 })

/-- The raw protocol and its refund per repeated access. The fixed
overhead includes the caller and arena wrapper. -/
def Trace (H : Heap) (rc gas arena last endRc endGas endArena out stop : Felt) (u : Usage) : Prop :=
  u.space < 2 ^ 64 ∧ ∃ start v, Finalize H rc arena last start ∧ Core H (rc+2) start last endRc out stop v ∧
    endGas = gas + Felt.ofNat' v.repeated * 4050 ∧ endArena = arena+3 ∧
    u = { v with steps := v.steps + 36, space := v.space + 30 }

end HairyCairoSpec.Sierra.Dictionary

namespace HairyCairoSpec.Sierra

/-- An ordered dictionary summary in the actual write-once heap.
The pointer choice for the output is external. -/
def dictSquash : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ r g a d, vs = [[r], [g], [a], [d]]
    rel := fun b vs ws => b = 0 ∧ ∃ r g a d r' g' a' p q u,
      vs = [[r], [g], [a], [d]] ∧ ws = [[r'], [g'], [a'], [p, q]] ∧
      Dictionary.Trace H r g a d r' g' a' p q u }

end HairyCairoSpec.Sierra
