/-! # AP tracking control operations

These operations consume no values and issue no instruction. Revocation
reports an unknown AP change to the compiler even though the machine AP
is unchanged. This local contract does not model reference liveness.
-/

namespace HairyCairoSpec.Math.Tracking

/-- Local register and certificate effects. -/
def version := "hc-math/ap-tracking/v1"

/-- The three no-argument operations. -/
inductive Op where
  /-- Start tracking. -/
  | enable
  /-- Stop tracking. -/
  | disable
  /-- Forget the previously tracked change. -/
  | revoke
  deriving DecidableEq, Repr

/-- The Sierra generic ID of each operation. -/
def Op.name : Op → String
  | .enable => "enable_ap_tracking"
  | .disable => "disable_ap_tracking"
  | .revoke => "revoke_ap_tracking"

/-- The change exposed to the compiler at the fallthrough. -/
def Op.change : Op → Option Nat
  | .enable | .disable => some 0
  | .revoke => none

theorem reported (op : Op) :
    (op.change = none ↔ op = .revoke) ∧ (op.change = some 0 ↔ op ≠ .revoke) := by
  cases op <;> decide

/-- Final PC, AP, FP and instruction count. -/
def transfer (pc ap fp : Nat) : Nat × Nat × Nat × Nat := (pc, ap, fp, 0)

end HairyCairoSpec.Math.Tracking
