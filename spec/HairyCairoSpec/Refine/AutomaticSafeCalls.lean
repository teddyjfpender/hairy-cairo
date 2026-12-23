import HairyCairoSpec.Refine.AutomaticSafeRules
import HairyCairoSpec.Sierra.Libfuncs.System
import HairyCairoSpec.Sierra.Libfuncs.Storage
import HairyCairoSpec.Sierra.Libfuncs.Words
import HairyCairoSpec.Sierra.Libfuncs.Curve
import HairyCairoSpec.Sierra.Libfuncs.Guarantee

/-! # Safe rules for system calls, storage addresses, curves and guarantees

As in `AutomaticSafeRules`, each rule holds in every heap and for every permitted
outcome, with no premise about a builtin or a handler. So the answer of a system call
is a number of cells: the relation does not bound its gas or its data. -/

namespace HairyCairoSpec.Refine.TypedFlow.Safe

open HairyCairoSpec.Sierra

theorem word_of {n b : Nat} {v : Value} (h : (Shape.ty (scalar (.word b))).Valid n v) :
    ∃ x : Felt, v = [x] ∧ x.val < 2 ^ b := by
  obtain ⟨x, _, e, hx, t⟩ := takeCell (ts := []) (.cons h .nil)
  cases t
  cases e
  exact ⟨x, rfl, hx⟩

theorem three {v : Value} (h : v.length = 3) : ∃ x y z, v = [x, y, z] := by
  match v, h with
  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩

/-- A system call. Success returns the declared numbers of cells, failure one span. -/
def call (op : SystemCall) : SRule (syscallFrame op).atRun :=
  counted _ (1 :: 1 :: op.inputs) [1 :: 1 :: op.outputs, [1, 1, 2]] fun _ _ h => by
    obtain ⟨g, _, rfl, hg, h⟩ := lengths_cons h
    obtain ⟨p, args, rfl, hp, hargs⟩ := lengths_cons h
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hg
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hp
    refine ⟨⟨g, p, args, rfl, hargs⟩, ?_⟩
    rintro _ _ ⟨_, _, _, _, r, _, _, _, out, rfl, rfl⟩
    have len := out.2.2.1
    simp only [SystemCall.results, List.map_cons, List.length_cons, List.length_nil, len,
      SystemCall.widths, SystemCall.Reply.branch]
    split <;> rfl

/-- `storage_base_address_from_felt252`. -/
def storageBase : SRule (fun _ => Sierra.storageBase) := counted _ [1, 1] [[1, 1]] fun _ _ h => by
  obtain ⟨a, _, rfl, ha, h⟩ := lengths_cons h
  obtain ⟨b, rfl, hb⟩ := lengths_one h
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp ha
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hb
  exact ⟨⟨p, x, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩

/-- `ec_point_try_new_nz`. That the point is on the curve is not recorded. -/
def tryPoint : SRule (fun _ => Curve.tryNew) := counted _ [1, 1] [[2], []] fun _ _ h => by
  obtain ⟨a, _, rfl, ha, h⟩ := lengths_cons h
  obtain ⟨b, rfl, hb⟩ := lengths_one h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hb
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨_, _, _, ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩ <;> rfl⟩

/-- `ec_point_from_x_nz`. -/
def pointFromX : SRule (fun _ => Curve.fromX) := counted _ [1, 1] [[1, 2], [1]] fun _ _ h => by
  obtain ⟨a, _, rfl, ha, h⟩ := lengths_cons h
  obtain ⟨b, rfl, hb⟩ := lengths_one h
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp ha
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hb
  exact ⟨⟨p, x, rfl⟩, by rintro _ _ ⟨_, _, _, ⟨rfl, _, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩ <;> rfl⟩

/-- `ec_state_init`. -/
def newState : SRule Curve.init.atRun := counted _ [] [[3]] fun _ _ h => by
  cases lengths_nil h
  exact ⟨rfl, by rintro _ _ ⟨rfl, _, _, _, _, rfl, _⟩; rfl⟩

/-- `ec_state_add_mul`. -/
def addMul : SRule Curve.addMul.atRun := counted _ [1, 3, 1, 2] [[1, 3]] fun _ _ h => by
  obtain ⟨a, _, rfl, ha, h⟩ := lengths_cons h
  obtain ⟨b, _, rfl, hb, h⟩ := lengths_cons h
  obtain ⟨c, _, rfl, hc, h⟩ := lengths_cons h
  obtain ⟨d, rfl, hd⟩ := lengths_one h
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp ha
  obtain ⟨u, v, p, rfl⟩ := three hb
  obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hc
  obtain ⟨x, y, rfl⟩ := two hd
  exact ⟨⟨r, u, v, p, k, x, y, rfl⟩, by
    rintro _ _ ⟨rfl, _, _, _, _, _, _, _, _, _, _, rfl, _⟩; rfl⟩

/-- `ec_neg` and `ec_neg_nz`. -/
def negatePoint : SRule (fun _ => ecNeg) := counted _ [2] [[2]] fun _ _ h => by
  obtain ⟨a, rfl, ha⟩ := lengths_one h
  obtain ⟨x, y, rfl⟩ := two ha
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩

/-- `u128_to_u32_guarantees`. Before verification the limbs are any cells. -/
def splitWitness : SRule (fun _ => wordWitness) where
  inputs := [.ty (scalar (.word 128))]
  outputs := [[.cells 1, .cells 1, .cells 1, .cells 1]]
  valid _ _ _ _ h := by
    obtain ⟨_, rfl, hv⟩ := one h
    obtain ⟨x, rfl, hx⟩ := word_of hv
    refine ⟨⟨x, rfl, hx⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, _, _, _, _, rfl, _⟩
    exact ⟨_, rfl, .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))⟩

/-- `bounded_int_guarantee_verify` for a 32-bit limb. -/
def verifyLimb : SRule (fun _ => verifyU32) := counted _ [1, 1] [[1]] fun _ _ h => by
  obtain ⟨a, _, rfl, _, h⟩ := lengths_cons h
  obtain ⟨b, rfl, hb⟩ := lengths_one h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hb
  exact ⟨⟨a, x, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl, _⟩; rfl⟩

/-- `u128_guarantee_mul`. Before verification the product is any cells. -/
def productWitness : SRule (fun _ => mulWitness) where
  inputs := [.ty (scalar (.word 128)), .ty (scalar (.word 128))]
  outputs := [[.cells 1, .cells 1, .cells 4]]
  valid _ _ _ _ h := by
    cases h with | cons ha t =>
    obtain ⟨_, rfl, hb⟩ := one t
    obtain ⟨x, rfl, hx⟩ := word_of ha
    obtain ⟨y, rfl, hy⟩ := word_of hb
    refine ⟨⟨x, y, rfl, hx, hy⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, _, _, _, rfl⟩
    exact ⟨_, rfl, .cons rfl (.cons rfl (.cons rfl .nil))⟩

/-- `gas_reserve_create`. The reserve is only a cell: its amount is not recorded, so a
later `gas_reserve_utilize` has no safe rule. -/
def reserveGas : SRule (fun _ => gasReserveCreate) where
  inputs := [.cells 1, .gas 0, .ty (scalar (.word 128))]
  outputs := [[.cells 1, .gas 0, .cells 1], [.cells 1, .gas 0]]
  valid n small _ _ h := by
    replace small : n < 2 ^ 128 := small
    cases h with | cons hr t =>
    cases t with | cons hg t =>
    obtain ⟨_, rfl, hv⟩ := one t
    obtain ⟨rc, rfl⟩ := cell hr
    obtain ⟨g, rfl, hg⟩ := hg
    obtain ⟨y, rfl, hy⟩ := word_of hv
    refine ⟨⟨rc, g, y, rfl, by omega, hy⟩, ?_⟩
    rintro _ _ ⟨_, _, _, e, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;> cases e
    · refine ⟨_, rfl, .cons rfl (.cons ⟨_, rfl, ?_⟩ (.cons rfl .nil))⟩
      have := Nat.mod_le (g.val - y.val) PRIME
      rw [Felt.val_ofNat']
      omega
    · exact ⟨_, rfl, .cons rfl (.cons ⟨g, rfl, hg⟩ .nil)⟩

end HairyCairoSpec.Refine.TypedFlow.Safe
