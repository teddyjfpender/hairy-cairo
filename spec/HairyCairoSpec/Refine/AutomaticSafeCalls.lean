import HairyCairoSpec.Refine.AutomaticSafeRules
import HairyCairoSpec.Sierra.Libfuncs.System
import HairyCairoSpec.Sierra.Libfuncs.Storage
import HairyCairoSpec.Sierra.Libfuncs.Words
import HairyCairoSpec.Sierra.Libfuncs.Curve
import HairyCairoSpec.Sierra.Libfuncs.Guarantee

/-! # Safe rules for system calls, storage addresses, curves and guarantees

The unconditional syscall rule checks cell counts. A separate storage rule
requires an explicit gas bound for replies, on both branches. Neither rule
assumes the contents of storage. -/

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

/-- The two storage frames in the Starknet ABI. -/
def storageOps : List SystemCall :=
  [⟨"StorageRead", [1, 1], [1]⟩, ⟨"StorageWrite", [1, 1, 1], []⟩]

/-- A host obligation for one operation with these specific operands.
The System pointer selects the request. Cover every address admitted by
the field-pointer relation, including an address reached by wraparound. -/
def StorageReply (sem : ExecSem) (vs : List Value) (H : RunContext) : Prop :=
  ∀ op ∈ storageOps, sem = (syscallFrame op).atRun →
    ∀ g ptr args, vs = [g] :: [ptr] :: args → ∀ a r,
      op.Address ptr a → op.InputAt H.heap a g args → op.OutputAt H.heap a r →
      r.gas.val ≤ g.val

/-- All storage operations reachable from this entry and its actual input.
Both success and error replies must respect the gas counter. An occurrence
of a selector in unrelated data or program code is insufficient. -/
def StorageGas (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Value) : Prop :=
  ∀ op ∈ storageOps, ∀ ⦃j W args brs g ptr xs⦄, Prefix P H i V j W →
    P j = some (.invoke (syscallFrame op).atRun args brs) →
    W.get args = some ([g] :: [ptr] :: xs) → ∀ a r,
    op.Address ptr a → op.InputAt H.heap a g xs → op.OutputAt H.heap a r →
    r.gas.val ≤ g.val

/-- Apply the condition at the reachable invocation given to a local rule. -/
theorem StorageGas.onPrefixes {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
    (h : StorageGas P H i V) : OnPrefixes StorageReply P H i V := by
  intro j W sem args brs vs path code values op supported same g ptr xs operands
  subst sem vs
  exact h op supported path code values

/-- With an explicit storage-gas condition, slack survives a storage syscall.
No other syscall is allowed to use this rule. -/
def storageCall (op : SystemCall) (supported : op ∈ storageOps) (a : Nat) :
    RuleUnder StorageReply (syscallFrame op).atRun where
  inputs := .gas a :: .cells 1 :: op.inputs.map .cells
  outputs := [.gas a :: .cells 1 :: op.outputs.map .cells, [.gas a, .cells 1, .cells 2]]
  valid n small vs H law h := by
    cases h with | cons hg hs =>
    obtain ⟨g, rfl, bound⟩ := hg
    obtain ⟨pre, post⟩ := (call op).valid n small _ H (.cons (show [g].length = 1 from rfl) hs)
    refine ⟨pre, ?_⟩
    intro b ys rel
    obtain ⟨ts, hb, typed⟩ := post b ys rel
    obtain ⟨_, ptr, args, place, reply, eq, address, req, ans, rfl, rfl⟩ := rel
    cases eq
    have kept := law op supported rfl g ptr args rfl place reply address req ans
    have gas : Shape.Valid n (.gas a) [reply.gas] := ⟨_, rfl, by omega⟩
    by_cases flag : reply.flag = 0
    · simp [call, counted, SystemCall.Reply.branch, flag] at hb
      subst ts
      cases typed with | cons _ tail => exact ⟨_, by simp [SystemCall.Reply.branch, flag], .cons gas tail⟩
    · simp [call, counted, SystemCall.Reply.branch, flag] at hb
      subst ts
      cases typed with | cons _ tail => exact ⟨_, by simp [SystemCall.Reply.branch, flag], .cons gas tail⟩

/-- A base plus a field offset is one cell. No address bound is inferred. -/
def addressOffset : SRule (fun _ => felt252BinOp (· + ·)) :=
  counted _ [1, 1] [[1]] fun _ _ h => by
    obtain ⟨v, _, rfl, hv, rest⟩ := lengths_cons h
    obtain ⟨w, rfl, hw⟩ := lengths_one rest
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hv
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hw
    exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩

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
