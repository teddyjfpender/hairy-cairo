import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Starknet System records

A syscall writes the selector, gas and arguments, then reads the gas, error
flag and response from the same segment. The VM proves the interface to
this segment. The state transition of the syscall handler is external.
-/

namespace HairyCairoSpec.Sierra

theorem Heap.Cells.unique {H : Heap} {a : Nat} {xs ys : Value} (h : H.Cells a xs)
    (h' : H.Cells a ys) (len : xs.length = ys.length) : xs = ys := by
  induction xs generalizing a ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      have eq := Option.some.inj (h.1.symm.trans h'.1)
      subst y
      exact congrArg (List.cons x) (ih h.2 h'.2 (Nat.succ.inj len))

/-- Consecutive multi-cell values with their individual boundaries. -/
def Heap.Groups (H : Heap) (a : Nat) : List Value → Prop
  | [] => True
  | x :: xs => H.Cells a x ∧ H.Groups (a + x.length) xs

theorem Heap.Groups.unique {H : Heap} {a : Nat} {xs ys : List Value} (h : H.Groups a xs)
    (h' : H.Groups a ys) (widths : xs.map List.length = ys.map List.length) : xs = ys := by
  induction xs generalizing a ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases widths
    | cons y ys =>
      obtain ⟨len, rest⟩ := List.cons.inj widths
      have eq := h.1.unique h'.1 len
      subst y
      exact congrArg (List.cons x) (ih h.2 h'.2 rest)

/-- A protocol selector and the widths of its Sierra argument and result types. -/
structure SystemCall where
  /-- The ASCII name in the Starknet syscall ABI. -/
  name : String
  /-- Cells in each argument, excluding gas and System. -/
  inputs : List Nat
  /-- Cells in each successful return value, excluding gas and System. -/
  outputs : List Nat
  deriving DecidableEq, Repr

namespace SystemCall

/-- Big-endian ASCII selector. Every registered name consists of ASCII letters and digits. -/
def selector (op : SystemCall) : Nat :=
  op.name.toList.foldl (fun n c => n * 256 + c.toNat) 0

/-- Number of cells occupied by selector, incoming gas and arguments. -/
def request (op : SystemCall) : Nat := 2 + op.inputs.sum

/-- A failed call returns a single span of error data. -/
def widths (op : SystemCall) (br : Nat) : List Nat := if br = 0 then op.outputs else [2]

/-- The record includes both gas cells and the error flag. -/
def cells (op : SystemCall) (br : Nat) : Nat := op.request + 2 + (op.widths br).sum

/-- The response fields the handler supplies. -/
structure Reply where
  /-- Gas after executing the syscall. -/
  gas : Felt
  /-- The error flag. Zero denotes success. -/
  flag : Felt
  /-- Return values or revert data. -/
  data : List Value
  deriving DecidableEq, Repr

/-- Which Sierra branch corresponds to this response. -/
def Reply.branch (r : Reply) : Nat := if r.flag = 0 then 0 else 1

/-- The request cells the CASM caller must establish. -/
def InputAt (op : SystemCall) (H : Heap) (a : Nat) (gas : Felt) (args : List Value) : Prop :=
  args.map List.length = op.inputs ∧ H a = some (Felt.ofInt op.selector) ∧
    H (a+1) = some gas ∧ H.Cells (a+2) args.flatten

/-- The response cells read by the caller, including the individual result boundaries. -/
def OutputAt (op : SystemCall) (H : Heap) (a : Nat) (r : Reply) : Prop :=
  H (a + op.request) = some r.gas ∧ H (a + op.request + 1) = some r.flag ∧
    r.data.map List.length = op.widths r.branch ∧ H.Groups (a + op.request + 2) r.data

/-- In write-once memory the gas, flag, branch and response are fixed. -/
theorem OutputAt.unique {op : SystemCall} {H : Heap} {a : Nat} {r r' : Reply}
    (h : op.OutputAt H a r) (h' : op.OutputAt H a r') : r = r' := by
  obtain ⟨g, f, x⟩ := r
  obtain ⟨g', f', y⟩ := r'
  obtain ⟨hg, hf, hx, dx⟩ := h
  obtain ⟨hg', hf', hy, dy⟩ := h'
  have gas : g = g' := Option.some.inj (hg.symm.trans hg')
  have flag : f = f' := Option.some.inj (hf.symm.trans hf')
  subst g' f'
  have data : x = y := dx.unique dy (hx.trans hy.symm)
  subst y
  rfl

/-- A valid lift of the field pointer to the address used by CASM. Do not
assume that the static buffer offset can be added without field wrap. -/
def Address (op : SystemCall) (ptr : Felt) (a : Nat) : Prop :=
  ∃ (base : Felt) (k : Nat), ptr = base + Felt.ofInt k ∧ a = base.val + k ∧
    k + op.request + 2 + max op.outputs.sum 2 ≤ 2 ^ 15

/-- External premise relating the System segment at this position to a
handler at a particular external state. No implementation of a Starknet
syscall or rule for charging its gas is part of the VM proof. -/
def Contract (op : SystemCall) (H : Heap) (ptr : Felt) (handler : Felt → List Value → Reply) : Prop :=
  ∀ a gas args, op.Address ptr a → op.InputAt H a gas args → op.OutputAt H a (handler gas args)

/-- The pointer returned to Sierra advances by the size of the response
on the selected branch, which can differ on success and failure. -/
def results (op : SystemCall) (ptr : Felt) (r : Reply) : List Value :=
  [r.gas] :: [ptr + Felt.ofNat' (op.cells r.branch)] :: r.data

end SystemCall

/-- The unconditional VM relation checks the entire call frame. -/
def syscallFrame (op : SystemCall) : HeapSem := fun H =>
  { branches := 2
    pre := fun vs => ∃ gas ptr args, vs = [gas] :: [ptr] :: args ∧ args.map List.length = op.inputs
    rel := fun br vs ws => ∃ gas ptr args a r,
      vs = [gas] :: [ptr] :: args ∧ op.Address ptr a ∧ op.InputAt H a gas args ∧
      op.OutputAt H a r ∧ br = r.branch ∧ ws = op.results ptr r }

/-- Given the external System contract, the caller receives exactly the
response of the handler on its own actual gas and arguments. -/
theorem syscall_result {op : SystemCall} {H : Heap} {ptr gas : Felt} {args ws : List Value}
    {handler : Felt → List Value → SystemCall.Reply} {br : Nat}
    (contract : op.Contract H ptr handler)
    (h : (syscallFrame op H).rel br ([gas] :: [ptr] :: args) ws) :
    br = (handler gas args).branch ∧ ws = op.results ptr (handler gas args) := by
  obtain ⟨g, p, xs, a, r, he, addr, input, output, rfl, rfl⟩ := h
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have eq := output.unique (contract _ _ _ addr input)
  subst r
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
