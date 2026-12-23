import HairyCairoChecker.Math.HeapRelation

/-! # Starknet system records

Every syscall of the registry writes its selector, the gas and the arguments
to the System segment and reads the new gas, the error flag and the response.
One rule for all of them: the request cells hold exactly the caller's gas and
arguments, the branch is success exactly when the flag is zero, and the
results are the response cells of that branch, with the segment pointer
advanced by the size of the record on that branch.

The state transition of the handler is not part of this rule. The checker
keeps the statement's external syscall obligation. `SystemCall.Contract` is
the premise that connects the record with a handler.
-/

namespace HairyCairoChecker.Math.SyscallRecord

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/syscall-record/v1"

/-- Every generic name with the ABI selector and the argument and result widths. -/
def table : List (String × SystemCall) :=
  [("call_contract_syscall", ⟨"CallContract", [1, 1, 2], [2]⟩),
   ("deploy_syscall", ⟨"Deploy", [1, 1, 2, 1], [1, 2]⟩),
   ("emit_event_syscall", ⟨"EmitEvent", [2, 2], []⟩),
   ("get_block_hash_syscall", ⟨"GetBlockHash", [1], [1]⟩),
   ("get_class_hash_at_syscall", ⟨"GetClassHashAt", [1], [1]⟩),
   ("get_execution_info_syscall", ⟨"GetExecutionInfo", [], [1]⟩),
   ("get_execution_info_v2_syscall", ⟨"GetExecutionInfo", [], [1]⟩),
   ("get_execution_info_v3_syscall", ⟨"GetExecutionInfo", [], [1]⟩),
   ("keccak_syscall", ⟨"Keccak", [2], [2]⟩),
   ("library_call_syscall", ⟨"LibraryCall", [1, 1, 2], [2]⟩),
   ("meta_tx_v0_syscall", ⟨"MetaTxV0", [1, 1, 2, 2], [2]⟩),
   ("replace_class_syscall", ⟨"ReplaceClass", [1], []⟩),
   ("secp256k1_add_syscall", ⟨"Secp256k1Add", [1, 1], [1]⟩),
   ("secp256k1_get_point_from_x_syscall", ⟨"Secp256k1GetPointFromX", [2, 1], [2]⟩),
   ("secp256k1_get_xy_syscall", ⟨"Secp256k1GetXy", [1], [2, 2]⟩),
   ("secp256k1_mul_syscall", ⟨"Secp256k1Mul", [1, 2], [1]⟩),
   ("secp256k1_new_syscall", ⟨"Secp256k1New", [2, 2], [2]⟩),
   ("secp256r1_add_syscall", ⟨"Secp256r1Add", [1, 1], [1]⟩),
   ("secp256r1_get_point_from_x_syscall", ⟨"Secp256r1GetPointFromX", [2, 1], [2]⟩),
   ("secp256r1_get_xy_syscall", ⟨"Secp256r1GetXy", [1], [2, 2]⟩),
   ("secp256r1_mul_syscall", ⟨"Secp256r1Mul", [1, 2], [1]⟩),
   ("secp256r1_new_syscall", ⟨"Secp256r1New", [2, 2], [2]⟩),
   ("send_message_to_l1_syscall", ⟨"SendMessageToL1", [1, 2], []⟩),
   ("sha256_process_block_syscall", ⟨"Sha256ProcessBlock", [1, 1], [1]⟩),
   ("sha512_process_block_syscall", ⟨"Sha512ProcessBlock", [1, 1], [1]⟩),
   ("storage_read_syscall", ⟨"StorageRead", [1, 1], [1]⟩),
   ("storage_write_syscall", ⟨"StorageWrite", [1, 1, 1], []⟩)]

/-- The names of one record: the versions of `get_execution_info` share theirs. -/
def names (op : SystemCall) : List String := (table.filter (·.2 == op)).map (·.1)

/-- The record behind a registry selection. -/
def select (_ : String) : Impl → Option SystemCall
  | .syscallFrame op => some op
  | _ => none

/-- Consecutive values of these widths from an address, with the proof that they are there. -/
def groups (H : Heap) : (a : Nat) → (ns : List Nat) →
    Option {ys : List Value // ys.map List.length = ns ∧ H.Groups a ys}
  | _, [] => some ⟨[], rfl, trivial⟩
  | a, n :: ns => do
    let y ← Cells.fetch H a n
    let ys ← groups H (a + n) ns
    return ⟨y.val :: ys.val, by rw [List.map_cons, y.property.1, ys.property.1],
      y.property.2, by rw [y.property.1]; exact ys.property.2⟩

theorem groups_total {H : Heap} : ∀ {ys : List Value} {a : Nat}, H.Groups a ys →
    (groups H a (ys.map List.length)).isSome
  | [], _, _ => rfl
  | y :: ys, a, h => by
    obtain ⟨w, found, _⟩ := Cells.fetch_total rfl h.1
    obtain ⟨v, rest⟩ := Option.isSome_iff_exists.mp (groups_total h.2)
    show (groups H a (y.length :: ys.map List.length)).isSome
    unfold groups
    rw [found]
    simp only [Option.bind_eq_bind, Option.bind_some, rest]
    rfl

/-- Request, gas, flag and the larger response. -/
def extent (op : SystemCall) : Nat := op.request + 2 + max op.outputs.sum 2

private theorem address {op : SystemCall} {p : Felt} {a : Nat} :
    op.Address p a → Cells.Near (extent op) p a ∧ Dictionary.Address p a := by
  rintro ⟨base, k, eq, rfl, small⟩
  exact Cells.Near.of (by unfold extent; omega) (by unfold extent; omega) eq

/-- Read the record at one address. -/
def read (op : SystemCall) (H : Heap) (p gas : Felt) (args : List Value) (a : Nat) :
    Option (Executable.Witness (syscallFrame op H) ([gas] :: [p] :: args)) :=
  if h : extent op ≤ 2 ^ 15 ∧ Cells.Near (extent op) p a ∧ args.map List.length = op.inputs ∧
      H a = some (Felt.ofInt op.selector) ∧ H (a+1) = some gas ∧ H.Cells (a+2) args.flatten then
    match hg : H (a + op.request), hf : H (a + op.request + 1) with
    | some g, some f =>
      (groups H (a + op.request + 2) (op.widths (if f = 0 then 0 else 1))).map fun ys =>
        ⟨_, _, ⟨gas, p, args, rfl, h.2.2.1⟩, by
          obtain ⟨base, k, small, eq, place⟩ := h.2.1.split h.1
          exact ⟨gas, p, args, a, ⟨g, f, ys.val⟩, rfl, ⟨base, k, eq, place, by
            unfold extent at small; omega⟩, h.2.2, ⟨hg, hf, ys.property.1, ys.property.2⟩, rfl, rfl⟩⟩
    | _, _ => none
  else none

/-- Evaluate by reading the handler's response. -/
def answer (op : SystemCall) (H : Heap) (_ : Felt) :
    (xs : List Value) → Option (Executable.Witness (syscallFrame op H) xs)
  | [gas] :: [p] :: args => Cells.either p (read op H p gas args)
  | _ => none

private theorem total (op : SystemCall) (H : Heap) (xs : List Value) (b : Nat) (ys : List Value)
    (rel : (syscallFrame op H).rel b xs ys) : (answer op H 0 xs).isSome := by
  obtain ⟨gas, p, args, a, r, rfl, addr, input, output, rfl, rfl⟩ := rel
  obtain ⟨near, place⟩ := address addr
  have small : extent op ≤ 2 ^ 15 := by
    obtain ⟨_, k, _, _, small⟩ := addr
    unfold extent
    omega
  refine Cells.either_total place ?_
  unfold read
  rw [dite_eq_left_of_eq_true (eq_true ⟨small, near, input⟩)]
  have found := groups_total output.2.2.2
  rw [output.2.2.1] at found
  split
  · next g f hg hf =>
    cases hg.symm.trans output.1
    cases hf.symm.trans output.2.1
    rw [Option.isSome_map]
    exact found
  · next none => exact (none _ _ output.1 output.2.1).elim

/-- A record of zeros after the selector. -/
private def blank (op : SystemCall) : Heap := fun a =>
  some (if a = 0 then Felt.ofInt op.selector else 0)

private def zeros (op : SystemCall) : List Value := [0] :: [0] :: op.inputs.map (List.replicate · 0)

private theorem sampled : ∀ op ∈ table.map (·.2), (answer op (blank op) 0 (zeros op)).isSome := by
  decide +kernel

/-- The family record. -/
def relation : HeapRelation where
  key := "syscallRecord"
  version := version
  L := SystemCall
  deq := inferInstance
  inventory := table.map (·.1)
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun op => op ∈ table.map (·.2)
  legal := fun _ => inferInstance
  impl := .syscallFrame
  sem := syscallFrame
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun op h =>
    let ⟨w, _⟩ := Option.isSome_iff_exists.mp (sampled op h)
    ⟨blank op, zeros op, w.branch, w.outputs, w.typed, w.valid⟩
  answer := answer
  total := fun op _ H xs b ys _ rel => ⟨0, total op H xs b ys rel⟩
  Law := fun op H xs b ys => ∃ gas p args a r, xs = [gas] :: [p] :: args ∧ op.Address p a ∧
    op.InputAt H a gas args ∧ op.OutputAt H a r ∧ (b = 0 ↔ r.flag = 0) ∧ b ≤ 1 ∧ ys = op.results p r
  law := fun op H xs b ys _ rel => by
    obtain ⟨gas, p, args, a, r, e, addr, input, output, rfl, out⟩ := rel
    refine ⟨gas, p, args, a, r, e, addr, input, output, ?_, ?_, out⟩ <;>
      unfold SystemCall.Reply.branch <;> split <;> simp_all

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- Under the handler's contract a covered syscall returns exactly its
response to the caller's gas and arguments. -/
theorem handled {op : SystemCall} {H : Heap} {xs ys : List Value} {b : Nat}
    (h : relation.Law op H xs b ys) {handler : Felt → List Value → SystemCall.Reply}
    (contract : ∀ p, op.Contract H p handler) :
    ∃ gas p args, xs = [gas] :: [p] :: args ∧ ys = op.results p (handler gas args) := by
  obtain ⟨gas, p, args, a, r, e, addr, input, output, _, _, out⟩ := h
  exact ⟨gas, p, args, e, output.unique (contract p a gas args addr input) ▸ out⟩

/-- Consecutive frame cells for arguments of these widths. -/
def frameRefs : Int → List Nat → List RefExpr
  | _, [] => []
  | i, n :: ns => ((List.range n).map fun j : Nat => .deref ⟨.fp, i + j⟩) :: frameRefs (i + n) ns

/-- Gas 100, a segment at 200, arguments of sevens and their record. The
handler leaves gas 90 and answers with nines and no error. -/
def frameCells (op : SystemCall) : List (Nat × Felt) :=
  let n := op.inputs.sum
  [(50, 100), (51, 200), (60, Felt.ofInt op.selector), (61, 0), (200, Felt.ofInt op.selector), (201, 100)] ++
    (List.range n).map (fun i => (52 + i, 7)) ++ (List.range n).map (fun i => (202 + i, 7)) ++
    [(202 + n, 90), (203 + n, 0)] ++ (List.range op.outputs.sum).map fun i => (204 + n + i, 9)

/-- The Sierra operands in that frame. -/
def frameValues (op : SystemCall) : List Value := [100] :: [200] :: op.inputs.map (List.replicate · 7)

local macro "syscall_frame " op:term:max " cells " n:term:max : tactic => `(tactic| (
  derive_heap_frame (.syscallFrame $op) on (Direct.slot 0 :: Direct.slot 1 :: frameRefs 2 (SystemCall.inputs $op))
    cells (frameCells $op) to ⟨$n + 8, 62, 50⟩ steps ($n + 5) typed ⟨100, 200, _, rfl, rfl⟩))

/-- A complete execution of every record in the table. -/
theorem witness : ∀ e ∈ table, HeapRelation.Realized relation e.2 (frameValues e.2) := by
  intro e mem
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · syscall_frame ⟨"CallContract", [1, 1, 2], [2]⟩ cells 4
  · syscall_frame ⟨"Deploy", [1, 1, 2, 1], [1, 2]⟩ cells 5
  · syscall_frame ⟨"EmitEvent", [2, 2], []⟩ cells 4
  · syscall_frame ⟨"GetBlockHash", [1], [1]⟩ cells 1
  · syscall_frame ⟨"GetClassHashAt", [1], [1]⟩ cells 1
  · syscall_frame ⟨"GetExecutionInfo", [], [1]⟩ cells 0
  · syscall_frame ⟨"GetExecutionInfo", [], [1]⟩ cells 0
  · syscall_frame ⟨"GetExecutionInfo", [], [1]⟩ cells 0
  · syscall_frame ⟨"Keccak", [2], [2]⟩ cells 2
  · syscall_frame ⟨"LibraryCall", [1, 1, 2], [2]⟩ cells 4
  · syscall_frame ⟨"MetaTxV0", [1, 1, 2, 2], [2]⟩ cells 6
  · syscall_frame ⟨"ReplaceClass", [1], []⟩ cells 1
  · syscall_frame ⟨"Secp256k1Add", [1, 1], [1]⟩ cells 2
  · syscall_frame ⟨"Secp256k1GetPointFromX", [2, 1], [2]⟩ cells 3
  · syscall_frame ⟨"Secp256k1GetXy", [1], [2, 2]⟩ cells 1
  · syscall_frame ⟨"Secp256k1Mul", [1, 2], [1]⟩ cells 3
  · syscall_frame ⟨"Secp256k1New", [2, 2], [2]⟩ cells 4
  · syscall_frame ⟨"Secp256r1Add", [1, 1], [1]⟩ cells 2
  · syscall_frame ⟨"Secp256r1GetPointFromX", [2, 1], [2]⟩ cells 3
  · syscall_frame ⟨"Secp256r1GetXy", [1], [2, 2]⟩ cells 1
  · syscall_frame ⟨"Secp256r1Mul", [1, 2], [1]⟩ cells 3
  · syscall_frame ⟨"Secp256r1New", [2, 2], [2]⟩ cells 4
  · syscall_frame ⟨"SendMessageToL1", [1, 2], []⟩ cells 3
  · syscall_frame ⟨"Sha256ProcessBlock", [1, 1], [1]⟩ cells 2
  · syscall_frame ⟨"Sha512ProcessBlock", [1, 1], [1]⟩ cells 2
  · syscall_frame ⟨"StorageRead", [1, 1], [1]⟩ cells 2
  · syscall_frame ⟨"StorageWrite", [1, 1, 1], []⟩ cells 3

end HairyCairoChecker.Math.SyscallRecord
