import HairyCairoChecker.SierraCasm.DescribedShapes

/-! # Signatures of the described operations

`make described-goals` writes the marked part from `libfuncs/operations.sierra-ops`. Do not
edit it. `make check-descriptions` compares it with the descriptions.

Nothing here is a fact. A `Goal` is a statement, and `DescribedRules` holds the proofs.
-/

namespace HairyCairoChecker.V1.Described

open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe

-- begin generated
/-- Signature of `add_circuit_input(T)`. -/
def add_circuit_input (id : String → Nat) : Signature :=
  ⟨[.cells 2, record (id "tuple<.cells 1, .cells 1, .cells 1, .cells 1>") [.cells 1, .cells 1, .cells 1, .cells 1]],
   [[.cells 1], [.cells 2]]⟩
/-- Every meaning of `add_circuit_input(T)` keeps to its signature. -/
def add_circuit_input.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat) (T : Shape), T.uniform → Meets g "add_circuit_input" [T.size] [] (add_circuit_input id)
/-- `add_circuit_input(T)` has a meaning at some arguments, so its goal says something. -/
def add_circuit_input.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "add_circuit_input" [T.size] []

/-- Signature of `alloc_local(T)`. -/
def alloc_local (T : Shape) : Signature :=
  ⟨[],
   [[.cells T.size]]⟩
/-- Every meaning of `alloc_local(T)` keeps to its signature. -/
def alloc_local.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "alloc_local" [T.size] [] (alloc_local T)
/-- `alloc_local(T)` has a meaning at some arguments, so its goal says something. -/
def alloc_local.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "alloc_local" [T.size] []

/-- Signature of `array_append(T)`. -/
def array_append (T : Shape) : Signature :=
  ⟨[.cells 2, T],
   [[.cells 2]]⟩
/-- Every meaning of `array_append(T)` keeps to its signature. -/
def array_append.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_append" [T.size] [] (array_append T)
/-- `array_append(T)` has a meaning at some arguments, so its goal says something. -/
def array_append.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_append" [T.size] []

/-- Signature of `array_get(T)`. -/
def array_get : Signature :=
  ⟨[rc, .cells 2, uint 32],
   [[rc, .cells 1], [rc]]⟩
/-- Every meaning of `array_get(T)` keeps to its signature. -/
def array_get.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_get" [T.size] [] array_get
/-- `array_get(T)` has a meaning at some arguments, so its goal says something. -/
def array_get.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_get" [T.size] []

/-- Signature of `array_len(T)`. -/
def array_len : Signature :=
  ⟨[.cells 2],
   [[uint 32]]⟩
/-- Every meaning of `array_len(T)` keeps to its signature. -/
def array_len.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_len" [T.size] [] array_len
/-- `array_len(T)` has a meaning at some arguments, so its goal says something. -/
def array_len.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_len" [T.size] []

/-- Signature of `array_new(T)`. -/
def array_new : Signature :=
  ⟨[],
   [[.cells 2]]⟩
/-- Every meaning of `array_new(T)` keeps to its signature. -/
def array_new.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_new" [T.size] [] array_new
/-- `array_new(T)` has a meaning at some arguments, so its goal says something. -/
def array_new.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_new" [T.size] []

/-- Signature of `array_pop_front(T)`. -/
def array_pop_front : Signature :=
  ⟨[.cells 2],
   [[.cells 2, .cells 1], [.cells 2]]⟩
/-- Every meaning of `array_pop_front(T)` keeps to its signature. -/
def array_pop_front.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_pop_front" [T.size] [] array_pop_front
/-- `array_pop_front(T)` has a meaning at some arguments, so its goal says something. -/
def array_pop_front.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_pop_front" [T.size] []

/-- Signature of `array_pop_front_consume(T)`. -/
def array_pop_front_consume : Signature :=
  ⟨[.cells 2],
   [[.cells 2, .cells 1], []]⟩
/-- Every meaning of `array_pop_front_consume(T)` keeps to its signature. -/
def array_pop_front_consume.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_pop_front_consume" [T.size] [] array_pop_front_consume
/-- `array_pop_front_consume(T)` has a meaning at some arguments, so its goal says something. -/
def array_pop_front_consume.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_pop_front_consume" [T.size] []

/-- Signature of `array_slice(T)`. -/
def array_slice : Signature :=
  ⟨[rc, .cells 2, uint 32, uint 32],
   [[rc, .cells 2], [rc]]⟩
/-- Every meaning of `array_slice(T)` keeps to its signature. -/
def array_slice.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_slice" [T.size] [] array_slice
/-- `array_slice(T)` has a meaning at some arguments, so its goal says something. -/
def array_slice.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_slice" [T.size] []

/-- Signature of `array_snapshot_multi_pop_back(T)`. -/
def array_snapshot_multi_pop_back : Signature :=
  ⟨[rc, .cells 2],
   [[rc, .cells 2, .cells 1], [rc, .cells 2]]⟩
/-- Every meaning of `array_snapshot_multi_pop_back(T)` keeps to its signature. -/
def array_snapshot_multi_pop_back.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_snapshot_multi_pop_back" [T.size] [] array_snapshot_multi_pop_back
/-- `array_snapshot_multi_pop_back(T)` has a meaning at some arguments, so its goal says something. -/
def array_snapshot_multi_pop_back.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_snapshot_multi_pop_back" [T.size] []

/-- Signature of `array_snapshot_multi_pop_front(T)`. -/
def array_snapshot_multi_pop_front : Signature :=
  ⟨[rc, .cells 2],
   [[rc, .cells 2, .cells 1], [rc, .cells 2]]⟩
/-- Every meaning of `array_snapshot_multi_pop_front(T)` keeps to its signature. -/
def array_snapshot_multi_pop_front.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_snapshot_multi_pop_front" [T.size] [] array_snapshot_multi_pop_front
/-- `array_snapshot_multi_pop_front(T)` has a meaning at some arguments, so its goal says something. -/
def array_snapshot_multi_pop_front.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_snapshot_multi_pop_front" [T.size] []

/-- Signature of `array_snapshot_pop_back(T)`. -/
def array_snapshot_pop_back : Signature :=
  ⟨[.cells 2],
   [[.cells 2, .cells 1], [.cells 2]]⟩
/-- Every meaning of `array_snapshot_pop_back(T)` keeps to its signature. -/
def array_snapshot_pop_back.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_snapshot_pop_back" [T.size] [] array_snapshot_pop_back
/-- `array_snapshot_pop_back(T)` has a meaning at some arguments, so its goal says something. -/
def array_snapshot_pop_back.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_snapshot_pop_back" [T.size] []

/-- Signature of `array_snapshot_pop_front(T)`. -/
def array_snapshot_pop_front : Signature :=
  ⟨[.cells 2],
   [[.cells 2, .cells 1], [.cells 2]]⟩
/-- Every meaning of `array_snapshot_pop_front(T)` keeps to its signature. -/
def array_snapshot_pop_front.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "array_snapshot_pop_front" [T.size] [] array_snapshot_pop_front
/-- `array_snapshot_pop_front(T)` has a meaning at some arguments, so its goal says something. -/
def array_snapshot_pop_front.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "array_snapshot_pop_front" [T.size] []

/-- Signature of `bitwise`. -/
def bitwise : Signature :=
  ⟨[pointer .bitwise, uint 128, uint 128],
   [[pointer .bitwise, uint 128, uint 128, uint 128]]⟩
/-- Every meaning of `bitwise` keeps to its signature. -/
def bitwise.Goal (g : Grade) : Prop :=
  Meets g "bitwise" [] [] bitwise
/-- `bitwise` has a meaning at some arguments, so its goal says something. -/
def bitwise.Applies : Prop :=
  Means "bitwise" [] []

/-- Signature of `blake2s_compress`. -/
def blake2s_compress : Signature :=
  ⟨[.cells 1, uint 32, .cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `blake2s_compress` keeps to its signature. -/
def blake2s_compress.Goal (g : Grade) : Prop :=
  Meets g "blake2s_compress" [] [] blake2s_compress
/-- `blake2s_compress` has a meaning at some arguments, so its goal says something. -/
def blake2s_compress.Applies : Prop :=
  Means "blake2s_compress" [] []

/-- Signature of `blake2s_compress_guarantees`. -/
def blake2s_compress_guarantees : Signature :=
  ⟨[.cells 1, uint 32, .cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `blake2s_compress_guarantees` keeps to its signature. -/
def blake2s_compress_guarantees.Goal (g : Grade) : Prop :=
  Meets g "blake2s_compress_guarantees" [] [] blake2s_compress_guarantees
/-- `blake2s_compress_guarantees` has a meaning at some arguments, so its goal says something. -/
def blake2s_compress_guarantees.Applies : Prop :=
  Means "blake2s_compress_guarantees" [] []

/-- Signature of `blake2s_finalize`. -/
def blake2s_finalize : Signature :=
  ⟨[.cells 1, uint 32, .cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `blake2s_finalize` keeps to its signature. -/
def blake2s_finalize.Goal (g : Grade) : Prop :=
  Meets g "blake2s_finalize" [] [] blake2s_finalize
/-- `blake2s_finalize` has a meaning at some arguments, so its goal says something. -/
def blake2s_finalize.Applies : Prop :=
  Means "blake2s_finalize" [] []

/-- Signature of `blake2s_finalize_guarantees`. -/
def blake2s_finalize_guarantees : Signature :=
  ⟨[.cells 1, uint 32, .cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `blake2s_finalize_guarantees` keeps to its signature. -/
def blake2s_finalize_guarantees.Goal (g : Grade) : Prop :=
  Meets g "blake2s_finalize_guarantees" [] [] blake2s_finalize_guarantees
/-- `blake2s_finalize_guarantees` has a meaning at some arguments, so its goal says something. -/
def blake2s_finalize_guarantees.Applies : Prop :=
  Means "blake2s_finalize_guarantees" [] []

/-- Signature of `bool_and_impl`. -/
def bool_and_impl (id : String → Nat) : Signature :=
  ⟨[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []], choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]]]⟩
/-- Every meaning of `bool_and_impl` keeps to its signature. -/
def bool_and_impl.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "bool_and_impl" [] [] (bool_and_impl id)
/-- `bool_and_impl` has a meaning at some arguments, so its goal says something. -/
def bool_and_impl.Applies : Prop :=
  Means "bool_and_impl" [] []

/-- Signature of `bool_not_impl`. -/
def bool_not_impl (id : String → Nat) : Signature :=
  ⟨[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]]]⟩
/-- Every meaning of `bool_not_impl` keeps to its signature. -/
def bool_not_impl.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "bool_not_impl" [] [] (bool_not_impl id)
/-- `bool_not_impl` has a meaning at some arguments, so its goal says something. -/
def bool_not_impl.Applies : Prop :=
  Means "bool_not_impl" [] []

/-- Signature of `bool_or_impl`. -/
def bool_or_impl (id : String → Nat) : Signature :=
  ⟨[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []], choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]]]⟩
/-- Every meaning of `bool_or_impl` keeps to its signature. -/
def bool_or_impl.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "bool_or_impl" [] [] (bool_or_impl id)
/-- `bool_or_impl` has a meaning at some arguments, so its goal says something. -/
def bool_or_impl.Applies : Prop :=
  Means "bool_or_impl" [] []

/-- Signature of `bool_to_felt252`. -/
def bool_to_felt252 (id : String → Nat) : Signature :=
  ⟨[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[felt]]⟩
/-- Every meaning of `bool_to_felt252` keeps to its signature. -/
def bool_to_felt252.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "bool_to_felt252" [] [] (bool_to_felt252 id)
/-- `bool_to_felt252` has a meaning at some arguments, so its goal says something. -/
def bool_to_felt252.Applies : Prop :=
  Means "bool_to_felt252" [] []

/-- Signature of `bool_xor_impl`. -/
def bool_xor_impl (id : String → Nat) : Signature :=
  ⟨[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []], choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]]]⟩
/-- Every meaning of `bool_xor_impl` keeps to its signature. -/
def bool_xor_impl.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "bool_xor_impl" [] [] (bool_xor_impl id)
/-- `bool_xor_impl` has a meaning at some arguments, so its goal says something. -/
def bool_xor_impl.Applies : Prop :=
  Means "bool_xor_impl" [] []

/-- Signature of `bounded_int_guarantee_verify(l, h)`. -/
def bounded_int_guarantee_verify : Signature :=
  ⟨[rc, .cells 1],
   [[rc]]⟩
/-- Every meaning of `bounded_int_guarantee_verify(l, h)` keeps to its signature. -/
def bounded_int_guarantee_verify.Goal (g : Grade) : Prop :=
  ∀ (l : Int) (h : Int), (l = 0 ∧ h = 4294967295) → Meets g "bounded_int_guarantee_verify" [] [l, h] bounded_int_guarantee_verify
/-- `bounded_int_guarantee_verify(l, h)` has a meaning at some arguments, so its goal says something. -/
def bounded_int_guarantee_verify.Applies : Prop :=
  ∃ (l : Int) (h : Int), (l = 0 ∧ h = 4294967295) ∧ Means "bounded_int_guarantee_verify" [] [l, h]

/-- Signature of `bounded_int_is_zero(T)`. -/
def bounded_int_is_zero (T : Shape) : Signature :=
  ⟨[T],
   [[], [nonzero T]]⟩
/-- Every meaning of `bounded_int_is_zero(T)` keeps to its signature. -/
def bounded_int_is_zero.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "bounded_int_is_zero" [T.size] [] (bounded_int_is_zero T)
/-- `bounded_int_is_zero(T)` has a meaning at some arguments, so its goal says something. -/
def bounded_int_is_zero.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "bounded_int_is_zero" [T.size] []

/-- Signature of `bounded_int_wrap_non_zero(T)`. -/
def bounded_int_wrap_non_zero (T : Shape) : Signature :=
  ⟨[T],
   [[nonzero T]]⟩
/-- Every meaning of `bounded_int_wrap_non_zero(T)` keeps to its signature. -/
def bounded_int_wrap_non_zero.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "bounded_int_wrap_non_zero" [T.size] [] (bounded_int_wrap_non_zero T)
/-- `bounded_int_wrap_non_zero(T)` has a meaning at some arguments, so its goal says something. -/
def bounded_int_wrap_non_zero.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "bounded_int_wrap_non_zero" [T.size] []

/-- Signature of `box_forward_snapshot(T)`. -/
def box_forward_snapshot : Signature :=
  ⟨[.cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `box_forward_snapshot(T)` keeps to its signature. -/
def box_forward_snapshot.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "box_forward_snapshot" [T.size] [] box_forward_snapshot
/-- `box_forward_snapshot(T)` has a meaning at some arguments, so its goal says something. -/
def box_forward_snapshot.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "box_forward_snapshot" [T.size] []

/-- Signature of `branch_align`. -/
def branch_align : Signature :=
  ⟨[],
   [[]]⟩
/-- Every meaning of `branch_align` keeps to its signature. -/
def branch_align.Goal (g : Grade) : Prop :=
  Meets g "branch_align" [] [] branch_align
/-- `branch_align` has a meaning at some arguments, so its goal says something. -/
def branch_align.Applies : Prop :=
  Means "branch_align" [] []

/-- Signature of `bytes31_const(c)`. -/
def bytes31_const : Signature :=
  ⟨[],
   [[uint 248]]⟩
/-- Every meaning of `bytes31_const(c)` keeps to its signature. -/
def bytes31_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 452312848583266388373324160190187140051835877600158453279131187530910662656) → Meets g "bytes31_const" [] [c] bytes31_const
/-- `bytes31_const(c)` has a meaning at some arguments, so its goal says something. -/
def bytes31_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 452312848583266388373324160190187140051835877600158453279131187530910662656) ∧ Means "bytes31_const" [] [c]

/-- Signature of `bytes31_to_felt252`. -/
def bytes31_to_felt252 : Signature :=
  ⟨[uint 248],
   [[felt]]⟩
/-- Every meaning of `bytes31_to_felt252` keeps to its signature. -/
def bytes31_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "bytes31_to_felt252" [] [] bytes31_to_felt252
/-- `bytes31_to_felt252` has a meaning at some arguments, so its goal says something. -/
def bytes31_to_felt252.Applies : Prop :=
  Means "bytes31_to_felt252" [] []

/-- Signature of `bytes31_try_from_felt252`. -/
def bytes31_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, uint 248], [rc]]⟩
/-- Every meaning of `bytes31_try_from_felt252` keeps to its signature. -/
def bytes31_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "bytes31_try_from_felt252" [] [] bytes31_try_from_felt252
/-- `bytes31_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def bytes31_try_from_felt252.Applies : Prop :=
  Means "bytes31_try_from_felt252" [] []

/-- Signature of `call_contract_syscall`. -/
def call_contract_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, address .contract, felt, record (id "span_felt<.cells 2>") [.cells 2]],
   [[gas, pointer .system, record (id "span_felt<.cells 2>") [.cells 2]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `call_contract_syscall` keeps to its signature. -/
def call_contract_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "call_contract_syscall" [] [] (call_contract_syscall id)
/-- `call_contract_syscall` has a meaning at some arguments, so its goal says something. -/
def call_contract_syscall.Applies : Prop :=
  Means "call_contract_syscall" [] []

/-- Signature of `cheatcode(selector)`. -/
def cheatcode (id : String → Nat) : Signature :=
  ⟨[record (id "span_felt<.cells 2>") [.cells 2]],
   [[record (id "span_felt<.cells 2>") [.cells 2]]]⟩
/-- Every meaning of `cheatcode(selector)` keeps to its signature. -/
def cheatcode.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat) (selector : Int), Meets g "cheatcode" [] [selector] (cheatcode id)
/-- `cheatcode(selector)` has a meaning at some arguments, so its goal says something. -/
def cheatcode.Applies : Prop :=
  ∃ (selector : Int), Means "cheatcode" [] [selector]

/-- Signature of `circuit_failure_guarantee_verify`. -/
def circuit_failure_guarantee_verify : Signature :=
  ⟨[pointer .rangeCheck96, pointer .mulMod, .cells 8, bounded 0 0, bounded 1 1],
   [[pointer .rangeCheck96, pointer .mulMod, .cells 8]]⟩
/-- Every meaning of `circuit_failure_guarantee_verify` keeps to its signature. -/
def circuit_failure_guarantee_verify.Goal (g : Grade) : Prop :=
  Meets g "circuit_failure_guarantee_verify" [] [] circuit_failure_guarantee_verify
/-- `circuit_failure_guarantee_verify` has a meaning at some arguments, so its goal says something. -/
def circuit_failure_guarantee_verify.Applies : Prop :=
  Means "circuit_failure_guarantee_verify" [] []

/-- Signature of `class_hash_const(c)`. -/
def class_hash_const : Signature :=
  ⟨[],
   [[address .classHash]]⟩
/-- Every meaning of `class_hash_const(c)` keeps to its signature. -/
def class_hash_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 3618502788666131106986593281521497120414687020801267626233049500247285301248) → Meets g "class_hash_const" [] [c] class_hash_const
/-- `class_hash_const(c)` has a meaning at some arguments, so its goal says something. -/
def class_hash_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 3618502788666131106986593281521497120414687020801267626233049500247285301248) ∧ Means "class_hash_const" [] [c]

/-- Signature of `class_hash_to_felt252`. -/
def class_hash_to_felt252 : Signature :=
  ⟨[address .classHash],
   [[felt]]⟩
/-- Every meaning of `class_hash_to_felt252` keeps to its signature. -/
def class_hash_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "class_hash_to_felt252" [] [] class_hash_to_felt252
/-- `class_hash_to_felt252` has a meaning at some arguments, so its goal says something. -/
def class_hash_to_felt252.Applies : Prop :=
  Means "class_hash_to_felt252" [] []

/-- Signature of `class_hash_try_from_felt252`. -/
def class_hash_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, address .classHash], [rc]]⟩
/-- Every meaning of `class_hash_try_from_felt252` keeps to its signature. -/
def class_hash_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "class_hash_try_from_felt252" [] [] class_hash_try_from_felt252
/-- `class_hash_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def class_hash_try_from_felt252.Applies : Prop :=
  Means "class_hash_try_from_felt252" [] []

/-- Signature of `const_as_box(C, segment)`. -/
def const_as_box : Signature :=
  ⟨[],
   [[.cells 1]]⟩
/-- Every meaning of `const_as_box(C, segment)` keeps to its signature. -/
def const_as_box.Goal (g : Grade) : Prop :=
  ∀ (C : Shape) (segment : Int), C.uniform → Meets g "const_as_box" [C.size] [segment] const_as_box
/-- `const_as_box(C, segment)` has a meaning at some arguments, so its goal says something. -/
def const_as_box.Applies : Prop :=
  ∃ (C : Shape) (segment : Int), C.uniform ∧ Means "const_as_box" [C.size] [segment]

/-- Signature of `contract_address_const(c)`. -/
def contract_address_const : Signature :=
  ⟨[],
   [[address .contract]]⟩
/-- Every meaning of `contract_address_const(c)` keeps to its signature. -/
def contract_address_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 3618502788666131106986593281521497120414687020801267626233049500247285301248) → Meets g "contract_address_const" [] [c] contract_address_const
/-- `contract_address_const(c)` has a meaning at some arguments, so its goal says something. -/
def contract_address_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 3618502788666131106986593281521497120414687020801267626233049500247285301248) ∧ Means "contract_address_const" [] [c]

/-- Signature of `contract_address_to_felt252`. -/
def contract_address_to_felt252 : Signature :=
  ⟨[address .contract],
   [[felt]]⟩
/-- Every meaning of `contract_address_to_felt252` keeps to its signature. -/
def contract_address_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "contract_address_to_felt252" [] [] contract_address_to_felt252
/-- `contract_address_to_felt252` has a meaning at some arguments, so its goal says something. -/
def contract_address_to_felt252.Applies : Prop :=
  Means "contract_address_to_felt252" [] []

/-- Signature of `contract_address_try_from_felt252`. -/
def contract_address_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, address .contract], [rc]]⟩
/-- Every meaning of `contract_address_try_from_felt252` keeps to its signature. -/
def contract_address_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "contract_address_try_from_felt252" [] [] contract_address_try_from_felt252
/-- `contract_address_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def contract_address_try_from_felt252.Applies : Prop :=
  Means "contract_address_try_from_felt252" [] []

/-- Signature of `coupon_buy(T)`. -/
def coupon_buy (T : Shape) : Signature :=
  ⟨[],
   [[T]]⟩
/-- Every meaning of `coupon_buy(T)` keeps to its signature. -/
def coupon_buy.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "coupon_buy" [T.size] [] (coupon_buy T)
/-- `coupon_buy(T)` has a meaning at some arguments, so its goal says something. -/
def coupon_buy.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "coupon_buy" [T.size] []

/-- Signature of `coupon_refund(T)`. -/
def coupon_refund (T : Shape) : Signature :=
  ⟨[T],
   [[]]⟩
/-- Every meaning of `coupon_refund(T)` keeps to its signature. -/
def coupon_refund.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "coupon_refund" [T.size] [] (coupon_refund T)
/-- `coupon_refund(T)` has a meaning at some arguments, so its goal says something. -/
def coupon_refund.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "coupon_refund" [T.size] []

/-- Signature of `deploy_syscall`. -/
def deploy_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, address .classHash, felt, record (id "span_felt<.cells 2>") [.cells 2], choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[gas, pointer .system, address .contract, record (id "span_felt<.cells 2>") [.cells 2]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `deploy_syscall` keeps to its signature. -/
def deploy_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "deploy_syscall" [] [] (deploy_syscall id)
/-- `deploy_syscall` has a meaning at some arguments, so its goal says something. -/
def deploy_syscall.Applies : Prop :=
  Means "deploy_syscall" [] []

/-- Signature of `disable_ap_tracking`. -/
def disable_ap_tracking : Signature :=
  ⟨[],
   [[]]⟩
/-- Every meaning of `disable_ap_tracking` keeps to its signature. -/
def disable_ap_tracking.Goal (g : Grade) : Prop :=
  Meets g "disable_ap_tracking" [] [] disable_ap_tracking
/-- `disable_ap_tracking` has a meaning at some arguments, so its goal says something. -/
def disable_ap_tracking.Applies : Prop :=
  Means "disable_ap_tracking" [] []

/-- Signature of `downcast(A, B)`. -/
def downcast (A : Shape) (B : Shape) : Signature :=
  ⟨[rc, A],
   [[rc, B], [rc]]⟩
/-- Every meaning of `downcast(A, B)` keeps to its signature. -/
def downcast.Goal (g : Grade) : Prop :=
  ∀ (A : Shape) (B : Shape), A.uniform → B.uniform → Meets g "downcast" ([A.size] ++ [B.size]) [] (downcast A B)
/-- `downcast(A, B)` has a meaning at some arguments, so its goal says something. -/
def downcast.Applies : Prop :=
  ∃ (A : Shape) (B : Shape), A.uniform ∧ B.uniform ∧ Means "downcast" ([A.size] ++ [B.size]) []

/-- Signature of `drop(T)`. -/
def drop (T : Shape) : Signature :=
  ⟨[T],
   [[]]⟩
/-- Every meaning of `drop(T)` keeps to its signature. -/
def drop.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "drop" [T.size] [] (drop T)
/-- `drop(T)` has a meaning at some arguments, so its goal says something. -/
def drop.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "drop" [T.size] []

/-- Signature of `dup(T)`. -/
def dup (T : Shape) : Signature :=
  ⟨[T],
   [[T, T]]⟩
/-- Every meaning of `dup(T)` keeps to its signature. -/
def dup.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "dup" [T.size] [] (dup T)
/-- `dup(T)` has a meaning at some arguments, so its goal says something. -/
def dup.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "dup" [T.size] []

/-- Signature of `ec_neg`. -/
def ec_neg : Signature :=
  ⟨[.cells 2],
   [[.cells 2]]⟩
/-- Every meaning of `ec_neg` keeps to its signature. -/
def ec_neg.Goal (g : Grade) : Prop :=
  Meets g "ec_neg" [] [] ec_neg
/-- `ec_neg` has a meaning at some arguments, so its goal says something. -/
def ec_neg.Applies : Prop :=
  Means "ec_neg" [] []

/-- Signature of `ec_neg_nz`. -/
def ec_neg_nz : Signature :=
  ⟨[nonzero (.cells 2)],
   [[nonzero (.cells 2)]]⟩
/-- Every meaning of `ec_neg_nz` keeps to its signature. -/
def ec_neg_nz.Goal (g : Grade) : Prop :=
  Meets g "ec_neg_nz" [] [] ec_neg_nz
/-- `ec_neg_nz` has a meaning at some arguments, so its goal says something. -/
def ec_neg_nz.Applies : Prop :=
  Means "ec_neg_nz" [] []

/-- Signature of `ec_point_from_x_nz`. -/
def ec_point_from_x_nz : Signature :=
  ⟨[rc, felt],
   [[rc, nonzero (.cells 2)], [rc]]⟩
/-- Every meaning of `ec_point_from_x_nz` keeps to its signature. -/
def ec_point_from_x_nz.Goal (g : Grade) : Prop :=
  Meets g "ec_point_from_x_nz" [] [] ec_point_from_x_nz
/-- `ec_point_from_x_nz` has a meaning at some arguments, so its goal says something. -/
def ec_point_from_x_nz.Applies : Prop :=
  Means "ec_point_from_x_nz" [] []

/-- Signature of `ec_point_is_zero`. -/
def ec_point_is_zero : Signature :=
  ⟨[.cells 2],
   [[], [nonzero (.cells 2)]]⟩
/-- Every meaning of `ec_point_is_zero` keeps to its signature. -/
def ec_point_is_zero.Goal (g : Grade) : Prop :=
  Meets g "ec_point_is_zero" [] [] ec_point_is_zero
/-- `ec_point_is_zero` has a meaning at some arguments, so its goal says something. -/
def ec_point_is_zero.Applies : Prop :=
  Means "ec_point_is_zero" [] []

/-- Signature of `ec_point_try_new_nz`. -/
def ec_point_try_new_nz : Signature :=
  ⟨[felt, felt],
   [[nonzero (.cells 2)], []]⟩
/-- Every meaning of `ec_point_try_new_nz` keeps to its signature. -/
def ec_point_try_new_nz.Goal (g : Grade) : Prop :=
  Meets g "ec_point_try_new_nz" [] [] ec_point_try_new_nz
/-- `ec_point_try_new_nz` has a meaning at some arguments, so its goal says something. -/
def ec_point_try_new_nz.Applies : Prop :=
  Means "ec_point_try_new_nz" [] []

/-- Signature of `ec_point_unwrap`. -/
def ec_point_unwrap : Signature :=
  ⟨[nonzero (.cells 2)],
   [[felt, felt]]⟩
/-- Every meaning of `ec_point_unwrap` keeps to its signature. -/
def ec_point_unwrap.Goal (g : Grade) : Prop :=
  Meets g "ec_point_unwrap" [] [] ec_point_unwrap
/-- `ec_point_unwrap` has a meaning at some arguments, so its goal says something. -/
def ec_point_unwrap.Applies : Prop :=
  Means "ec_point_unwrap" [] []

/-- Signature of `ec_point_zero`. -/
def ec_point_zero : Signature :=
  ⟨[],
   [[.cells 2]]⟩
/-- Every meaning of `ec_point_zero` keeps to its signature. -/
def ec_point_zero.Goal (g : Grade) : Prop :=
  Meets g "ec_point_zero" [] [] ec_point_zero
/-- `ec_point_zero` has a meaning at some arguments, so its goal says something. -/
def ec_point_zero.Applies : Prop :=
  Means "ec_point_zero" [] []

/-- Signature of `ec_state_add`. -/
def ec_state_add : Signature :=
  ⟨[.cells 3, nonzero (.cells 2)],
   [[.cells 3]]⟩
/-- Every meaning of `ec_state_add` keeps to its signature. -/
def ec_state_add.Goal (g : Grade) : Prop :=
  Meets g "ec_state_add" [] [] ec_state_add
/-- `ec_state_add` has a meaning at some arguments, so its goal says something. -/
def ec_state_add.Applies : Prop :=
  Means "ec_state_add" [] []

/-- Signature of `ec_state_add_mul`. -/
def ec_state_add_mul : Signature :=
  ⟨[pointer .ecOp, .cells 3, felt, nonzero (.cells 2)],
   [[pointer .ecOp, .cells 3]]⟩
/-- Every meaning of `ec_state_add_mul` keeps to its signature. -/
def ec_state_add_mul.Goal (g : Grade) : Prop :=
  Meets g "ec_state_add_mul" [] [] ec_state_add_mul
/-- `ec_state_add_mul` has a meaning at some arguments, so its goal says something. -/
def ec_state_add_mul.Applies : Prop :=
  Means "ec_state_add_mul" [] []

/-- Signature of `ec_state_init`. -/
def ec_state_init : Signature :=
  ⟨[],
   [[.cells 3]]⟩
/-- Every meaning of `ec_state_init` keeps to its signature. -/
def ec_state_init.Goal (g : Grade) : Prop :=
  Meets g "ec_state_init" [] [] ec_state_init
/-- `ec_state_init` has a meaning at some arguments, so its goal says something. -/
def ec_state_init.Applies : Prop :=
  Means "ec_state_init" [] []

/-- Signature of `ec_state_try_finalize_nz`. -/
def ec_state_try_finalize_nz : Signature :=
  ⟨[.cells 3],
   [[nonzero (.cells 2)], []]⟩
/-- Every meaning of `ec_state_try_finalize_nz` keeps to its signature. -/
def ec_state_try_finalize_nz.Goal (g : Grade) : Prop :=
  Meets g "ec_state_try_finalize_nz" [] [] ec_state_try_finalize_nz
/-- `ec_state_try_finalize_nz` has a meaning at some arguments, so its goal says something. -/
def ec_state_try_finalize_nz.Applies : Prop :=
  Means "ec_state_try_finalize_nz" [] []

/-- Signature of `emit_event_syscall`. -/
def emit_event_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, record (id "span_felt<.cells 2>") [.cells 2], record (id "span_felt<.cells 2>") [.cells 2]],
   [[gas, pointer .system], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `emit_event_syscall` keeps to its signature. -/
def emit_event_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "emit_event_syscall" [] [] (emit_event_syscall id)
/-- `emit_event_syscall` has a meaning at some arguments, so its goal says something. -/
def emit_event_syscall.Applies : Prop :=
  Means "emit_event_syscall" [] []

/-- Signature of `enable_ap_tracking`. -/
def enable_ap_tracking : Signature :=
  ⟨[],
   [[]]⟩
/-- Every meaning of `enable_ap_tracking` keeps to its signature. -/
def enable_ap_tracking.Goal (g : Grade) : Prop :=
  Meets g "enable_ap_tracking" [] [] enable_ap_tracking
/-- `enable_ap_tracking` has a meaning at some arguments, so its goal says something. -/
def enable_ap_tracking.Applies : Prop :=
  Means "enable_ap_tracking" [] []

/-- Signature of `enum_boxed_match(T)`. -/
def enum_boxed_match (Ts : List Shape) : Signature :=
  ⟨[.cells 1],
   Ts.map fun _ => [.cells 1]⟩
/-- Every meaning of `enum_boxed_match(T)` keeps to its signature. -/
def enum_boxed_match.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "enum_boxed_match" (Ts.map Shape.size) [] (enum_boxed_match Ts)
/-- `enum_boxed_match(T)` has a meaning at some arguments, so its goal says something. -/
def enum_boxed_match.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "enum_boxed_match" (Ts.map Shape.size) []

/-- Signature of `enum_from_bounded_int(T)`. -/
def enum_from_bounded_int (Ts : List Shape) : Signature :=
  ⟨[bounded 0 ((Ts.length : Int) - 1)],
   [[oneOf Ts]]⟩
/-- Every meaning of `enum_from_bounded_int(T)` keeps to its signature. -/
def enum_from_bounded_int.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "enum_from_bounded_int" (Ts.map Shape.size) [] (enum_from_bounded_int Ts)
/-- `enum_from_bounded_int(T)` has a meaning at some arguments, so its goal says something. -/
def enum_from_bounded_int.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "enum_from_bounded_int" (Ts.map Shape.size) []

/-- Signature of `enum_init(T, i)`. -/
def enum_init (Ts : List Shape) (i : Int) : Signature :=
  ⟨[Ts.getD i.toNat .none],
   [[oneOf Ts]]⟩
/-- Every meaning of `enum_init(T, i)` keeps to its signature. -/
def enum_init.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape) (i : Int), Ts.all Shape.uniform → (0 ≤ i ∧ i < (Ts.length : Int)) → Meets g "enum_init" (Ts.map Shape.size) [i] (enum_init Ts i)
/-- `enum_init(T, i)` has a meaning at some arguments, so its goal says something. -/
def enum_init.Applies : Prop :=
  ∃ (Ts : List Shape) (i : Int), Ts.all Shape.uniform ∧ (0 ≤ i ∧ i < (Ts.length : Int)) ∧ Means "enum_init" (Ts.map Shape.size) [i]

/-- Signature of `enum_match(T)`. -/
def enum_match (Ts : List Shape) : Signature :=
  ⟨[oneOf Ts],
   Ts.map fun x => [x]⟩
/-- Every meaning of `enum_match(T)` keeps to its signature. -/
def enum_match.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "enum_match" (Ts.map Shape.size) [] (enum_match Ts)
/-- `enum_match(T)` has a meaning at some arguments, so its goal says something. -/
def enum_match.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "enum_match" (Ts.map Shape.size) []

/-- Signature of `enum_match_v2(T)`. -/
def enum_match_v2 (Ts : List Shape) : Signature :=
  ⟨[oneOf Ts],
   Ts.map fun x => [x]⟩
/-- Every meaning of `enum_match_v2(T)` keeps to its signature. -/
def enum_match_v2.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "enum_match_v2" (Ts.map Shape.size) [] (enum_match_v2 Ts)
/-- `enum_match_v2(T)` has a meaning at some arguments, so its goal says something. -/
def enum_match_v2.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "enum_match_v2" (Ts.map Shape.size) []

/-- Signature of `enum_snapshot_match(T)`. -/
def enum_snapshot_match (Ts : List Shape) : Signature :=
  ⟨[oneOf Ts],
   Ts.map fun x => [x]⟩
/-- Every meaning of `enum_snapshot_match(T)` keeps to its signature. -/
def enum_snapshot_match.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "enum_snapshot_match" (Ts.map Shape.size) [] (enum_snapshot_match Ts)
/-- `enum_snapshot_match(T)` has a meaning at some arguments, so its goal says something. -/
def enum_snapshot_match.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "enum_snapshot_match" (Ts.map Shape.size) []

/-- Signature of `eval_circuit(T)`. -/
def eval_circuit : Signature :=
  ⟨[pointer .addMod, pointer .mulMod, .cells 4, .cells 1, .cells 4, bounded 0 0, bounded 1 1],
   [[pointer .addMod, pointer .mulMod, .cells 5], [pointer .addMod, pointer .mulMod, .cells 6, .cells 8]]⟩
/-- Every meaning of `eval_circuit(T)` keeps to its signature. -/
def eval_circuit.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "eval_circuit" [T.size] [] eval_circuit
/-- `eval_circuit(T)` has a meaning at some arguments, so its goal says something. -/
def eval_circuit.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "eval_circuit" [T.size] []

/-- Signature of `felt252_add`. -/
def felt252_add : Signature :=
  ⟨[felt, felt],
   [[felt]]⟩
/-- Every meaning of `felt252_add` keeps to its signature. -/
def felt252_add.Goal (g : Grade) : Prop :=
  Meets g "felt252_add" [] [] felt252_add
/-- `felt252_add` has a meaning at some arguments, so its goal says something. -/
def felt252_add.Applies : Prop :=
  Means "felt252_add" [] []

/-- Signature of `felt252_add_const(c)`. -/
def felt252_add_const : Signature :=
  ⟨[felt],
   [[felt]]⟩
/-- Every meaning of `felt252_add_const(c)` keeps to its signature. -/
def felt252_add_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), Meets g "felt252_add_const" [] [c] felt252_add_const
/-- `felt252_add_const(c)` has a meaning at some arguments, so its goal says something. -/
def felt252_add_const.Applies : Prop :=
  ∃ (c : Int), Means "felt252_add_const" [] [c]

/-- Signature of `felt252_const(c)`. -/
def felt252_const : Signature :=
  ⟨[],
   [[felt]]⟩
/-- Every meaning of `felt252_const(c)` keeps to its signature. -/
def felt252_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), Meets g "felt252_const" [] [c] felt252_const
/-- `felt252_const(c)` has a meaning at some arguments, so its goal says something. -/
def felt252_const.Applies : Prop :=
  ∃ (c : Int), Means "felt252_const" [] [c]

/-- Signature of `felt252_dict_entry_finalize(T)`. -/
def felt252_dict_entry_finalize (T : Shape) : Signature :=
  ⟨[.cells 1, T],
   [[.cells 1]]⟩
/-- Every meaning of `felt252_dict_entry_finalize(T)` keeps to its signature. -/
def felt252_dict_entry_finalize.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "felt252_dict_entry_finalize" [T.size] [] (felt252_dict_entry_finalize T)
/-- `felt252_dict_entry_finalize(T)` has a meaning at some arguments, so its goal says something. -/
def felt252_dict_entry_finalize.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "felt252_dict_entry_finalize" [T.size] []

/-- Signature of `felt252_dict_entry_get(T)`. -/
def felt252_dict_entry_get (T : Shape) : Signature :=
  ⟨[.cells 1, felt],
   [[.cells 1, T]]⟩
/-- Every meaning of `felt252_dict_entry_get(T)` keeps to its signature. -/
def felt252_dict_entry_get.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "felt252_dict_entry_get" [T.size] [] (felt252_dict_entry_get T)
/-- `felt252_dict_entry_get(T)` has a meaning at some arguments, so its goal says something. -/
def felt252_dict_entry_get.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "felt252_dict_entry_get" [T.size] []

/-- Signature of `felt252_dict_new(T)`. -/
def felt252_dict_new : Signature :=
  ⟨[pointer .segmentArena],
   [[pointer .segmentArena, .cells 1]]⟩
/-- Every meaning of `felt252_dict_new(T)` keeps to its signature. -/
def felt252_dict_new.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "felt252_dict_new" [T.size] [] felt252_dict_new
/-- `felt252_dict_new(T)` has a meaning at some arguments, so its goal says something. -/
def felt252_dict_new.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "felt252_dict_new" [T.size] []

/-- Signature of `felt252_dict_squash(T)`. -/
def felt252_dict_squash : Signature :=
  ⟨[rc, gas, pointer .segmentArena, .cells 1],
   [[rc, gas, pointer .segmentArena, .cells 2]]⟩
/-- Every meaning of `felt252_dict_squash(T)` keeps to its signature. -/
def felt252_dict_squash.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "felt252_dict_squash" [T.size] [] felt252_dict_squash
/-- `felt252_dict_squash(T)` has a meaning at some arguments, so its goal says something. -/
def felt252_dict_squash.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "felt252_dict_squash" [T.size] []

/-- Signature of `felt252_div`. -/
def felt252_div : Signature :=
  ⟨[felt, nonzero felt],
   [[felt]]⟩
/-- Every meaning of `felt252_div` keeps to its signature. -/
def felt252_div.Goal (g : Grade) : Prop :=
  Meets g "felt252_div" [] [] felt252_div
/-- `felt252_div` has a meaning at some arguments, so its goal says something. -/
def felt252_div.Applies : Prop :=
  Means "felt252_div" [] []

/-- Signature of `felt252_div_const(c)`. -/
def felt252_div_const : Signature :=
  ⟨[felt],
   [[felt]]⟩
/-- Every meaning of `felt252_div_const(c)` keeps to its signature. -/
def felt252_div_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (c % 3618502788666131213697322783095070105623107215331596699973092056135872020481) ≠ 0 → Meets g "felt252_div_const" [] [c] felt252_div_const
/-- `felt252_div_const(c)` has a meaning at some arguments, so its goal says something. -/
def felt252_div_const.Applies : Prop :=
  ∃ (c : Int), (c % 3618502788666131213697322783095070105623107215331596699973092056135872020481) ≠ 0 ∧ Means "felt252_div_const" [] [c]

/-- Signature of `felt252_is_zero`. -/
def felt252_is_zero : Signature :=
  ⟨[felt],
   [[], [nonzero felt]]⟩
/-- Every meaning of `felt252_is_zero` keeps to its signature. -/
def felt252_is_zero.Goal (g : Grade) : Prop :=
  Meets g "felt252_is_zero" [] [] felt252_is_zero
/-- `felt252_is_zero` has a meaning at some arguments, so its goal says something. -/
def felt252_is_zero.Applies : Prop :=
  Means "felt252_is_zero" [] []

/-- Signature of `felt252_mul`. -/
def felt252_mul : Signature :=
  ⟨[felt, felt],
   [[felt]]⟩
/-- Every meaning of `felt252_mul` keeps to its signature. -/
def felt252_mul.Goal (g : Grade) : Prop :=
  Meets g "felt252_mul" [] [] felt252_mul
/-- `felt252_mul` has a meaning at some arguments, so its goal says something. -/
def felt252_mul.Applies : Prop :=
  Means "felt252_mul" [] []

/-- Signature of `felt252_mul_const(c)`. -/
def felt252_mul_const : Signature :=
  ⟨[felt],
   [[felt]]⟩
/-- Every meaning of `felt252_mul_const(c)` keeps to its signature. -/
def felt252_mul_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), Meets g "felt252_mul_const" [] [c] felt252_mul_const
/-- `felt252_mul_const(c)` has a meaning at some arguments, so its goal says something. -/
def felt252_mul_const.Applies : Prop :=
  ∃ (c : Int), Means "felt252_mul_const" [] [c]

/-- Signature of `felt252_sub`. -/
def felt252_sub : Signature :=
  ⟨[felt, felt],
   [[felt]]⟩
/-- Every meaning of `felt252_sub` keeps to its signature. -/
def felt252_sub.Goal (g : Grade) : Prop :=
  Meets g "felt252_sub" [] [] felt252_sub
/-- `felt252_sub` has a meaning at some arguments, so its goal says something. -/
def felt252_sub.Applies : Prop :=
  Means "felt252_sub" [] []

/-- Signature of `felt252_sub_const(c)`. -/
def felt252_sub_const : Signature :=
  ⟨[felt],
   [[felt]]⟩
/-- Every meaning of `felt252_sub_const(c)` keeps to its signature. -/
def felt252_sub_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), Meets g "felt252_sub_const" [] [c] felt252_sub_const
/-- `felt252_sub_const(c)` has a meaning at some arguments, so its goal says something. -/
def felt252_sub_const.Applies : Prop :=
  ∃ (c : Int), Means "felt252_sub_const" [] [c]

/-- Signature of `finalize_locals`. -/
def finalize_locals : Signature :=
  ⟨[],
   [[]]⟩
/-- Every meaning of `finalize_locals` keeps to its signature. -/
def finalize_locals.Goal (g : Grade) : Prop :=
  Meets g "finalize_locals" [] [] finalize_locals
/-- `finalize_locals` has a meaning at some arguments, so its goal says something. -/
def finalize_locals.Applies : Prop :=
  Means "finalize_locals" [] []

/-- Signature of `gas_reserve_create`. -/
def gas_reserve_create : Signature :=
  ⟨[rc, gas, uint 128],
   [[rc, gas, .cells 1], [rc, gas]]⟩
/-- Every meaning of `gas_reserve_create` keeps to its signature. -/
def gas_reserve_create.Goal (g : Grade) : Prop :=
  Meets g "gas_reserve_create" [] [] gas_reserve_create
/-- `gas_reserve_create` has a meaning at some arguments, so its goal says something. -/
def gas_reserve_create.Applies : Prop :=
  Means "gas_reserve_create" [] []

/-- Signature of `gas_reserve_utilize`. -/
def gas_reserve_utilize : Signature :=
  ⟨[gas, .cells 1],
   [[gas]]⟩
/-- Every meaning of `gas_reserve_utilize` keeps to its signature. -/
def gas_reserve_utilize.Goal (g : Grade) : Prop :=
  Meets g "gas_reserve_utilize" [] [] gas_reserve_utilize
/-- `gas_reserve_utilize` has a meaning at some arguments, so its goal says something. -/
def gas_reserve_utilize.Applies : Prop :=
  Means "gas_reserve_utilize" [] []

/-- Signature of `get_available_gas`. -/
def get_available_gas : Signature :=
  ⟨[gas],
   [[gas, uint 128]]⟩
/-- Every meaning of `get_available_gas` keeps to its signature. -/
def get_available_gas.Goal (g : Grade) : Prop :=
  Meets g "get_available_gas" [] [] get_available_gas
/-- `get_available_gas` has a meaning at some arguments, so its goal says something. -/
def get_available_gas.Applies : Prop :=
  Means "get_available_gas" [] []

/-- Signature of `get_block_hash_syscall`. -/
def get_block_hash_syscall : Signature :=
  ⟨[gas, pointer .system, uint 64],
   [[gas, pointer .system, felt], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `get_block_hash_syscall` keeps to its signature. -/
def get_block_hash_syscall.Goal (g : Grade) : Prop :=
  Meets g "get_block_hash_syscall" [] [] get_block_hash_syscall
/-- `get_block_hash_syscall` has a meaning at some arguments, so its goal says something. -/
def get_block_hash_syscall.Applies : Prop :=
  Means "get_block_hash_syscall" [] []

/-- Signature of `get_builtin_costs`. -/
def get_builtin_costs : Signature :=
  ⟨[],
   [[pointer .builtinCosts]]⟩
/-- Every meaning of `get_builtin_costs` keeps to its signature. -/
def get_builtin_costs.Goal (g : Grade) : Prop :=
  Meets g "get_builtin_costs" [] [] get_builtin_costs
/-- `get_builtin_costs` has a meaning at some arguments, so its goal says something. -/
def get_builtin_costs.Applies : Prop :=
  Means "get_builtin_costs" [] []

/-- Signature of `get_circuit_descriptor(T)`. -/
def get_circuit_descriptor : Signature :=
  ⟨[],
   [[.cells 4]]⟩
/-- Every meaning of `get_circuit_descriptor(T)` keeps to its signature. -/
def get_circuit_descriptor.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "get_circuit_descriptor" [T.size] [] get_circuit_descriptor
/-- `get_circuit_descriptor(T)` has a meaning at some arguments, so its goal says something. -/
def get_circuit_descriptor.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "get_circuit_descriptor" [T.size] []

/-- Signature of `get_circuit_output(T, G)`. -/
def get_circuit_output (id : String → Nat) : Signature :=
  ⟨[.cells 5],
   [[record (id "u384<bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335>") [bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335], .cells 8]]⟩
/-- Every meaning of `get_circuit_output(T, G)` keeps to its signature. -/
def get_circuit_output.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat) (T : Shape) (G : Shape), T.uniform → G.uniform → Meets g "get_circuit_output" ([T.size] ++ [G.size]) [] (get_circuit_output id)
/-- `get_circuit_output(T, G)` has a meaning at some arguments, so its goal says something. -/
def get_circuit_output.Applies : Prop :=
  ∃ (T : Shape) (G : Shape), T.uniform ∧ G.uniform ∧ Means "get_circuit_output" ([T.size] ++ [G.size]) []

/-- Signature of `get_class_hash_at_syscall`. -/
def get_class_hash_at_syscall : Signature :=
  ⟨[gas, pointer .system, address .contract],
   [[gas, pointer .system, address .classHash], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `get_class_hash_at_syscall` keeps to its signature. -/
def get_class_hash_at_syscall.Goal (g : Grade) : Prop :=
  Meets g "get_class_hash_at_syscall" [] [] get_class_hash_at_syscall
/-- `get_class_hash_at_syscall` has a meaning at some arguments, so its goal says something. -/
def get_class_hash_at_syscall.Applies : Prop :=
  Means "get_class_hash_at_syscall" [] []

/-- Signature of `get_execution_info_syscall`. -/
def get_execution_info_syscall : Signature :=
  ⟨[gas, pointer .system],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `get_execution_info_syscall` keeps to its signature. -/
def get_execution_info_syscall.Goal (g : Grade) : Prop :=
  Meets g "get_execution_info_syscall" [] [] get_execution_info_syscall
/-- `get_execution_info_syscall` has a meaning at some arguments, so its goal says something. -/
def get_execution_info_syscall.Applies : Prop :=
  Means "get_execution_info_syscall" [] []

/-- Signature of `get_execution_info_v2_syscall`. -/
def get_execution_info_v2_syscall : Signature :=
  ⟨[gas, pointer .system],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `get_execution_info_v2_syscall` keeps to its signature. -/
def get_execution_info_v2_syscall.Goal (g : Grade) : Prop :=
  Meets g "get_execution_info_v2_syscall" [] [] get_execution_info_v2_syscall
/-- `get_execution_info_v2_syscall` has a meaning at some arguments, so its goal says something. -/
def get_execution_info_v2_syscall.Applies : Prop :=
  Means "get_execution_info_v2_syscall" [] []

/-- Signature of `get_execution_info_v3_syscall`. -/
def get_execution_info_v3_syscall : Signature :=
  ⟨[gas, pointer .system],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `get_execution_info_v3_syscall` keeps to its signature. -/
def get_execution_info_v3_syscall.Goal (g : Grade) : Prop :=
  Meets g "get_execution_info_v3_syscall" [] [] get_execution_info_v3_syscall
/-- `get_execution_info_v3_syscall` has a meaning at some arguments, so its goal says something. -/
def get_execution_info_v3_syscall.Applies : Prop :=
  Means "get_execution_info_v3_syscall" [] []

/-- Signature of `get_unspent_gas`. -/
def get_unspent_gas : Signature :=
  ⟨[gas],
   [[gas, uint 128]]⟩
/-- Every meaning of `get_unspent_gas` keeps to its signature. -/
def get_unspent_gas.Goal (g : Grade) : Prop :=
  Meets g "get_unspent_gas" [] [] get_unspent_gas
/-- `get_unspent_gas` has a meaning at some arguments, so its goal says something. -/
def get_unspent_gas.Applies : Prop :=
  Means "get_unspent_gas" [] []

/-- Signature of `hades_permutation`. -/
def hades_permutation : Signature :=
  ⟨[pointer .poseidon, felt, felt, felt],
   [[pointer .poseidon, felt, felt, felt]]⟩
/-- Every meaning of `hades_permutation` keeps to its signature. -/
def hades_permutation.Goal (g : Grade) : Prop :=
  Meets g "hades_permutation" [] [] hades_permutation
/-- `hades_permutation` has a meaning at some arguments, so its goal says something. -/
def hades_permutation.Applies : Prop :=
  Means "hades_permutation" [] []

/-- Signature of `i128_const(c)`. -/
def i128_const : Signature :=
  ⟨[],
   [[int 128]]⟩
/-- Every meaning of `i128_const(c)` keeps to its signature. -/
def i128_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), ((-170141183460469231731687303715884105728) ≤ c ∧ c < 170141183460469231731687303715884105728) → Meets g "i128_const" [] [c] i128_const
/-- `i128_const(c)` has a meaning at some arguments, so its goal says something. -/
def i128_const.Applies : Prop :=
  ∃ (c : Int), ((-170141183460469231731687303715884105728) ≤ c ∧ c < 170141183460469231731687303715884105728) ∧ Means "i128_const" [] [c]

/-- Signature of `i128_diff`. -/
def i128_diff : Signature :=
  ⟨[rc, int 128, int 128],
   [[rc, uint 128], [rc, uint 128]]⟩
/-- Every meaning of `i128_diff` keeps to its signature. -/
def i128_diff.Goal (g : Grade) : Prop :=
  Meets g "i128_diff" [] [] i128_diff
/-- `i128_diff` has a meaning at some arguments, so its goal says something. -/
def i128_diff.Applies : Prop :=
  Means "i128_diff" [] []

/-- Signature of `i128_eq`. -/
def i128_eq : Signature :=
  ⟨[int 128, int 128],
   [[], []]⟩
/-- Every meaning of `i128_eq` keeps to its signature. -/
def i128_eq.Goal (g : Grade) : Prop :=
  Meets g "i128_eq" [] [] i128_eq
/-- `i128_eq` has a meaning at some arguments, so its goal says something. -/
def i128_eq.Applies : Prop :=
  Means "i128_eq" [] []

/-- Signature of `i128_overflowing_add_impl`. -/
def i128_overflowing_add_impl : Signature :=
  ⟨[rc, int 128, int 128],
   [[rc, int 128], [rc, int 128], [rc, int 128]]⟩
/-- Every meaning of `i128_overflowing_add_impl` keeps to its signature. -/
def i128_overflowing_add_impl.Goal (g : Grade) : Prop :=
  Meets g "i128_overflowing_add_impl" [] [] i128_overflowing_add_impl
/-- `i128_overflowing_add_impl` has a meaning at some arguments, so its goal says something. -/
def i128_overflowing_add_impl.Applies : Prop :=
  Means "i128_overflowing_add_impl" [] []

/-- Signature of `i128_overflowing_sub_impl`. -/
def i128_overflowing_sub_impl : Signature :=
  ⟨[rc, int 128, int 128],
   [[rc, int 128], [rc, int 128], [rc, int 128]]⟩
/-- Every meaning of `i128_overflowing_sub_impl` keeps to its signature. -/
def i128_overflowing_sub_impl.Goal (g : Grade) : Prop :=
  Meets g "i128_overflowing_sub_impl" [] [] i128_overflowing_sub_impl
/-- `i128_overflowing_sub_impl` has a meaning at some arguments, so its goal says something. -/
def i128_overflowing_sub_impl.Applies : Prop :=
  Means "i128_overflowing_sub_impl" [] []

/-- Signature of `i128_to_felt252`. -/
def i128_to_felt252 : Signature :=
  ⟨[int 128],
   [[felt]]⟩
/-- Every meaning of `i128_to_felt252` keeps to its signature. -/
def i128_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "i128_to_felt252" [] [] i128_to_felt252
/-- `i128_to_felt252` has a meaning at some arguments, so its goal says something. -/
def i128_to_felt252.Applies : Prop :=
  Means "i128_to_felt252" [] []

/-- Signature of `i128_try_from_felt252`. -/
def i128_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, int 128], [rc]]⟩
/-- Every meaning of `i128_try_from_felt252` keeps to its signature. -/
def i128_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "i128_try_from_felt252" [] [] i128_try_from_felt252
/-- `i128_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def i128_try_from_felt252.Applies : Prop :=
  Means "i128_try_from_felt252" [] []

/-- Signature of `i16_const(c)`. -/
def i16_const : Signature :=
  ⟨[],
   [[int 16]]⟩
/-- Every meaning of `i16_const(c)` keeps to its signature. -/
def i16_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), ((-32768) ≤ c ∧ c < 32768) → Meets g "i16_const" [] [c] i16_const
/-- `i16_const(c)` has a meaning at some arguments, so its goal says something. -/
def i16_const.Applies : Prop :=
  ∃ (c : Int), ((-32768) ≤ c ∧ c < 32768) ∧ Means "i16_const" [] [c]

/-- Signature of `i16_diff`. -/
def i16_diff : Signature :=
  ⟨[rc, int 16, int 16],
   [[rc, uint 16], [rc, uint 16]]⟩
/-- Every meaning of `i16_diff` keeps to its signature. -/
def i16_diff.Goal (g : Grade) : Prop :=
  Meets g "i16_diff" [] [] i16_diff
/-- `i16_diff` has a meaning at some arguments, so its goal says something. -/
def i16_diff.Applies : Prop :=
  Means "i16_diff" [] []

/-- Signature of `i16_eq`. -/
def i16_eq : Signature :=
  ⟨[int 16, int 16],
   [[], []]⟩
/-- Every meaning of `i16_eq` keeps to its signature. -/
def i16_eq.Goal (g : Grade) : Prop :=
  Meets g "i16_eq" [] [] i16_eq
/-- `i16_eq` has a meaning at some arguments, so its goal says something. -/
def i16_eq.Applies : Prop :=
  Means "i16_eq" [] []

/-- Signature of `i16_overflowing_add_impl`. -/
def i16_overflowing_add_impl : Signature :=
  ⟨[rc, int 16, int 16],
   [[rc, int 16], [rc, int 16], [rc, int 16]]⟩
/-- Every meaning of `i16_overflowing_add_impl` keeps to its signature. -/
def i16_overflowing_add_impl.Goal (g : Grade) : Prop :=
  Meets g "i16_overflowing_add_impl" [] [] i16_overflowing_add_impl
/-- `i16_overflowing_add_impl` has a meaning at some arguments, so its goal says something. -/
def i16_overflowing_add_impl.Applies : Prop :=
  Means "i16_overflowing_add_impl" [] []

/-- Signature of `i16_overflowing_sub_impl`. -/
def i16_overflowing_sub_impl : Signature :=
  ⟨[rc, int 16, int 16],
   [[rc, int 16], [rc, int 16], [rc, int 16]]⟩
/-- Every meaning of `i16_overflowing_sub_impl` keeps to its signature. -/
def i16_overflowing_sub_impl.Goal (g : Grade) : Prop :=
  Meets g "i16_overflowing_sub_impl" [] [] i16_overflowing_sub_impl
/-- `i16_overflowing_sub_impl` has a meaning at some arguments, so its goal says something. -/
def i16_overflowing_sub_impl.Applies : Prop :=
  Means "i16_overflowing_sub_impl" [] []

/-- Signature of `i16_to_felt252`. -/
def i16_to_felt252 : Signature :=
  ⟨[int 16],
   [[felt]]⟩
/-- Every meaning of `i16_to_felt252` keeps to its signature. -/
def i16_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "i16_to_felt252" [] [] i16_to_felt252
/-- `i16_to_felt252` has a meaning at some arguments, so its goal says something. -/
def i16_to_felt252.Applies : Prop :=
  Means "i16_to_felt252" [] []

/-- Signature of `i16_try_from_felt252`. -/
def i16_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, int 16], [rc]]⟩
/-- Every meaning of `i16_try_from_felt252` keeps to its signature. -/
def i16_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "i16_try_from_felt252" [] [] i16_try_from_felt252
/-- `i16_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def i16_try_from_felt252.Applies : Prop :=
  Means "i16_try_from_felt252" [] []

/-- Signature of `i16_wide_mul`. -/
def i16_wide_mul : Signature :=
  ⟨[int 16, int 16],
   [[int 32]]⟩
/-- Every meaning of `i16_wide_mul` keeps to its signature. -/
def i16_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "i16_wide_mul" [] [] i16_wide_mul
/-- `i16_wide_mul` has a meaning at some arguments, so its goal says something. -/
def i16_wide_mul.Applies : Prop :=
  Means "i16_wide_mul" [] []

/-- Signature of `i32_const(c)`. -/
def i32_const : Signature :=
  ⟨[],
   [[int 32]]⟩
/-- Every meaning of `i32_const(c)` keeps to its signature. -/
def i32_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), ((-2147483648) ≤ c ∧ c < 2147483648) → Meets g "i32_const" [] [c] i32_const
/-- `i32_const(c)` has a meaning at some arguments, so its goal says something. -/
def i32_const.Applies : Prop :=
  ∃ (c : Int), ((-2147483648) ≤ c ∧ c < 2147483648) ∧ Means "i32_const" [] [c]

/-- Signature of `i32_diff`. -/
def i32_diff : Signature :=
  ⟨[rc, int 32, int 32],
   [[rc, uint 32], [rc, uint 32]]⟩
/-- Every meaning of `i32_diff` keeps to its signature. -/
def i32_diff.Goal (g : Grade) : Prop :=
  Meets g "i32_diff" [] [] i32_diff
/-- `i32_diff` has a meaning at some arguments, so its goal says something. -/
def i32_diff.Applies : Prop :=
  Means "i32_diff" [] []

/-- Signature of `i32_eq`. -/
def i32_eq : Signature :=
  ⟨[int 32, int 32],
   [[], []]⟩
/-- Every meaning of `i32_eq` keeps to its signature. -/
def i32_eq.Goal (g : Grade) : Prop :=
  Meets g "i32_eq" [] [] i32_eq
/-- `i32_eq` has a meaning at some arguments, so its goal says something. -/
def i32_eq.Applies : Prop :=
  Means "i32_eq" [] []

/-- Signature of `i32_overflowing_add_impl`. -/
def i32_overflowing_add_impl : Signature :=
  ⟨[rc, int 32, int 32],
   [[rc, int 32], [rc, int 32], [rc, int 32]]⟩
/-- Every meaning of `i32_overflowing_add_impl` keeps to its signature. -/
def i32_overflowing_add_impl.Goal (g : Grade) : Prop :=
  Meets g "i32_overflowing_add_impl" [] [] i32_overflowing_add_impl
/-- `i32_overflowing_add_impl` has a meaning at some arguments, so its goal says something. -/
def i32_overflowing_add_impl.Applies : Prop :=
  Means "i32_overflowing_add_impl" [] []

/-- Signature of `i32_overflowing_sub_impl`. -/
def i32_overflowing_sub_impl : Signature :=
  ⟨[rc, int 32, int 32],
   [[rc, int 32], [rc, int 32], [rc, int 32]]⟩
/-- Every meaning of `i32_overflowing_sub_impl` keeps to its signature. -/
def i32_overflowing_sub_impl.Goal (g : Grade) : Prop :=
  Meets g "i32_overflowing_sub_impl" [] [] i32_overflowing_sub_impl
/-- `i32_overflowing_sub_impl` has a meaning at some arguments, so its goal says something. -/
def i32_overflowing_sub_impl.Applies : Prop :=
  Means "i32_overflowing_sub_impl" [] []

/-- Signature of `i32_to_felt252`. -/
def i32_to_felt252 : Signature :=
  ⟨[int 32],
   [[felt]]⟩
/-- Every meaning of `i32_to_felt252` keeps to its signature. -/
def i32_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "i32_to_felt252" [] [] i32_to_felt252
/-- `i32_to_felt252` has a meaning at some arguments, so its goal says something. -/
def i32_to_felt252.Applies : Prop :=
  Means "i32_to_felt252" [] []

/-- Signature of `i32_try_from_felt252`. -/
def i32_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, int 32], [rc]]⟩
/-- Every meaning of `i32_try_from_felt252` keeps to its signature. -/
def i32_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "i32_try_from_felt252" [] [] i32_try_from_felt252
/-- `i32_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def i32_try_from_felt252.Applies : Prop :=
  Means "i32_try_from_felt252" [] []

/-- Signature of `i32_wide_mul`. -/
def i32_wide_mul : Signature :=
  ⟨[int 32, int 32],
   [[int 64]]⟩
/-- Every meaning of `i32_wide_mul` keeps to its signature. -/
def i32_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "i32_wide_mul" [] [] i32_wide_mul
/-- `i32_wide_mul` has a meaning at some arguments, so its goal says something. -/
def i32_wide_mul.Applies : Prop :=
  Means "i32_wide_mul" [] []

/-- Signature of `i64_const(c)`. -/
def i64_const : Signature :=
  ⟨[],
   [[int 64]]⟩
/-- Every meaning of `i64_const(c)` keeps to its signature. -/
def i64_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), ((-9223372036854775808) ≤ c ∧ c < 9223372036854775808) → Meets g "i64_const" [] [c] i64_const
/-- `i64_const(c)` has a meaning at some arguments, so its goal says something. -/
def i64_const.Applies : Prop :=
  ∃ (c : Int), ((-9223372036854775808) ≤ c ∧ c < 9223372036854775808) ∧ Means "i64_const" [] [c]

/-- Signature of `i64_diff`. -/
def i64_diff : Signature :=
  ⟨[rc, int 64, int 64],
   [[rc, uint 64], [rc, uint 64]]⟩
/-- Every meaning of `i64_diff` keeps to its signature. -/
def i64_diff.Goal (g : Grade) : Prop :=
  Meets g "i64_diff" [] [] i64_diff
/-- `i64_diff` has a meaning at some arguments, so its goal says something. -/
def i64_diff.Applies : Prop :=
  Means "i64_diff" [] []

/-- Signature of `i64_eq`. -/
def i64_eq : Signature :=
  ⟨[int 64, int 64],
   [[], []]⟩
/-- Every meaning of `i64_eq` keeps to its signature. -/
def i64_eq.Goal (g : Grade) : Prop :=
  Meets g "i64_eq" [] [] i64_eq
/-- `i64_eq` has a meaning at some arguments, so its goal says something. -/
def i64_eq.Applies : Prop :=
  Means "i64_eq" [] []

/-- Signature of `i64_overflowing_add_impl`. -/
def i64_overflowing_add_impl : Signature :=
  ⟨[rc, int 64, int 64],
   [[rc, int 64], [rc, int 64], [rc, int 64]]⟩
/-- Every meaning of `i64_overflowing_add_impl` keeps to its signature. -/
def i64_overflowing_add_impl.Goal (g : Grade) : Prop :=
  Meets g "i64_overflowing_add_impl" [] [] i64_overflowing_add_impl
/-- `i64_overflowing_add_impl` has a meaning at some arguments, so its goal says something. -/
def i64_overflowing_add_impl.Applies : Prop :=
  Means "i64_overflowing_add_impl" [] []

/-- Signature of `i64_overflowing_sub_impl`. -/
def i64_overflowing_sub_impl : Signature :=
  ⟨[rc, int 64, int 64],
   [[rc, int 64], [rc, int 64], [rc, int 64]]⟩
/-- Every meaning of `i64_overflowing_sub_impl` keeps to its signature. -/
def i64_overflowing_sub_impl.Goal (g : Grade) : Prop :=
  Meets g "i64_overflowing_sub_impl" [] [] i64_overflowing_sub_impl
/-- `i64_overflowing_sub_impl` has a meaning at some arguments, so its goal says something. -/
def i64_overflowing_sub_impl.Applies : Prop :=
  Means "i64_overflowing_sub_impl" [] []

/-- Signature of `i64_to_felt252`. -/
def i64_to_felt252 : Signature :=
  ⟨[int 64],
   [[felt]]⟩
/-- Every meaning of `i64_to_felt252` keeps to its signature. -/
def i64_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "i64_to_felt252" [] [] i64_to_felt252
/-- `i64_to_felt252` has a meaning at some arguments, so its goal says something. -/
def i64_to_felt252.Applies : Prop :=
  Means "i64_to_felt252" [] []

/-- Signature of `i64_try_from_felt252`. -/
def i64_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, int 64], [rc]]⟩
/-- Every meaning of `i64_try_from_felt252` keeps to its signature. -/
def i64_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "i64_try_from_felt252" [] [] i64_try_from_felt252
/-- `i64_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def i64_try_from_felt252.Applies : Prop :=
  Means "i64_try_from_felt252" [] []

/-- Signature of `i64_wide_mul`. -/
def i64_wide_mul : Signature :=
  ⟨[int 64, int 64],
   [[int 128]]⟩
/-- Every meaning of `i64_wide_mul` keeps to its signature. -/
def i64_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "i64_wide_mul" [] [] i64_wide_mul
/-- `i64_wide_mul` has a meaning at some arguments, so its goal says something. -/
def i64_wide_mul.Applies : Prop :=
  Means "i64_wide_mul" [] []

/-- Signature of `i8_const(c)`. -/
def i8_const : Signature :=
  ⟨[],
   [[int 8]]⟩
/-- Every meaning of `i8_const(c)` keeps to its signature. -/
def i8_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), ((-128) ≤ c ∧ c < 128) → Meets g "i8_const" [] [c] i8_const
/-- `i8_const(c)` has a meaning at some arguments, so its goal says something. -/
def i8_const.Applies : Prop :=
  ∃ (c : Int), ((-128) ≤ c ∧ c < 128) ∧ Means "i8_const" [] [c]

/-- Signature of `i8_diff`. -/
def i8_diff : Signature :=
  ⟨[rc, int 8, int 8],
   [[rc, uint 8], [rc, uint 8]]⟩
/-- Every meaning of `i8_diff` keeps to its signature. -/
def i8_diff.Goal (g : Grade) : Prop :=
  Meets g "i8_diff" [] [] i8_diff
/-- `i8_diff` has a meaning at some arguments, so its goal says something. -/
def i8_diff.Applies : Prop :=
  Means "i8_diff" [] []

/-- Signature of `i8_eq`. -/
def i8_eq : Signature :=
  ⟨[int 8, int 8],
   [[], []]⟩
/-- Every meaning of `i8_eq` keeps to its signature. -/
def i8_eq.Goal (g : Grade) : Prop :=
  Meets g "i8_eq" [] [] i8_eq
/-- `i8_eq` has a meaning at some arguments, so its goal says something. -/
def i8_eq.Applies : Prop :=
  Means "i8_eq" [] []

/-- Signature of `i8_overflowing_add_impl`. -/
def i8_overflowing_add_impl : Signature :=
  ⟨[rc, int 8, int 8],
   [[rc, int 8], [rc, int 8], [rc, int 8]]⟩
/-- Every meaning of `i8_overflowing_add_impl` keeps to its signature. -/
def i8_overflowing_add_impl.Goal (g : Grade) : Prop :=
  Meets g "i8_overflowing_add_impl" [] [] i8_overflowing_add_impl
/-- `i8_overflowing_add_impl` has a meaning at some arguments, so its goal says something. -/
def i8_overflowing_add_impl.Applies : Prop :=
  Means "i8_overflowing_add_impl" [] []

/-- Signature of `i8_overflowing_sub_impl`. -/
def i8_overflowing_sub_impl : Signature :=
  ⟨[rc, int 8, int 8],
   [[rc, int 8], [rc, int 8], [rc, int 8]]⟩
/-- Every meaning of `i8_overflowing_sub_impl` keeps to its signature. -/
def i8_overflowing_sub_impl.Goal (g : Grade) : Prop :=
  Meets g "i8_overflowing_sub_impl" [] [] i8_overflowing_sub_impl
/-- `i8_overflowing_sub_impl` has a meaning at some arguments, so its goal says something. -/
def i8_overflowing_sub_impl.Applies : Prop :=
  Means "i8_overflowing_sub_impl" [] []

/-- Signature of `i8_to_felt252`. -/
def i8_to_felt252 : Signature :=
  ⟨[int 8],
   [[felt]]⟩
/-- Every meaning of `i8_to_felt252` keeps to its signature. -/
def i8_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "i8_to_felt252" [] [] i8_to_felt252
/-- `i8_to_felt252` has a meaning at some arguments, so its goal says something. -/
def i8_to_felt252.Applies : Prop :=
  Means "i8_to_felt252" [] []

/-- Signature of `i8_try_from_felt252`. -/
def i8_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, int 8], [rc]]⟩
/-- Every meaning of `i8_try_from_felt252` keeps to its signature. -/
def i8_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "i8_try_from_felt252" [] [] i8_try_from_felt252
/-- `i8_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def i8_try_from_felt252.Applies : Prop :=
  Means "i8_try_from_felt252" [] []

/-- Signature of `i8_wide_mul`. -/
def i8_wide_mul : Signature :=
  ⟨[int 8, int 8],
   [[int 16]]⟩
/-- Every meaning of `i8_wide_mul` keeps to its signature. -/
def i8_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "i8_wide_mul" [] [] i8_wide_mul
/-- `i8_wide_mul` has a meaning at some arguments, so its goal says something. -/
def i8_wide_mul.Applies : Prop :=
  Means "i8_wide_mul" [] []

/-- Signature of `init_circuit_data(T)`. -/
def init_circuit_data : Signature :=
  ⟨[pointer .rangeCheck96],
   [[pointer .rangeCheck96, .cells 2]]⟩
/-- Every meaning of `init_circuit_data(T)` keeps to its signature. -/
def init_circuit_data.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "init_circuit_data" [T.size] [] init_circuit_data
/-- `init_circuit_data(T)` has a meaning at some arguments, so its goal says something. -/
def init_circuit_data.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "init_circuit_data" [T.size] []

/-- Signature of `int_range_pop_front(T)`. -/
def int_range_pop_front (T : Shape) : Signature :=
  ⟨[.cells 2],
   [[], [.cells 2, T]]⟩
/-- Every meaning of `int_range_pop_front(T)` keeps to its signature. -/
def int_range_pop_front.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "int_range_pop_front" [T.size] [] (int_range_pop_front T)
/-- `int_range_pop_front(T)` has a meaning at some arguments, so its goal says something. -/
def int_range_pop_front.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "int_range_pop_front" [T.size] []

/-- Signature of `int_range_try_new(T)`. -/
def int_range_try_new (T : Shape) : Signature :=
  ⟨[rc, T, T],
   [[rc, .cells 2], [rc, .cells 2]]⟩
/-- Every meaning of `int_range_try_new(T)` keeps to its signature. -/
def int_range_try_new.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "int_range_try_new" [T.size] [] (int_range_try_new T)
/-- `int_range_try_new(T)` has a meaning at some arguments, so its goal says something. -/
def int_range_try_new.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "int_range_try_new" [T.size] []

/-- Signature of `into_box(T)`. -/
def into_box (T : Shape) : Signature :=
  ⟨[T],
   [[.cells 1]]⟩
/-- Every meaning of `into_box(T)` keeps to its signature. -/
def into_box.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "into_box" [T.size] [] (into_box T)
/-- `into_box(T)` has a meaning at some arguments, so its goal says something. -/
def into_box.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "into_box" [T.size] []

/-- Signature of `into_u96_guarantee(T)`. -/
def into_u96_guarantee (T : Shape) : Signature :=
  ⟨[T],
   [[.cells 1]]⟩
/-- Every meaning of `into_u96_guarantee(T)` keeps to its signature. -/
def into_u96_guarantee.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "into_u96_guarantee" [T.size] [] (into_u96_guarantee T)
/-- `into_u96_guarantee(T)` has a meaning at some arguments, so its goal says something. -/
def into_u96_guarantee.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "into_u96_guarantee" [T.size] []

/-- Signature of `jump`. -/
def jump : Signature :=
  ⟨[],
   [[]]⟩
/-- Every meaning of `jump` keeps to its signature. -/
def jump.Goal (g : Grade) : Prop :=
  Meets g "jump" [] [] jump
/-- `jump` has a meaning at some arguments, so its goal says something. -/
def jump.Applies : Prop :=
  Means "jump" [] []

/-- Signature of `keccak_syscall`. -/
def keccak_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, record (id "span_u64<.cells 2>") [.cells 2]],
   [[gas, pointer .system, record (id "u256<uint 128, uint 128>") [uint 128, uint 128]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `keccak_syscall` keeps to its signature. -/
def keccak_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "keccak_syscall" [] [] (keccak_syscall id)
/-- `keccak_syscall` has a meaning at some arguments, so its goal says something. -/
def keccak_syscall.Applies : Prop :=
  Means "keccak_syscall" [] []

/-- Signature of `library_call_syscall`. -/
def library_call_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, address .classHash, felt, record (id "span_felt<.cells 2>") [.cells 2]],
   [[gas, pointer .system, record (id "span_felt<.cells 2>") [.cells 2]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `library_call_syscall` keeps to its signature. -/
def library_call_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "library_call_syscall" [] [] (library_call_syscall id)
/-- `library_call_syscall` has a meaning at some arguments, so its goal says something. -/
def library_call_syscall.Applies : Prop :=
  Means "library_call_syscall" [] []

/-- Signature of `local_into_box(T)`. -/
def local_into_box (T : Shape) : Signature :=
  ⟨[T],
   [[.cells 1]]⟩
/-- Every meaning of `local_into_box(T)` keeps to its signature. -/
def local_into_box.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "local_into_box" [T.size] [] (local_into_box T)
/-- `local_into_box(T)` has a meaning at some arguments, so its goal says something. -/
def local_into_box.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "local_into_box" [T.size] []

/-- Signature of `m31_add`. -/
def m31_add : Signature :=
  ⟨[bounded 0 2147483646, bounded 0 2147483646],
   [[bounded 0 2147483646]]⟩
/-- Every meaning of `m31_add` keeps to its signature. -/
def m31_add.Goal (g : Grade) : Prop :=
  Meets g "m31_add" [] [] m31_add
/-- `m31_add` has a meaning at some arguments, so its goal says something. -/
def m31_add.Applies : Prop :=
  Means "m31_add" [] []

/-- Signature of `m31_div`. -/
def m31_div : Signature :=
  ⟨[bounded 0 2147483646, nonzero (bounded 0 2147483646)],
   [[bounded 0 2147483646]]⟩
/-- Every meaning of `m31_div` keeps to its signature. -/
def m31_div.Goal (g : Grade) : Prop :=
  Meets g "m31_div" [] [] m31_div
/-- `m31_div` has a meaning at some arguments, so its goal says something. -/
def m31_div.Applies : Prop :=
  Means "m31_div" [] []

/-- Signature of `m31_mul`. -/
def m31_mul : Signature :=
  ⟨[bounded 0 2147483646, bounded 0 2147483646],
   [[bounded 0 2147483646]]⟩
/-- Every meaning of `m31_mul` keeps to its signature. -/
def m31_mul.Goal (g : Grade) : Prop :=
  Meets g "m31_mul" [] [] m31_mul
/-- `m31_mul` has a meaning at some arguments, so its goal says something. -/
def m31_mul.Applies : Prop :=
  Means "m31_mul" [] []

/-- Signature of `m31_sub`. -/
def m31_sub : Signature :=
  ⟨[bounded 0 2147483646, bounded 0 2147483646],
   [[bounded 0 2147483646]]⟩
/-- Every meaning of `m31_sub` keeps to its signature. -/
def m31_sub.Goal (g : Grade) : Prop :=
  Meets g "m31_sub" [] [] m31_sub
/-- `m31_sub` has a meaning at some arguments, so its goal says something. -/
def m31_sub.Applies : Prop :=
  Means "m31_sub" [] []

/-- Signature of `match_nullable(T)`. -/
def match_nullable : Signature :=
  ⟨[.cells 1],
   [[], [.cells 1]]⟩
/-- Every meaning of `match_nullable(T)` keeps to its signature. -/
def match_nullable.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "match_nullable" [T.size] [] match_nullable
/-- `match_nullable(T)` has a meaning at some arguments, so its goal says something. -/
def match_nullable.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "match_nullable" [T.size] []

/-- Signature of `meta_tx_v0_syscall`. -/
def meta_tx_v0_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, address .contract, felt, record (id "span_felt<.cells 2>") [.cells 2], record (id "span_felt<.cells 2>") [.cells 2]],
   [[gas, pointer .system, record (id "span_felt<.cells 2>") [.cells 2]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `meta_tx_v0_syscall` keeps to its signature. -/
def meta_tx_v0_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "meta_tx_v0_syscall" [] [] (meta_tx_v0_syscall id)
/-- `meta_tx_v0_syscall` has a meaning at some arguments, so its goal says something. -/
def meta_tx_v0_syscall.Applies : Prop :=
  Means "meta_tx_v0_syscall" [] []

/-- Signature of `null(T)`. -/
def null : Signature :=
  ⟨[],
   [[.cells 1]]⟩
/-- Every meaning of `null(T)` keeps to its signature. -/
def null.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "null" [T.size] [] null
/-- `null(T)` has a meaning at some arguments, so its goal says something. -/
def null.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "null" [T.size] []

/-- Signature of `nullable_forward_snapshot(T)`. -/
def nullable_forward_snapshot : Signature :=
  ⟨[.cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `nullable_forward_snapshot(T)` keeps to its signature. -/
def nullable_forward_snapshot.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "nullable_forward_snapshot" [T.size] [] nullable_forward_snapshot
/-- `nullable_forward_snapshot(T)` has a meaning at some arguments, so its goal says something. -/
def nullable_forward_snapshot.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "nullable_forward_snapshot" [T.size] []

/-- Signature of `nullable_from_box(T)`. -/
def nullable_from_box : Signature :=
  ⟨[.cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `nullable_from_box(T)` keeps to its signature. -/
def nullable_from_box.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "nullable_from_box" [T.size] [] nullable_from_box
/-- `nullable_from_box(T)` has a meaning at some arguments, so its goal says something. -/
def nullable_from_box.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "nullable_from_box" [T.size] []

/-- Signature of `pedersen`. -/
def pedersen : Signature :=
  ⟨[pointer .pedersen, felt, felt],
   [[pointer .pedersen, felt]]⟩
/-- Every meaning of `pedersen` keeps to its signature. -/
def pedersen.Goal (g : Grade) : Prop :=
  Meets g "pedersen" [] [] pedersen
/-- `pedersen` has a meaning at some arguments, so its goal says something. -/
def pedersen.Applies : Prop :=
  Means "pedersen" [] []

/-- Signature of `print`. -/
def print : Signature :=
  ⟨[.cells 2],
   [[]]⟩
/-- Every meaning of `print` keeps to its signature. -/
def print.Goal (g : Grade) : Prop :=
  Meets g "print" [] [] print
/-- `print` has a meaning at some arguments, so its goal says something. -/
def print.Applies : Prop :=
  Means "print" [] []

/-- Signature of `qm31_add`. -/
def qm31_add : Signature :=
  ⟨[.cells 1, .cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `qm31_add` keeps to its signature. -/
def qm31_add.Goal (g : Grade) : Prop :=
  Meets g "qm31_add" [] [] qm31_add
/-- `qm31_add` has a meaning at some arguments, so its goal says something. -/
def qm31_add.Applies : Prop :=
  Means "qm31_add" [] []

/-- Signature of `qm31_const(a, b, c, d)`. -/
def qm31_const : Signature :=
  ⟨[],
   [[.cells 1]]⟩
/-- Every meaning of `qm31_const(a, b, c, d)` keeps to its signature. -/
def qm31_const.Goal (g : Grade) : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (d : Int), Meets g "qm31_const" [] [a, b, c, d] qm31_const
/-- `qm31_const(a, b, c, d)` has a meaning at some arguments, so its goal says something. -/
def qm31_const.Applies : Prop :=
  ∃ (a : Int) (b : Int) (c : Int) (d : Int), Means "qm31_const" [] [a, b, c, d]

/-- Signature of `qm31_div`. -/
def qm31_div : Signature :=
  ⟨[.cells 1, nonzero (.cells 1)],
   [[.cells 1]]⟩
/-- Every meaning of `qm31_div` keeps to its signature. -/
def qm31_div.Goal (g : Grade) : Prop :=
  Meets g "qm31_div" [] [] qm31_div
/-- `qm31_div` has a meaning at some arguments, so its goal says something. -/
def qm31_div.Applies : Prop :=
  Means "qm31_div" [] []

/-- Signature of `qm31_from_m31`. -/
def qm31_from_m31 : Signature :=
  ⟨[bounded 0 2147483646],
   [[.cells 1]]⟩
/-- Every meaning of `qm31_from_m31` keeps to its signature. -/
def qm31_from_m31.Goal (g : Grade) : Prop :=
  Meets g "qm31_from_m31" [] [] qm31_from_m31
/-- `qm31_from_m31` has a meaning at some arguments, so its goal says something. -/
def qm31_from_m31.Applies : Prop :=
  Means "qm31_from_m31" [] []

/-- Signature of `qm31_is_zero`. -/
def qm31_is_zero : Signature :=
  ⟨[.cells 1],
   [[], [nonzero (.cells 1)]]⟩
/-- Every meaning of `qm31_is_zero` keeps to its signature. -/
def qm31_is_zero.Goal (g : Grade) : Prop :=
  Meets g "qm31_is_zero" [] [] qm31_is_zero
/-- `qm31_is_zero` has a meaning at some arguments, so its goal says something. -/
def qm31_is_zero.Applies : Prop :=
  Means "qm31_is_zero" [] []

/-- Signature of `qm31_mul`. -/
def qm31_mul : Signature :=
  ⟨[.cells 1, .cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `qm31_mul` keeps to its signature. -/
def qm31_mul.Goal (g : Grade) : Prop :=
  Meets g "qm31_mul" [] [] qm31_mul
/-- `qm31_mul` has a meaning at some arguments, so its goal says something. -/
def qm31_mul.Applies : Prop :=
  Means "qm31_mul" [] []

/-- Signature of `qm31_pack`. -/
def qm31_pack : Signature :=
  ⟨[bounded 0 2147483646, bounded 0 2147483646, bounded 0 2147483646, bounded 0 2147483646],
   [[.cells 1]]⟩
/-- Every meaning of `qm31_pack` keeps to its signature. -/
def qm31_pack.Goal (g : Grade) : Prop :=
  Meets g "qm31_pack" [] [] qm31_pack
/-- `qm31_pack` has a meaning at some arguments, so its goal says something. -/
def qm31_pack.Applies : Prop :=
  Means "qm31_pack" [] []

/-- Signature of `qm31_sub`. -/
def qm31_sub : Signature :=
  ⟨[.cells 1, .cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `qm31_sub` keeps to its signature. -/
def qm31_sub.Goal (g : Grade) : Prop :=
  Meets g "qm31_sub" [] [] qm31_sub
/-- `qm31_sub` has a meaning at some arguments, so its goal says something. -/
def qm31_sub.Applies : Prop :=
  Means "qm31_sub" [] []

/-- Signature of `qm31_unpack`. -/
def qm31_unpack : Signature :=
  ⟨[rc, .cells 1],
   [[rc, bounded 0 2147483646, bounded 0 2147483646, bounded 0 2147483646, bounded 0 2147483646]]⟩
/-- Every meaning of `qm31_unpack` keeps to its signature. -/
def qm31_unpack.Goal (g : Grade) : Prop :=
  Meets g "qm31_unpack" [] [] qm31_unpack
/-- `qm31_unpack` has a meaning at some arguments, so its goal says something. -/
def qm31_unpack.Applies : Prop :=
  Means "qm31_unpack" [] []

/-- Signature of `redeposit_gas`. -/
def redeposit_gas : Signature :=
  ⟨[gas],
   [[gas]]⟩
/-- Every meaning of `redeposit_gas` keeps to its signature. -/
def redeposit_gas.Goal (g : Grade) : Prop :=
  Meets g "redeposit_gas" [] [] redeposit_gas
/-- `redeposit_gas` has a meaning at some arguments, so its goal says something. -/
def redeposit_gas.Applies : Prop :=
  Means "redeposit_gas" [] []

/-- Signature of `rename(T)`. -/
def rename (T : Shape) : Signature :=
  ⟨[T],
   [[T]]⟩
/-- Every meaning of `rename(T)` keeps to its signature. -/
def rename.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "rename" [T.size] [] (rename T)
/-- `rename(T)` has a meaning at some arguments, so its goal says something. -/
def rename.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "rename" [T.size] []

/-- Signature of `replace_class_syscall`. -/
def replace_class_syscall : Signature :=
  ⟨[gas, pointer .system, address .classHash],
   [[gas, pointer .system], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `replace_class_syscall` keeps to its signature. -/
def replace_class_syscall.Goal (g : Grade) : Prop :=
  Meets g "replace_class_syscall" [] [] replace_class_syscall
/-- `replace_class_syscall` has a meaning at some arguments, so its goal says something. -/
def replace_class_syscall.Applies : Prop :=
  Means "replace_class_syscall" [] []

/-- Signature of `revoke_ap_tracking`. -/
def revoke_ap_tracking : Signature :=
  ⟨[],
   [[]]⟩
/-- Every meaning of `revoke_ap_tracking` keeps to its signature. -/
def revoke_ap_tracking.Goal (g : Grade) : Prop :=
  Meets g "revoke_ap_tracking" [] [] revoke_ap_tracking
/-- `revoke_ap_tracking` has a meaning at some arguments, so its goal says something. -/
def revoke_ap_tracking.Applies : Prop :=
  Means "revoke_ap_tracking" [] []

/-- Signature of `secp256k1_add_syscall`. -/
def secp256k1_add_syscall : Signature :=
  ⟨[gas, pointer .system, .cells 1, .cells 1],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256k1_add_syscall` keeps to its signature. -/
def secp256k1_add_syscall.Goal (g : Grade) : Prop :=
  Meets g "secp256k1_add_syscall" [] [] secp256k1_add_syscall
/-- `secp256k1_add_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256k1_add_syscall.Applies : Prop :=
  Means "secp256k1_add_syscall" [] []

/-- Signature of `secp256k1_get_point_from_x_syscall`. -/
def secp256k1_get_point_from_x_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[gas, pointer .system, choice (id "option_k1<.cells 1, tuple>") [.cells 1, record (id "tuple") []]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256k1_get_point_from_x_syscall` keeps to its signature. -/
def secp256k1_get_point_from_x_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256k1_get_point_from_x_syscall" [] [] (secp256k1_get_point_from_x_syscall id)
/-- `secp256k1_get_point_from_x_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256k1_get_point_from_x_syscall.Applies : Prop :=
  Means "secp256k1_get_point_from_x_syscall" [] []

/-- Signature of `secp256k1_get_xy_syscall`. -/
def secp256k1_get_xy_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, .cells 1],
   [[gas, pointer .system, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], record (id "u256<uint 128, uint 128>") [uint 128, uint 128]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256k1_get_xy_syscall` keeps to its signature. -/
def secp256k1_get_xy_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256k1_get_xy_syscall" [] [] (secp256k1_get_xy_syscall id)
/-- `secp256k1_get_xy_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256k1_get_xy_syscall.Applies : Prop :=
  Means "secp256k1_get_xy_syscall" [] []

/-- Signature of `secp256k1_mul_syscall`. -/
def secp256k1_mul_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, .cells 1, record (id "u256<uint 128, uint 128>") [uint 128, uint 128]],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256k1_mul_syscall` keeps to its signature. -/
def secp256k1_mul_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256k1_mul_syscall" [] [] (secp256k1_mul_syscall id)
/-- `secp256k1_mul_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256k1_mul_syscall.Applies : Prop :=
  Means "secp256k1_mul_syscall" [] []

/-- Signature of `secp256k1_new_syscall`. -/
def secp256k1_new_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], record (id "u256<uint 128, uint 128>") [uint 128, uint 128]],
   [[gas, pointer .system, choice (id "option_k1<.cells 1, tuple>") [.cells 1, record (id "tuple") []]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256k1_new_syscall` keeps to its signature. -/
def secp256k1_new_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256k1_new_syscall" [] [] (secp256k1_new_syscall id)
/-- `secp256k1_new_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256k1_new_syscall.Applies : Prop :=
  Means "secp256k1_new_syscall" [] []

/-- Signature of `secp256r1_add_syscall`. -/
def secp256r1_add_syscall : Signature :=
  ⟨[gas, pointer .system, .cells 1, .cells 1],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256r1_add_syscall` keeps to its signature. -/
def secp256r1_add_syscall.Goal (g : Grade) : Prop :=
  Meets g "secp256r1_add_syscall" [] [] secp256r1_add_syscall
/-- `secp256r1_add_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256r1_add_syscall.Applies : Prop :=
  Means "secp256r1_add_syscall" [] []

/-- Signature of `secp256r1_get_point_from_x_syscall`. -/
def secp256r1_get_point_from_x_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], choice (id "bool<tuple, tuple>") [record (id "tuple") [], record (id "tuple") []]],
   [[gas, pointer .system, choice (id "option_r1<.cells 1, tuple>") [.cells 1, record (id "tuple") []]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256r1_get_point_from_x_syscall` keeps to its signature. -/
def secp256r1_get_point_from_x_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256r1_get_point_from_x_syscall" [] [] (secp256r1_get_point_from_x_syscall id)
/-- `secp256r1_get_point_from_x_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256r1_get_point_from_x_syscall.Applies : Prop :=
  Means "secp256r1_get_point_from_x_syscall" [] []

/-- Signature of `secp256r1_get_xy_syscall`. -/
def secp256r1_get_xy_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, .cells 1],
   [[gas, pointer .system, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], record (id "u256<uint 128, uint 128>") [uint 128, uint 128]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256r1_get_xy_syscall` keeps to its signature. -/
def secp256r1_get_xy_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256r1_get_xy_syscall" [] [] (secp256r1_get_xy_syscall id)
/-- `secp256r1_get_xy_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256r1_get_xy_syscall.Applies : Prop :=
  Means "secp256r1_get_xy_syscall" [] []

/-- Signature of `secp256r1_mul_syscall`. -/
def secp256r1_mul_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, .cells 1, record (id "u256<uint 128, uint 128>") [uint 128, uint 128]],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256r1_mul_syscall` keeps to its signature. -/
def secp256r1_mul_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256r1_mul_syscall" [] [] (secp256r1_mul_syscall id)
/-- `secp256r1_mul_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256r1_mul_syscall.Applies : Prop :=
  Means "secp256r1_mul_syscall" [] []

/-- Signature of `secp256r1_new_syscall`. -/
def secp256r1_new_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], record (id "u256<uint 128, uint 128>") [uint 128, uint 128]],
   [[gas, pointer .system, choice (id "option_r1<.cells 1, tuple>") [.cells 1, record (id "tuple") []]], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `secp256r1_new_syscall` keeps to its signature. -/
def secp256r1_new_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "secp256r1_new_syscall" [] [] (secp256r1_new_syscall id)
/-- `secp256r1_new_syscall` has a meaning at some arguments, so its goal says something. -/
def secp256r1_new_syscall.Applies : Prop :=
  Means "secp256r1_new_syscall" [] []

/-- Signature of `send_message_to_l1_syscall`. -/
def send_message_to_l1_syscall (id : String → Nat) : Signature :=
  ⟨[gas, pointer .system, felt, record (id "span_felt<.cells 2>") [.cells 2]],
   [[gas, pointer .system], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `send_message_to_l1_syscall` keeps to its signature. -/
def send_message_to_l1_syscall.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "send_message_to_l1_syscall" [] [] (send_message_to_l1_syscall id)
/-- `send_message_to_l1_syscall` has a meaning at some arguments, so its goal says something. -/
def send_message_to_l1_syscall.Applies : Prop :=
  Means "send_message_to_l1_syscall" [] []

/-- Signature of `sha256_process_block_syscall`. -/
def sha256_process_block_syscall : Signature :=
  ⟨[gas, pointer .system, .cells 1, .cells 1],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `sha256_process_block_syscall` keeps to its signature. -/
def sha256_process_block_syscall.Goal (g : Grade) : Prop :=
  Meets g "sha256_process_block_syscall" [] [] sha256_process_block_syscall
/-- `sha256_process_block_syscall` has a meaning at some arguments, so its goal says something. -/
def sha256_process_block_syscall.Applies : Prop :=
  Means "sha256_process_block_syscall" [] []

/-- Signature of `sha256_state_handle_digest`. -/
def sha256_state_handle_digest : Signature :=
  ⟨[.cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `sha256_state_handle_digest` keeps to its signature. -/
def sha256_state_handle_digest.Goal (g : Grade) : Prop :=
  Meets g "sha256_state_handle_digest" [] [] sha256_state_handle_digest
/-- `sha256_state_handle_digest` has a meaning at some arguments, so its goal says something. -/
def sha256_state_handle_digest.Applies : Prop :=
  Means "sha256_state_handle_digest" [] []

/-- Signature of `sha256_state_handle_init`. -/
def sha256_state_handle_init : Signature :=
  ⟨[.cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `sha256_state_handle_init` keeps to its signature. -/
def sha256_state_handle_init.Goal (g : Grade) : Prop :=
  Meets g "sha256_state_handle_init" [] [] sha256_state_handle_init
/-- `sha256_state_handle_init` has a meaning at some arguments, so its goal says something. -/
def sha256_state_handle_init.Applies : Prop :=
  Means "sha256_state_handle_init" [] []

/-- Signature of `sha512_process_block_syscall`. -/
def sha512_process_block_syscall : Signature :=
  ⟨[gas, pointer .system, .cells 1, .cells 1],
   [[gas, pointer .system, .cells 1], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `sha512_process_block_syscall` keeps to its signature. -/
def sha512_process_block_syscall.Goal (g : Grade) : Prop :=
  Meets g "sha512_process_block_syscall" [] [] sha512_process_block_syscall
/-- `sha512_process_block_syscall` has a meaning at some arguments, so its goal says something. -/
def sha512_process_block_syscall.Applies : Prop :=
  Means "sha512_process_block_syscall" [] []

/-- Signature of `sha512_state_handle_digest`. -/
def sha512_state_handle_digest : Signature :=
  ⟨[.cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `sha512_state_handle_digest` keeps to its signature. -/
def sha512_state_handle_digest.Goal (g : Grade) : Prop :=
  Meets g "sha512_state_handle_digest" [] [] sha512_state_handle_digest
/-- `sha512_state_handle_digest` has a meaning at some arguments, so its goal says something. -/
def sha512_state_handle_digest.Applies : Prop :=
  Means "sha512_state_handle_digest" [] []

/-- Signature of `sha512_state_handle_init`. -/
def sha512_state_handle_init : Signature :=
  ⟨[.cells 1],
   [[.cells 1]]⟩
/-- Every meaning of `sha512_state_handle_init` keeps to its signature. -/
def sha512_state_handle_init.Goal (g : Grade) : Prop :=
  Meets g "sha512_state_handle_init" [] [] sha512_state_handle_init
/-- `sha512_state_handle_init` has a meaning at some arguments, so its goal says something. -/
def sha512_state_handle_init.Applies : Prop :=
  Means "sha512_state_handle_init" [] []

/-- Signature of `snapshot_take(T)`. -/
def snapshot_take (T : Shape) : Signature :=
  ⟨[T],
   [[T, T]]⟩
/-- Every meaning of `snapshot_take(T)` keeps to its signature. -/
def snapshot_take.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "snapshot_take" [T.size] [] (snapshot_take T)
/-- `snapshot_take(T)` has a meaning at some arguments, so its goal says something. -/
def snapshot_take.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "snapshot_take" [T.size] []

/-- Signature of `span_from_tuple(T)`. -/
def span_from_tuple : Signature :=
  ⟨[.cells 1],
   [[.cells 2]]⟩
/-- Every meaning of `span_from_tuple(T)` keeps to its signature. -/
def span_from_tuple.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "span_from_tuple" [T.size] [] span_from_tuple
/-- `span_from_tuple(T)` has a meaning at some arguments, so its goal says something. -/
def span_from_tuple.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "span_from_tuple" [T.size] []

/-- Signature of `squashed_felt252_dict_entries(T)`. -/
def squashed_felt252_dict_entries : Signature :=
  ⟨[.cells 2],
   [[.cells 2]]⟩
/-- Every meaning of `squashed_felt252_dict_entries(T)` keeps to its signature. -/
def squashed_felt252_dict_entries.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "squashed_felt252_dict_entries" [T.size] [] squashed_felt252_dict_entries
/-- `squashed_felt252_dict_entries(T)` has a meaning at some arguments, so its goal says something. -/
def squashed_felt252_dict_entries.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "squashed_felt252_dict_entries" [T.size] []

/-- Signature of `storage_address_from_base`. -/
def storage_address_from_base : Signature :=
  ⟨[.cells 1],
   [[address .storage]]⟩
/-- Every meaning of `storage_address_from_base` keeps to its signature. -/
def storage_address_from_base.Goal (g : Grade) : Prop :=
  Meets g "storage_address_from_base" [] [] storage_address_from_base
/-- `storage_address_from_base` has a meaning at some arguments, so its goal says something. -/
def storage_address_from_base.Applies : Prop :=
  Means "storage_address_from_base" [] []

/-- Signature of `storage_address_from_base_and_offset`. -/
def storage_address_from_base_and_offset : Signature :=
  ⟨[.cells 1, uint 8],
   [[address .storage]]⟩
/-- Every meaning of `storage_address_from_base_and_offset` keeps to its signature. -/
def storage_address_from_base_and_offset.Goal (g : Grade) : Prop :=
  Meets g "storage_address_from_base_and_offset" [] [] storage_address_from_base_and_offset
/-- `storage_address_from_base_and_offset` has a meaning at some arguments, so its goal says something. -/
def storage_address_from_base_and_offset.Applies : Prop :=
  Means "storage_address_from_base_and_offset" [] []

/-- Signature of `storage_address_to_felt252`. -/
def storage_address_to_felt252 : Signature :=
  ⟨[address .storage],
   [[felt]]⟩
/-- Every meaning of `storage_address_to_felt252` keeps to its signature. -/
def storage_address_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "storage_address_to_felt252" [] [] storage_address_to_felt252
/-- `storage_address_to_felt252` has a meaning at some arguments, so its goal says something. -/
def storage_address_to_felt252.Applies : Prop :=
  Means "storage_address_to_felt252" [] []

/-- Signature of `storage_address_try_from_felt252`. -/
def storage_address_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, address .storage], [rc]]⟩
/-- Every meaning of `storage_address_try_from_felt252` keeps to its signature. -/
def storage_address_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "storage_address_try_from_felt252" [] [] storage_address_try_from_felt252
/-- `storage_address_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def storage_address_try_from_felt252.Applies : Prop :=
  Means "storage_address_try_from_felt252" [] []

/-- Signature of `storage_base_address_const(c)`. -/
def storage_base_address_const : Signature :=
  ⟨[],
   [[.cells 1]]⟩
/-- Every meaning of `storage_base_address_const(c)` keeps to its signature. -/
def storage_base_address_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 3618502788666131106986593281521497120414687020801267626233049500247285300992) → Meets g "storage_base_address_const" [] [c] storage_base_address_const
/-- `storage_base_address_const(c)` has a meaning at some arguments, so its goal says something. -/
def storage_base_address_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 3618502788666131106986593281521497120414687020801267626233049500247285300992) ∧ Means "storage_base_address_const" [] [c]

/-- Signature of `storage_base_address_from_felt252`. -/
def storage_base_address_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, .cells 1]]⟩
/-- Every meaning of `storage_base_address_from_felt252` keeps to its signature. -/
def storage_base_address_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "storage_base_address_from_felt252" [] [] storage_base_address_from_felt252
/-- `storage_base_address_from_felt252` has a meaning at some arguments, so its goal says something. -/
def storage_base_address_from_felt252.Applies : Prop :=
  Means "storage_base_address_from_felt252" [] []

/-- Signature of `storage_read_syscall`. -/
def storage_read_syscall : Signature :=
  ⟨[gas, pointer .system, uint 32, address .storage],
   [[gas, pointer .system, felt], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `storage_read_syscall` keeps to its signature. -/
def storage_read_syscall.Goal (g : Grade) : Prop :=
  Meets g "storage_read_syscall" [] [] storage_read_syscall
/-- `storage_read_syscall` has a meaning at some arguments, so its goal says something. -/
def storage_read_syscall.Applies : Prop :=
  Means "storage_read_syscall" [] []

/-- Signature of `storage_write_syscall`. -/
def storage_write_syscall : Signature :=
  ⟨[gas, pointer .system, uint 32, address .storage, felt],
   [[gas, pointer .system], [gas, pointer .system, .cells 2]]⟩
/-- Every meaning of `storage_write_syscall` keeps to its signature. -/
def storage_write_syscall.Goal (g : Grade) : Prop :=
  Meets g "storage_write_syscall" [] [] storage_write_syscall
/-- `storage_write_syscall` has a meaning at some arguments, so its goal says something. -/
def storage_write_syscall.Applies : Prop :=
  Means "storage_write_syscall" [] []

/-- Signature of `store_local(T)`. -/
def store_local (T : Shape) : Signature :=
  ⟨[.cells T.size, T],
   [[T]]⟩
/-- Every meaning of `store_local(T)` keeps to its signature. -/
def store_local.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "store_local" [T.size] [] (store_local T)
/-- `store_local(T)` has a meaning at some arguments, so its goal says something. -/
def store_local.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "store_local" [T.size] []

/-- Signature of `store_temp(T)`. -/
def store_temp (T : Shape) : Signature :=
  ⟨[T],
   [[T]]⟩
/-- Every meaning of `store_temp(T)` keeps to its signature. -/
def store_temp.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "store_temp" [T.size] [] (store_temp T)
/-- `store_temp(T)` has a meaning at some arguments, so its goal says something. -/
def store_temp.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "store_temp" [T.size] []

/-- Signature of `struct_boxed_deconstruct(T)`. -/
def struct_boxed_deconstruct (Ts : List Shape) : Signature :=
  ⟨[.cells 1],
   [Ts.map fun _ => .cells 1]⟩
/-- Every meaning of `struct_boxed_deconstruct(T)` keeps to its signature. -/
def struct_boxed_deconstruct.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "struct_boxed_deconstruct" (Ts.map Shape.size) [] (struct_boxed_deconstruct Ts)
/-- `struct_boxed_deconstruct(T)` has a meaning at some arguments, so its goal says something. -/
def struct_boxed_deconstruct.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "struct_boxed_deconstruct" (Ts.map Shape.size) []

/-- Signature of `struct_construct(T)`. -/
def struct_construct (Ts : List Shape) : Signature :=
  ⟨Ts,
   [[row Ts]]⟩
/-- Every meaning of `struct_construct(T)` keeps to its signature. -/
def struct_construct.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "struct_construct" (Ts.map Shape.size) [] (struct_construct Ts)
/-- `struct_construct(T)` has a meaning at some arguments, so its goal says something. -/
def struct_construct.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "struct_construct" (Ts.map Shape.size) []

/-- Signature of `struct_deconstruct(T)`. -/
def struct_deconstruct (Ts : List Shape) : Signature :=
  ⟨[row Ts],
   [Ts]⟩
/-- Every meaning of `struct_deconstruct(T)` keeps to its signature. -/
def struct_deconstruct.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "struct_deconstruct" (Ts.map Shape.size) [] (struct_deconstruct Ts)
/-- `struct_deconstruct(T)` has a meaning at some arguments, so its goal says something. -/
def struct_deconstruct.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "struct_deconstruct" (Ts.map Shape.size) []

/-- Signature of `struct_snapshot_deconstruct(T)`. -/
def struct_snapshot_deconstruct (Ts : List Shape) : Signature :=
  ⟨[row Ts],
   [Ts]⟩
/-- Every meaning of `struct_snapshot_deconstruct(T)` keeps to its signature. -/
def struct_snapshot_deconstruct.Goal (g : Grade) : Prop :=
  ∀ (Ts : List Shape), Ts.all Shape.uniform → Meets g "struct_snapshot_deconstruct" (Ts.map Shape.size) [] (struct_snapshot_deconstruct Ts)
/-- `struct_snapshot_deconstruct(T)` has a meaning at some arguments, so its goal says something. -/
def struct_snapshot_deconstruct.Applies : Prop :=
  ∃ (Ts : List Shape), Ts.all Shape.uniform ∧ Means "struct_snapshot_deconstruct" (Ts.map Shape.size) []

/-- Signature of `trace(flag)`. -/
def trace : Signature :=
  ⟨[],
   [[]]⟩
/-- Every meaning of `trace(flag)` keeps to its signature. -/
def trace.Goal (g : Grade) : Prop :=
  ∀ (flag : Int), Meets g "trace" [] [flag] trace
/-- `trace(flag)` has a meaning at some arguments, so its goal says something. -/
def trace.Applies : Prop :=
  ∃ (flag : Int), Means "trace" [] [flag]

/-- Signature of `try_into_circuit_modulus`. -/
def try_into_circuit_modulus (id : String → Nat) : Signature :=
  ⟨[record (id "tuple<bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335>") [bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335, bounded 0 79228162514264337593543950335]],
   [[.cells 4], []]⟩
/-- Every meaning of `try_into_circuit_modulus` keeps to its signature. -/
def try_into_circuit_modulus.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "try_into_circuit_modulus" [] [] (try_into_circuit_modulus id)
/-- `try_into_circuit_modulus` has a meaning at some arguments, so its goal says something. -/
def try_into_circuit_modulus.Applies : Prop :=
  Means "try_into_circuit_modulus" [] []

/-- Signature of `tuple_from_span(T)`. -/
def tuple_from_span : Signature :=
  ⟨[.cells 2],
   [[.cells 1], []]⟩
/-- Every meaning of `tuple_from_span(T)` keeps to its signature. -/
def tuple_from_span.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "tuple_from_span" [T.size] [] tuple_from_span
/-- `tuple_from_span(T)` has a meaning at some arguments, so its goal says something. -/
def tuple_from_span.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "tuple_from_span" [T.size] []

/-- Signature of `u128_byte_reverse`. -/
def u128_byte_reverse : Signature :=
  ⟨[pointer .bitwise, uint 128],
   [[pointer .bitwise, uint 128]]⟩
/-- Every meaning of `u128_byte_reverse` keeps to its signature. -/
def u128_byte_reverse.Goal (g : Grade) : Prop :=
  Meets g "u128_byte_reverse" [] [] u128_byte_reverse
/-- `u128_byte_reverse` has a meaning at some arguments, so its goal says something. -/
def u128_byte_reverse.Applies : Prop :=
  Means "u128_byte_reverse" [] []

/-- Signature of `u128_const(c)`. -/
def u128_const : Signature :=
  ⟨[],
   [[uint 128]]⟩
/-- Every meaning of `u128_const(c)` keeps to its signature. -/
def u128_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 340282366920938463463374607431768211456) → Meets g "u128_const" [] [c] u128_const
/-- `u128_const(c)` has a meaning at some arguments, so its goal says something. -/
def u128_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 340282366920938463463374607431768211456) ∧ Means "u128_const" [] [c]

/-- Signature of `u128_eq`. -/
def u128_eq : Signature :=
  ⟨[uint 128, uint 128],
   [[], []]⟩
/-- Every meaning of `u128_eq` keeps to its signature. -/
def u128_eq.Goal (g : Grade) : Prop :=
  Meets g "u128_eq" [] [] u128_eq
/-- `u128_eq` has a meaning at some arguments, so its goal says something. -/
def u128_eq.Applies : Prop :=
  Means "u128_eq" [] []

/-- Signature of `u128_guarantee_mul`. -/
def u128_guarantee_mul (id : String → Nat) : Signature :=
  ⟨[uint 128, uint 128],
   [[uint 128, uint 128, product (id "U128MulGuarantee")]]⟩
/-- Every meaning of `u128_guarantee_mul` keeps to its signature. -/
def u128_guarantee_mul.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "u128_guarantee_mul" [] [] (u128_guarantee_mul id)
/-- `u128_guarantee_mul` has a meaning at some arguments, so its goal says something. -/
def u128_guarantee_mul.Applies : Prop :=
  Means "u128_guarantee_mul" [] []

/-- Signature of `u128_is_zero`. -/
def u128_is_zero : Signature :=
  ⟨[uint 128],
   [[], [nonzero (uint 128)]]⟩
/-- Every meaning of `u128_is_zero` keeps to its signature. -/
def u128_is_zero.Goal (g : Grade) : Prop :=
  Meets g "u128_is_zero" [] [] u128_is_zero
/-- `u128_is_zero` has a meaning at some arguments, so its goal says something. -/
def u128_is_zero.Applies : Prop :=
  Means "u128_is_zero" [] []

/-- Signature of `u128_mul_guarantee_verify`. -/
def u128_mul_guarantee_verify (id : String → Nat) : Signature :=
  ⟨[rc, product (id "U128MulGuarantee")],
   [[rc]]⟩
/-- Every meaning of `u128_mul_guarantee_verify` keeps to its signature. -/
def u128_mul_guarantee_verify.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "u128_mul_guarantee_verify" [] [] (u128_mul_guarantee_verify id)
/-- `u128_mul_guarantee_verify` has a meaning at some arguments, so its goal says something. -/
def u128_mul_guarantee_verify.Applies : Prop :=
  Means "u128_mul_guarantee_verify" [] []

/-- Signature of `u128_overflowing_add`. -/
def u128_overflowing_add : Signature :=
  ⟨[rc, uint 128, uint 128],
   [[rc, uint 128], [rc, uint 128]]⟩
/-- Every meaning of `u128_overflowing_add` keeps to its signature. -/
def u128_overflowing_add.Goal (g : Grade) : Prop :=
  Meets g "u128_overflowing_add" [] [] u128_overflowing_add
/-- `u128_overflowing_add` has a meaning at some arguments, so its goal says something. -/
def u128_overflowing_add.Applies : Prop :=
  Means "u128_overflowing_add" [] []

/-- Signature of `u128_overflowing_sub`. -/
def u128_overflowing_sub : Signature :=
  ⟨[rc, uint 128, uint 128],
   [[rc, uint 128], [rc, uint 128]]⟩
/-- Every meaning of `u128_overflowing_sub` keeps to its signature. -/
def u128_overflowing_sub.Goal (g : Grade) : Prop :=
  Meets g "u128_overflowing_sub" [] [] u128_overflowing_sub
/-- `u128_overflowing_sub` has a meaning at some arguments, so its goal says something. -/
def u128_overflowing_sub.Applies : Prop :=
  Means "u128_overflowing_sub" [] []

/-- Signature of `u128_safe_divmod`. -/
def u128_safe_divmod : Signature :=
  ⟨[rc, uint 128, nonzero (uint 128)],
   [[rc, uint 128, uint 128]]⟩
/-- Every meaning of `u128_safe_divmod` keeps to its signature. -/
def u128_safe_divmod.Goal (g : Grade) : Prop :=
  Meets g "u128_safe_divmod" [] [] u128_safe_divmod
/-- `u128_safe_divmod` has a meaning at some arguments, so its goal says something. -/
def u128_safe_divmod.Applies : Prop :=
  Means "u128_safe_divmod" [] []

/-- Signature of `u128_sqrt`. -/
def u128_sqrt : Signature :=
  ⟨[rc, uint 128],
   [[rc, uint 64]]⟩
/-- Every meaning of `u128_sqrt` keeps to its signature. -/
def u128_sqrt.Goal (g : Grade) : Prop :=
  Meets g "u128_sqrt" [] [] u128_sqrt
/-- `u128_sqrt` has a meaning at some arguments, so its goal says something. -/
def u128_sqrt.Applies : Prop :=
  Means "u128_sqrt" [] []

/-- Signature of `u128_to_felt252`. -/
def u128_to_felt252 : Signature :=
  ⟨[uint 128],
   [[felt]]⟩
/-- Every meaning of `u128_to_felt252` keeps to its signature. -/
def u128_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "u128_to_felt252" [] [] u128_to_felt252
/-- `u128_to_felt252` has a meaning at some arguments, so its goal says something. -/
def u128_to_felt252.Applies : Prop :=
  Means "u128_to_felt252" [] []

/-- Signature of `u128_to_u32_guarantees`. -/
def u128_to_u32_guarantees : Signature :=
  ⟨[uint 128],
   [[.cells 1, .cells 1, .cells 1, .cells 1]]⟩
/-- Every meaning of `u128_to_u32_guarantees` keeps to its signature. -/
def u128_to_u32_guarantees.Goal (g : Grade) : Prop :=
  Meets g "u128_to_u32_guarantees" [] [] u128_to_u32_guarantees
/-- `u128_to_u32_guarantees` has a meaning at some arguments, so its goal says something. -/
def u128_to_u32_guarantees.Applies : Prop :=
  Means "u128_to_u32_guarantees" [] []

/-- Signature of `u128s_from_felt252`. -/
def u128s_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, uint 128], [rc, uint 128, uint 128]]⟩
/-- Every meaning of `u128s_from_felt252` keeps to its signature. -/
def u128s_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "u128s_from_felt252" [] [] u128s_from_felt252
/-- `u128s_from_felt252` has a meaning at some arguments, so its goal says something. -/
def u128s_from_felt252.Applies : Prop :=
  Means "u128s_from_felt252" [] []

/-- Signature of `u16_bitwise`. -/
def u16_bitwise : Signature :=
  ⟨[pointer .bitwise, uint 16, uint 16],
   [[pointer .bitwise, uint 16, uint 16, uint 16]]⟩
/-- Every meaning of `u16_bitwise` keeps to its signature. -/
def u16_bitwise.Goal (g : Grade) : Prop :=
  Meets g "u16_bitwise" [] [] u16_bitwise
/-- `u16_bitwise` has a meaning at some arguments, so its goal says something. -/
def u16_bitwise.Applies : Prop :=
  Means "u16_bitwise" [] []

/-- Signature of `u16_const(c)`. -/
def u16_const : Signature :=
  ⟨[],
   [[uint 16]]⟩
/-- Every meaning of `u16_const(c)` keeps to its signature. -/
def u16_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 65536) → Meets g "u16_const" [] [c] u16_const
/-- `u16_const(c)` has a meaning at some arguments, so its goal says something. -/
def u16_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 65536) ∧ Means "u16_const" [] [c]

/-- Signature of `u16_eq`. -/
def u16_eq : Signature :=
  ⟨[uint 16, uint 16],
   [[], []]⟩
/-- Every meaning of `u16_eq` keeps to its signature. -/
def u16_eq.Goal (g : Grade) : Prop :=
  Meets g "u16_eq" [] [] u16_eq
/-- `u16_eq` has a meaning at some arguments, so its goal says something. -/
def u16_eq.Applies : Prop :=
  Means "u16_eq" [] []

/-- Signature of `u16_is_zero`. -/
def u16_is_zero : Signature :=
  ⟨[uint 16],
   [[], [nonzero (uint 16)]]⟩
/-- Every meaning of `u16_is_zero` keeps to its signature. -/
def u16_is_zero.Goal (g : Grade) : Prop :=
  Meets g "u16_is_zero" [] [] u16_is_zero
/-- `u16_is_zero` has a meaning at some arguments, so its goal says something. -/
def u16_is_zero.Applies : Prop :=
  Means "u16_is_zero" [] []

/-- Signature of `u16_overflowing_add`. -/
def u16_overflowing_add : Signature :=
  ⟨[rc, uint 16, uint 16],
   [[rc, uint 16], [rc, uint 16]]⟩
/-- Every meaning of `u16_overflowing_add` keeps to its signature. -/
def u16_overflowing_add.Goal (g : Grade) : Prop :=
  Meets g "u16_overflowing_add" [] [] u16_overflowing_add
/-- `u16_overflowing_add` has a meaning at some arguments, so its goal says something. -/
def u16_overflowing_add.Applies : Prop :=
  Means "u16_overflowing_add" [] []

/-- Signature of `u16_overflowing_sub`. -/
def u16_overflowing_sub : Signature :=
  ⟨[rc, uint 16, uint 16],
   [[rc, uint 16], [rc, uint 16]]⟩
/-- Every meaning of `u16_overflowing_sub` keeps to its signature. -/
def u16_overflowing_sub.Goal (g : Grade) : Prop :=
  Meets g "u16_overflowing_sub" [] [] u16_overflowing_sub
/-- `u16_overflowing_sub` has a meaning at some arguments, so its goal says something. -/
def u16_overflowing_sub.Applies : Prop :=
  Means "u16_overflowing_sub" [] []

/-- Signature of `u16_safe_divmod`. -/
def u16_safe_divmod : Signature :=
  ⟨[rc, uint 16, nonzero (uint 16)],
   [[rc, uint 16, uint 16]]⟩
/-- Every meaning of `u16_safe_divmod` keeps to its signature. -/
def u16_safe_divmod.Goal (g : Grade) : Prop :=
  Meets g "u16_safe_divmod" [] [] u16_safe_divmod
/-- `u16_safe_divmod` has a meaning at some arguments, so its goal says something. -/
def u16_safe_divmod.Applies : Prop :=
  Means "u16_safe_divmod" [] []

/-- Signature of `u16_sqrt`. -/
def u16_sqrt : Signature :=
  ⟨[rc, uint 16],
   [[rc, uint 8]]⟩
/-- Every meaning of `u16_sqrt` keeps to its signature. -/
def u16_sqrt.Goal (g : Grade) : Prop :=
  Meets g "u16_sqrt" [] [] u16_sqrt
/-- `u16_sqrt` has a meaning at some arguments, so its goal says something. -/
def u16_sqrt.Applies : Prop :=
  Means "u16_sqrt" [] []

/-- Signature of `u16_to_felt252`. -/
def u16_to_felt252 : Signature :=
  ⟨[uint 16],
   [[felt]]⟩
/-- Every meaning of `u16_to_felt252` keeps to its signature. -/
def u16_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "u16_to_felt252" [] [] u16_to_felt252
/-- `u16_to_felt252` has a meaning at some arguments, so its goal says something. -/
def u16_to_felt252.Applies : Prop :=
  Means "u16_to_felt252" [] []

/-- Signature of `u16_try_from_felt252`. -/
def u16_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, uint 16], [rc]]⟩
/-- Every meaning of `u16_try_from_felt252` keeps to its signature. -/
def u16_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "u16_try_from_felt252" [] [] u16_try_from_felt252
/-- `u16_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def u16_try_from_felt252.Applies : Prop :=
  Means "u16_try_from_felt252" [] []

/-- Signature of `u16_wide_mul`. -/
def u16_wide_mul : Signature :=
  ⟨[uint 16, uint 16],
   [[uint 32]]⟩
/-- Every meaning of `u16_wide_mul` keeps to its signature. -/
def u16_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "u16_wide_mul" [] [] u16_wide_mul
/-- `u16_wide_mul` has a meaning at some arguments, so its goal says something. -/
def u16_wide_mul.Applies : Prop :=
  Means "u16_wide_mul" [] []

/-- Signature of `u256_guarantee_inv_mod_n`. -/
def u256_guarantee_inv_mod_n (id : String → Nat) : Signature :=
  ⟨[rc, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], nonzero (record (id "u256<uint 128, uint 128>") [uint 128, uint 128])],
   [[rc, nonzero (record (id "u256<uint 128, uint 128>") [uint 128, uint 128]), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee")], [rc, product (id "U128MulGuarantee"), product (id "U128MulGuarantee")]]⟩
/-- Every meaning of `u256_guarantee_inv_mod_n` keeps to its signature. -/
def u256_guarantee_inv_mod_n.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "u256_guarantee_inv_mod_n" [] [] (u256_guarantee_inv_mod_n id)
/-- `u256_guarantee_inv_mod_n` has a meaning at some arguments, so its goal says something. -/
def u256_guarantee_inv_mod_n.Applies : Prop :=
  Means "u256_guarantee_inv_mod_n" [] []

/-- Signature of `u256_is_zero`. -/
def u256_is_zero (id : String → Nat) : Signature :=
  ⟨[record (id "u256<uint 128, uint 128>") [uint 128, uint 128]],
   [[], [nonzero (record (id "u256<uint 128, uint 128>") [uint 128, uint 128])]]⟩
/-- Every meaning of `u256_is_zero` keeps to its signature. -/
def u256_is_zero.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "u256_is_zero" [] [] (u256_is_zero id)
/-- `u256_is_zero` has a meaning at some arguments, so its goal says something. -/
def u256_is_zero.Applies : Prop :=
  Means "u256_is_zero" [] []

/-- Signature of `u256_safe_divmod`. -/
def u256_safe_divmod (id : String → Nat) : Signature :=
  ⟨[rc, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], nonzero (record (id "u256<uint 128, uint 128>") [uint 128, uint 128])],
   [[rc, record (id "u256<uint 128, uint 128>") [uint 128, uint 128], record (id "u256<uint 128, uint 128>") [uint 128, uint 128], product (id "U128MulGuarantee")]]⟩
/-- Every meaning of `u256_safe_divmod` keeps to its signature. -/
def u256_safe_divmod.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "u256_safe_divmod" [] [] (u256_safe_divmod id)
/-- `u256_safe_divmod` has a meaning at some arguments, so its goal says something. -/
def u256_safe_divmod.Applies : Prop :=
  Means "u256_safe_divmod" [] []

/-- Signature of `u256_sqrt`. -/
def u256_sqrt (id : String → Nat) : Signature :=
  ⟨[rc, record (id "u256<uint 128, uint 128>") [uint 128, uint 128]],
   [[rc, uint 128]]⟩
/-- Every meaning of `u256_sqrt` keeps to its signature. -/
def u256_sqrt.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "u256_sqrt" [] [] (u256_sqrt id)
/-- `u256_sqrt` has a meaning at some arguments, so its goal says something. -/
def u256_sqrt.Applies : Prop :=
  Means "u256_sqrt" [] []

/-- Signature of `u32_bitwise`. -/
def u32_bitwise : Signature :=
  ⟨[pointer .bitwise, uint 32, uint 32],
   [[pointer .bitwise, uint 32, uint 32, uint 32]]⟩
/-- Every meaning of `u32_bitwise` keeps to its signature. -/
def u32_bitwise.Goal (g : Grade) : Prop :=
  Meets g "u32_bitwise" [] [] u32_bitwise
/-- `u32_bitwise` has a meaning at some arguments, so its goal says something. -/
def u32_bitwise.Applies : Prop :=
  Means "u32_bitwise" [] []

/-- Signature of `u32_const(c)`. -/
def u32_const : Signature :=
  ⟨[],
   [[uint 32]]⟩
/-- Every meaning of `u32_const(c)` keeps to its signature. -/
def u32_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 4294967296) → Meets g "u32_const" [] [c] u32_const
/-- `u32_const(c)` has a meaning at some arguments, so its goal says something. -/
def u32_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 4294967296) ∧ Means "u32_const" [] [c]

/-- Signature of `u32_eq`. -/
def u32_eq : Signature :=
  ⟨[uint 32, uint 32],
   [[], []]⟩
/-- Every meaning of `u32_eq` keeps to its signature. -/
def u32_eq.Goal (g : Grade) : Prop :=
  Meets g "u32_eq" [] [] u32_eq
/-- `u32_eq` has a meaning at some arguments, so its goal says something. -/
def u32_eq.Applies : Prop :=
  Means "u32_eq" [] []

/-- Signature of `u32_is_zero`. -/
def u32_is_zero : Signature :=
  ⟨[uint 32],
   [[], [nonzero (uint 32)]]⟩
/-- Every meaning of `u32_is_zero` keeps to its signature. -/
def u32_is_zero.Goal (g : Grade) : Prop :=
  Meets g "u32_is_zero" [] [] u32_is_zero
/-- `u32_is_zero` has a meaning at some arguments, so its goal says something. -/
def u32_is_zero.Applies : Prop :=
  Means "u32_is_zero" [] []

/-- Signature of `u32_overflowing_add`. -/
def u32_overflowing_add : Signature :=
  ⟨[rc, uint 32, uint 32],
   [[rc, uint 32], [rc, uint 32]]⟩
/-- Every meaning of `u32_overflowing_add` keeps to its signature. -/
def u32_overflowing_add.Goal (g : Grade) : Prop :=
  Meets g "u32_overflowing_add" [] [] u32_overflowing_add
/-- `u32_overflowing_add` has a meaning at some arguments, so its goal says something. -/
def u32_overflowing_add.Applies : Prop :=
  Means "u32_overflowing_add" [] []

/-- Signature of `u32_overflowing_sub`. -/
def u32_overflowing_sub : Signature :=
  ⟨[rc, uint 32, uint 32],
   [[rc, uint 32], [rc, uint 32]]⟩
/-- Every meaning of `u32_overflowing_sub` keeps to its signature. -/
def u32_overflowing_sub.Goal (g : Grade) : Prop :=
  Meets g "u32_overflowing_sub" [] [] u32_overflowing_sub
/-- `u32_overflowing_sub` has a meaning at some arguments, so its goal says something. -/
def u32_overflowing_sub.Applies : Prop :=
  Means "u32_overflowing_sub" [] []

/-- Signature of `u32_safe_divmod`. -/
def u32_safe_divmod : Signature :=
  ⟨[rc, uint 32, nonzero (uint 32)],
   [[rc, uint 32, uint 32]]⟩
/-- Every meaning of `u32_safe_divmod` keeps to its signature. -/
def u32_safe_divmod.Goal (g : Grade) : Prop :=
  Meets g "u32_safe_divmod" [] [] u32_safe_divmod
/-- `u32_safe_divmod` has a meaning at some arguments, so its goal says something. -/
def u32_safe_divmod.Applies : Prop :=
  Means "u32_safe_divmod" [] []

/-- Signature of `u32_sqrt`. -/
def u32_sqrt : Signature :=
  ⟨[rc, uint 32],
   [[rc, uint 16]]⟩
/-- Every meaning of `u32_sqrt` keeps to its signature. -/
def u32_sqrt.Goal (g : Grade) : Prop :=
  Meets g "u32_sqrt" [] [] u32_sqrt
/-- `u32_sqrt` has a meaning at some arguments, so its goal says something. -/
def u32_sqrt.Applies : Prop :=
  Means "u32_sqrt" [] []

/-- Signature of `u32_to_felt252`. -/
def u32_to_felt252 : Signature :=
  ⟨[uint 32],
   [[felt]]⟩
/-- Every meaning of `u32_to_felt252` keeps to its signature. -/
def u32_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "u32_to_felt252" [] [] u32_to_felt252
/-- `u32_to_felt252` has a meaning at some arguments, so its goal says something. -/
def u32_to_felt252.Applies : Prop :=
  Means "u32_to_felt252" [] []

/-- Signature of `u32_try_from_felt252`. -/
def u32_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, uint 32], [rc]]⟩
/-- Every meaning of `u32_try_from_felt252` keeps to its signature. -/
def u32_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "u32_try_from_felt252" [] [] u32_try_from_felt252
/-- `u32_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def u32_try_from_felt252.Applies : Prop :=
  Means "u32_try_from_felt252" [] []

/-- Signature of `u32_wide_mul`. -/
def u32_wide_mul : Signature :=
  ⟨[uint 32, uint 32],
   [[uint 64]]⟩
/-- Every meaning of `u32_wide_mul` keeps to its signature. -/
def u32_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "u32_wide_mul" [] [] u32_wide_mul
/-- `u32_wide_mul` has a meaning at some arguments, so its goal says something. -/
def u32_wide_mul.Applies : Prop :=
  Means "u32_wide_mul" [] []

/-- Signature of `u512_safe_divmod_by_u256`. -/
def u512_safe_divmod_by_u256 (id : String → Nat) : Signature :=
  ⟨[rc, record (id "u512<uint 128, uint 128, uint 128, uint 128>") [uint 128, uint 128, uint 128, uint 128], nonzero (record (id "u256<uint 128, uint 128>") [uint 128, uint 128])],
   [[rc, record (id "u512<uint 128, uint 128, uint 128, uint 128>") [uint 128, uint 128, uint 128, uint 128], record (id "u256<uint 128, uint 128>") [uint 128, uint 128], product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee"), product (id "U128MulGuarantee")]]⟩
/-- Every meaning of `u512_safe_divmod_by_u256` keeps to its signature. -/
def u512_safe_divmod_by_u256.Goal (g : Grade) : Prop :=
  ∀ (id : String → Nat), Meets g "u512_safe_divmod_by_u256" [] [] (u512_safe_divmod_by_u256 id)
/-- `u512_safe_divmod_by_u256` has a meaning at some arguments, so its goal says something. -/
def u512_safe_divmod_by_u256.Applies : Prop :=
  Means "u512_safe_divmod_by_u256" [] []

/-- Signature of `u64_bitwise`. -/
def u64_bitwise : Signature :=
  ⟨[pointer .bitwise, uint 64, uint 64],
   [[pointer .bitwise, uint 64, uint 64, uint 64]]⟩
/-- Every meaning of `u64_bitwise` keeps to its signature. -/
def u64_bitwise.Goal (g : Grade) : Prop :=
  Meets g "u64_bitwise" [] [] u64_bitwise
/-- `u64_bitwise` has a meaning at some arguments, so its goal says something. -/
def u64_bitwise.Applies : Prop :=
  Means "u64_bitwise" [] []

/-- Signature of `u64_const(c)`. -/
def u64_const : Signature :=
  ⟨[],
   [[uint 64]]⟩
/-- Every meaning of `u64_const(c)` keeps to its signature. -/
def u64_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 18446744073709551616) → Meets g "u64_const" [] [c] u64_const
/-- `u64_const(c)` has a meaning at some arguments, so its goal says something. -/
def u64_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 18446744073709551616) ∧ Means "u64_const" [] [c]

/-- Signature of `u64_eq`. -/
def u64_eq : Signature :=
  ⟨[uint 64, uint 64],
   [[], []]⟩
/-- Every meaning of `u64_eq` keeps to its signature. -/
def u64_eq.Goal (g : Grade) : Prop :=
  Meets g "u64_eq" [] [] u64_eq
/-- `u64_eq` has a meaning at some arguments, so its goal says something. -/
def u64_eq.Applies : Prop :=
  Means "u64_eq" [] []

/-- Signature of `u64_is_zero`. -/
def u64_is_zero : Signature :=
  ⟨[uint 64],
   [[], [nonzero (uint 64)]]⟩
/-- Every meaning of `u64_is_zero` keeps to its signature. -/
def u64_is_zero.Goal (g : Grade) : Prop :=
  Meets g "u64_is_zero" [] [] u64_is_zero
/-- `u64_is_zero` has a meaning at some arguments, so its goal says something. -/
def u64_is_zero.Applies : Prop :=
  Means "u64_is_zero" [] []

/-- Signature of `u64_overflowing_add`. -/
def u64_overflowing_add : Signature :=
  ⟨[rc, uint 64, uint 64],
   [[rc, uint 64], [rc, uint 64]]⟩
/-- Every meaning of `u64_overflowing_add` keeps to its signature. -/
def u64_overflowing_add.Goal (g : Grade) : Prop :=
  Meets g "u64_overflowing_add" [] [] u64_overflowing_add
/-- `u64_overflowing_add` has a meaning at some arguments, so its goal says something. -/
def u64_overflowing_add.Applies : Prop :=
  Means "u64_overflowing_add" [] []

/-- Signature of `u64_overflowing_sub`. -/
def u64_overflowing_sub : Signature :=
  ⟨[rc, uint 64, uint 64],
   [[rc, uint 64], [rc, uint 64]]⟩
/-- Every meaning of `u64_overflowing_sub` keeps to its signature. -/
def u64_overflowing_sub.Goal (g : Grade) : Prop :=
  Meets g "u64_overflowing_sub" [] [] u64_overflowing_sub
/-- `u64_overflowing_sub` has a meaning at some arguments, so its goal says something. -/
def u64_overflowing_sub.Applies : Prop :=
  Means "u64_overflowing_sub" [] []

/-- Signature of `u64_safe_divmod`. -/
def u64_safe_divmod : Signature :=
  ⟨[rc, uint 64, nonzero (uint 64)],
   [[rc, uint 64, uint 64]]⟩
/-- Every meaning of `u64_safe_divmod` keeps to its signature. -/
def u64_safe_divmod.Goal (g : Grade) : Prop :=
  Meets g "u64_safe_divmod" [] [] u64_safe_divmod
/-- `u64_safe_divmod` has a meaning at some arguments, so its goal says something. -/
def u64_safe_divmod.Applies : Prop :=
  Means "u64_safe_divmod" [] []

/-- Signature of `u64_sqrt`. -/
def u64_sqrt : Signature :=
  ⟨[rc, uint 64],
   [[rc, uint 32]]⟩
/-- Every meaning of `u64_sqrt` keeps to its signature. -/
def u64_sqrt.Goal (g : Grade) : Prop :=
  Meets g "u64_sqrt" [] [] u64_sqrt
/-- `u64_sqrt` has a meaning at some arguments, so its goal says something. -/
def u64_sqrt.Applies : Prop :=
  Means "u64_sqrt" [] []

/-- Signature of `u64_to_felt252`. -/
def u64_to_felt252 : Signature :=
  ⟨[uint 64],
   [[felt]]⟩
/-- Every meaning of `u64_to_felt252` keeps to its signature. -/
def u64_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "u64_to_felt252" [] [] u64_to_felt252
/-- `u64_to_felt252` has a meaning at some arguments, so its goal says something. -/
def u64_to_felt252.Applies : Prop :=
  Means "u64_to_felt252" [] []

/-- Signature of `u64_try_from_felt252`. -/
def u64_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, uint 64], [rc]]⟩
/-- Every meaning of `u64_try_from_felt252` keeps to its signature. -/
def u64_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "u64_try_from_felt252" [] [] u64_try_from_felt252
/-- `u64_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def u64_try_from_felt252.Applies : Prop :=
  Means "u64_try_from_felt252" [] []

/-- Signature of `u64_wide_mul`. -/
def u64_wide_mul : Signature :=
  ⟨[uint 64, uint 64],
   [[uint 128]]⟩
/-- Every meaning of `u64_wide_mul` keeps to its signature. -/
def u64_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "u64_wide_mul" [] [] u64_wide_mul
/-- `u64_wide_mul` has a meaning at some arguments, so its goal says something. -/
def u64_wide_mul.Applies : Prop :=
  Means "u64_wide_mul" [] []

/-- Signature of `u8_bitwise`. -/
def u8_bitwise : Signature :=
  ⟨[pointer .bitwise, uint 8, uint 8],
   [[pointer .bitwise, uint 8, uint 8, uint 8]]⟩
/-- Every meaning of `u8_bitwise` keeps to its signature. -/
def u8_bitwise.Goal (g : Grade) : Prop :=
  Meets g "u8_bitwise" [] [] u8_bitwise
/-- `u8_bitwise` has a meaning at some arguments, so its goal says something. -/
def u8_bitwise.Applies : Prop :=
  Means "u8_bitwise" [] []

/-- Signature of `u8_const(c)`. -/
def u8_const : Signature :=
  ⟨[],
   [[uint 8]]⟩
/-- Every meaning of `u8_const(c)` keeps to its signature. -/
def u8_const.Goal (g : Grade) : Prop :=
  ∀ (c : Int), (0 ≤ c ∧ c < 256) → Meets g "u8_const" [] [c] u8_const
/-- `u8_const(c)` has a meaning at some arguments, so its goal says something. -/
def u8_const.Applies : Prop :=
  ∃ (c : Int), (0 ≤ c ∧ c < 256) ∧ Means "u8_const" [] [c]

/-- Signature of `u8_eq`. -/
def u8_eq : Signature :=
  ⟨[uint 8, uint 8],
   [[], []]⟩
/-- Every meaning of `u8_eq` keeps to its signature. -/
def u8_eq.Goal (g : Grade) : Prop :=
  Meets g "u8_eq" [] [] u8_eq
/-- `u8_eq` has a meaning at some arguments, so its goal says something. -/
def u8_eq.Applies : Prop :=
  Means "u8_eq" [] []

/-- Signature of `u8_is_zero`. -/
def u8_is_zero : Signature :=
  ⟨[uint 8],
   [[], [nonzero (uint 8)]]⟩
/-- Every meaning of `u8_is_zero` keeps to its signature. -/
def u8_is_zero.Goal (g : Grade) : Prop :=
  Meets g "u8_is_zero" [] [] u8_is_zero
/-- `u8_is_zero` has a meaning at some arguments, so its goal says something. -/
def u8_is_zero.Applies : Prop :=
  Means "u8_is_zero" [] []

/-- Signature of `u8_overflowing_add`. -/
def u8_overflowing_add : Signature :=
  ⟨[rc, uint 8, uint 8],
   [[rc, uint 8], [rc, uint 8]]⟩
/-- Every meaning of `u8_overflowing_add` keeps to its signature. -/
def u8_overflowing_add.Goal (g : Grade) : Prop :=
  Meets g "u8_overflowing_add" [] [] u8_overflowing_add
/-- `u8_overflowing_add` has a meaning at some arguments, so its goal says something. -/
def u8_overflowing_add.Applies : Prop :=
  Means "u8_overflowing_add" [] []

/-- Signature of `u8_overflowing_sub`. -/
def u8_overflowing_sub : Signature :=
  ⟨[rc, uint 8, uint 8],
   [[rc, uint 8], [rc, uint 8]]⟩
/-- Every meaning of `u8_overflowing_sub` keeps to its signature. -/
def u8_overflowing_sub.Goal (g : Grade) : Prop :=
  Meets g "u8_overflowing_sub" [] [] u8_overflowing_sub
/-- `u8_overflowing_sub` has a meaning at some arguments, so its goal says something. -/
def u8_overflowing_sub.Applies : Prop :=
  Means "u8_overflowing_sub" [] []

/-- Signature of `u8_safe_divmod`. -/
def u8_safe_divmod : Signature :=
  ⟨[rc, uint 8, nonzero (uint 8)],
   [[rc, uint 8, uint 8]]⟩
/-- Every meaning of `u8_safe_divmod` keeps to its signature. -/
def u8_safe_divmod.Goal (g : Grade) : Prop :=
  Meets g "u8_safe_divmod" [] [] u8_safe_divmod
/-- `u8_safe_divmod` has a meaning at some arguments, so its goal says something. -/
def u8_safe_divmod.Applies : Prop :=
  Means "u8_safe_divmod" [] []

/-- Signature of `u8_sqrt`. -/
def u8_sqrt : Signature :=
  ⟨[rc, uint 8],
   [[rc, uint 8]]⟩
/-- Every meaning of `u8_sqrt` keeps to its signature. -/
def u8_sqrt.Goal (g : Grade) : Prop :=
  Meets g "u8_sqrt" [] [] u8_sqrt
/-- `u8_sqrt` has a meaning at some arguments, so its goal says something. -/
def u8_sqrt.Applies : Prop :=
  Means "u8_sqrt" [] []

/-- Signature of `u8_to_felt252`. -/
def u8_to_felt252 : Signature :=
  ⟨[uint 8],
   [[felt]]⟩
/-- Every meaning of `u8_to_felt252` keeps to its signature. -/
def u8_to_felt252.Goal (g : Grade) : Prop :=
  Meets g "u8_to_felt252" [] [] u8_to_felt252
/-- `u8_to_felt252` has a meaning at some arguments, so its goal says something. -/
def u8_to_felt252.Applies : Prop :=
  Means "u8_to_felt252" [] []

/-- Signature of `u8_try_from_felt252`. -/
def u8_try_from_felt252 : Signature :=
  ⟨[rc, felt],
   [[rc, uint 8], [rc]]⟩
/-- Every meaning of `u8_try_from_felt252` keeps to its signature. -/
def u8_try_from_felt252.Goal (g : Grade) : Prop :=
  Meets g "u8_try_from_felt252" [] [] u8_try_from_felt252
/-- `u8_try_from_felt252` has a meaning at some arguments, so its goal says something. -/
def u8_try_from_felt252.Applies : Prop :=
  Means "u8_try_from_felt252" [] []

/-- Signature of `u8_wide_mul`. -/
def u8_wide_mul : Signature :=
  ⟨[uint 8, uint 8],
   [[uint 16]]⟩
/-- Every meaning of `u8_wide_mul` keeps to its signature. -/
def u8_wide_mul.Goal (g : Grade) : Prop :=
  Meets g "u8_wide_mul" [] [] u8_wide_mul
/-- `u8_wide_mul` has a meaning at some arguments, so its goal says something. -/
def u8_wide_mul.Applies : Prop :=
  Means "u8_wide_mul" [] []

/-- Signature of `u96_guarantee_verify`. -/
def u96_guarantee_verify : Signature :=
  ⟨[pointer .rangeCheck96, .cells 1],
   [[pointer .rangeCheck96]]⟩
/-- Every meaning of `u96_guarantee_verify` keeps to its signature. -/
def u96_guarantee_verify.Goal (g : Grade) : Prop :=
  Meets g "u96_guarantee_verify" [] [] u96_guarantee_verify
/-- `u96_guarantee_verify` has a meaning at some arguments, so its goal says something. -/
def u96_guarantee_verify.Applies : Prop :=
  Means "u96_guarantee_verify" [] []

/-- Signature of `u96_limbs_less_than_guarantee_verify(n)`. -/
def u96_limbs_less_than_guarantee_verify (n : Int) : Signature :=
  ⟨[.cells (2 * n.toNat)],
   [[.cells (2 * (n - 1).toNat)], [.cells 1]]⟩
/-- Every meaning of `u96_limbs_less_than_guarantee_verify(n)` keeps to its signature. -/
def u96_limbs_less_than_guarantee_verify.Goal (g : Grade) : Prop :=
  ∀ (n : Int), (2 ≤ n ∧ n ≤ 4) → Meets g "u96_limbs_less_than_guarantee_verify" [] [n] (u96_limbs_less_than_guarantee_verify n)
/-- `u96_limbs_less_than_guarantee_verify(n)` has a meaning at some arguments, so its goal says something. -/
def u96_limbs_less_than_guarantee_verify.Applies : Prop :=
  ∃ (n : Int), (2 ≤ n ∧ n ≤ 4) ∧ Means "u96_limbs_less_than_guarantee_verify" [] [n]

/-- Signature of `u96_limbs_less_than_guarantee_verify_v2(n)`. -/
def u96_limbs_less_than_guarantee_verify_v2 (n : Int) : Signature :=
  ⟨[pointer .rangeCheck96, .cells (2 * n.toNat)],
   [[pointer .rangeCheck96]]⟩
/-- Every meaning of `u96_limbs_less_than_guarantee_verify_v2(n)` keeps to its signature. -/
def u96_limbs_less_than_guarantee_verify_v2.Goal (g : Grade) : Prop :=
  ∀ (n : Int), (1 ≤ n ∧ n ≤ 4) → Meets g "u96_limbs_less_than_guarantee_verify_v2" [] [n] (u96_limbs_less_than_guarantee_verify_v2 n)
/-- `u96_limbs_less_than_guarantee_verify_v2(n)` has a meaning at some arguments, so its goal says something. -/
def u96_limbs_less_than_guarantee_verify_v2.Applies : Prop :=
  ∃ (n : Int), (1 ≤ n ∧ n ≤ 4) ∧ Means "u96_limbs_less_than_guarantee_verify_v2" [] [n]

/-- Signature of `u96_single_limb_less_than_guarantee_verify`. -/
def u96_single_limb_less_than_guarantee_verify : Signature :=
  ⟨[.cells 2],
   [[.cells 1]]⟩
/-- Every meaning of `u96_single_limb_less_than_guarantee_verify` keeps to its signature. -/
def u96_single_limb_less_than_guarantee_verify.Goal (g : Grade) : Prop :=
  Meets g "u96_single_limb_less_than_guarantee_verify" [] [] u96_single_limb_less_than_guarantee_verify
/-- `u96_single_limb_less_than_guarantee_verify` has a meaning at some arguments, so its goal says something. -/
def u96_single_limb_less_than_guarantee_verify.Applies : Prop :=
  Means "u96_single_limb_less_than_guarantee_verify" [] []

/-- Signature of `unbox(T)`. -/
def unbox (T : Shape) : Signature :=
  ⟨[.cells 1],
   [[T]]⟩
/-- Every meaning of `unbox(T)` keeps to its signature. -/
def unbox.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "unbox" [T.size] [] (unbox T)
/-- `unbox(T)` has a meaning at some arguments, so its goal says something. -/
def unbox.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "unbox" [T.size] []

/-- Signature of `unsafe_panic`. -/
def unsafe_panic : Signature :=
  ⟨[],
   []⟩
/-- Every meaning of `unsafe_panic` keeps to its signature. -/
def unsafe_panic.Goal (g : Grade) : Prop :=
  Meets g "unsafe_panic" [] [] unsafe_panic
/-- `unsafe_panic` has a meaning at some arguments, so its goal says something. -/
def unsafe_panic.Applies : Prop :=
  Means "unsafe_panic" [] []

/-- Signature of `unwrap_non_zero(T)`. -/
def unwrap_non_zero (T : Shape) : Signature :=
  ⟨[nonzero T],
   [[T]]⟩
/-- Every meaning of `unwrap_non_zero(T)` keeps to its signature. -/
def unwrap_non_zero.Goal (g : Grade) : Prop :=
  ∀ (T : Shape), T.uniform → Meets g "unwrap_non_zero" [T.size] [] (unwrap_non_zero T)
/-- `unwrap_non_zero(T)` has a meaning at some arguments, so its goal says something. -/
def unwrap_non_zero.Applies : Prop :=
  ∃ (T : Shape), T.uniform ∧ Means "unwrap_non_zero" [T.size] []

/-- Signature of `upcast(A, B)`. -/
def upcast (A : Shape) (B : Shape) : Signature :=
  ⟨[A],
   [[B]]⟩
/-- Every meaning of `upcast(A, B)` keeps to its signature. -/
def upcast.Goal (g : Grade) : Prop :=
  ∀ (A : Shape) (B : Shape), A.uniform → B.uniform → Meets g "upcast" ([A.size] ++ [B.size]) [] (upcast A B)
/-- `upcast(A, B)` has a meaning at some arguments, so its goal says something. -/
def upcast.Applies : Prop :=
  ∃ (A : Shape) (B : Shape), A.uniform ∧ B.uniform ∧ Means "upcast" ([A.size] ++ [B.size]) []

/-- Signature of `withdraw_gas`. -/
def withdraw_gas : Signature :=
  ⟨[rc, gas],
   [[rc, gas], [rc, gas]]⟩
/-- Every meaning of `withdraw_gas` keeps to its signature. -/
def withdraw_gas.Goal (g : Grade) : Prop :=
  Meets g "withdraw_gas" [] [] withdraw_gas
/-- `withdraw_gas` has a meaning at some arguments, so its goal says something. -/
def withdraw_gas.Applies : Prop :=
  Means "withdraw_gas" [] []

/-- Signature of `withdraw_gas_all`. -/
def withdraw_gas_all : Signature :=
  ⟨[rc, gas, pointer .builtinCosts],
   [[rc, gas], [rc, gas]]⟩
/-- Every meaning of `withdraw_gas_all` keeps to its signature. -/
def withdraw_gas_all.Goal (g : Grade) : Prop :=
  Meets g "withdraw_gas_all" [] [] withdraw_gas_all
/-- `withdraw_gas_all` has a meaning at some arguments, so its goal says something. -/
def withdraw_gas_all.Applies : Prop :=
  Means "withdraw_gas_all" [] []

/-- Operations without a statement of this form, with what their signature depends on. -/
def unstated : List (String × String) := [
  ("bounded_int_add", "the range of a type argument"),
  ("bounded_int_constrain", "the range of a type argument"),
  ("bounded_int_div_rem", "the range of a type argument"),
  ("bounded_int_mul", "the range of a type argument"),
  ("bounded_int_sub", "the range of a type argument"),
  ("bounded_int_trim_max", "the range of a type argument"),
  ("bounded_int_trim_min", "the range of a type argument"),
  ("const_as_immediate", "the declaration of a constant"),
  ("coupon_call", "the signature of another function"),
  ("dummy_function_call", "the signature of another function"),
  ("function_call", "the signature of another function")]
-- end generated

end HairyCairoChecker.V1.Described
