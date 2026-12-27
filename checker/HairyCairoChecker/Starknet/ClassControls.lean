import HairyCairoChecker.Starknet.Witness

/-! # Controls for the class theorem

A write and an event in memory, with one lie at a time. Every lie is seen: it changes the trace, ends
in a reply that the host contract excludes, or makes the run unreadable. Real compiled code, finished
runs of it and forged classes are the business of `tools/check_contract_class.py`. -/

namespace HairyCairoChecker.V1.Starknet.ClassControls

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Starknet
open HairyCairoSpec.Sierra (Heap SystemCall)

/-- A write of 3 to address 9 at 10, an event with key 6 and data 8 at 17, and its two lists. -/
def cells : Array Felt :=
  #[0, 0, 0, 0, 6, 8, 0, 0, 0, 0,
    text "StorageWrite", 90, 0, 9, 3, 80, 0,
    text "EmitEvent", 70, 4, 5, 5, 6, 60, 0,
    0, 0, 0]

/-- The trace between the pointers 10 and `z`, with one cell changed. -/
def seen (a : Nat) (w : Felt) (z : Felt) : Trace Request Reply × Bool :=
  records (solid (cells.set! a w)) z (z - 10).val 10

/-- The two calls. -/
def calls : Trace Request Reply :=
  [⟨⟨text "StorageWrite", 90, [[0], [9], [3]]⟩, ⟨80, .done []⟩⟩,
   ⟨⟨text "EmitEvent", 70, [[6], [8]]⟩, ⟨60, .done []⟩⟩]

/-- Without a lie the reader finds both calls. -/
theorem honest : seen 0 0 25 = (calls, true) := by decide +kernel

/-- A returned pointer that is too short or too long never gives a readable run. -/
theorem wrong_end : (seen 0 0 11).2 = false ∧ (seen 0 0 16).2 = false ∧
    (seen 0 0 18).2 = false ∧ (seen 0 0 24).2 = false ∧ (seen 0 0 26).2 = false ∧ (seen 0 0 27).2 = false := by
  decide +kernel

/-- A pointer to the end of the first record hides the second call. The reader alone cannot notice
that. `Certified.sound` excludes it, because compiled code moves the pointer with each call. -/
theorem early_end : seen 0 0 17 = (calls.take 1, true) := by decide +kernel

/-- An unknown selector, and another known one of the same width that is not the one in Sierra. -/
theorem wrong_selector : (seen 10 (text "StorageWipe") 25).2 = false ∧
    (seen 10 (text "GetBlockHash") 25).1 ≠ calls := by decide +kernel

/-- Another address, value, gas, event key or event data gives another trace. -/
theorem wrong_content : ∀ x ∈ ([(11, 91), (13, 10), (14, 4), (15, 81), (18, 71), (23, 61), (4, 7), (5, 9)] :
    List (Nat × Felt)), (seen x.1 x.2 25).2 = true ∧ (seen x.1 x.2 25).1 ≠ calls := by decide +kernel

/-- A frame with enough gas for the trace above. -/
def frame : Frame 8 :=
  let zero : Hash := ⟨0, by decide⟩
  let none' : Span 8 := ⟨[], Nat.zero_le _⟩
  ⟨{ block := 0, time := 0, sequencer := zero, version := 0, account := zero, maxFee := 0, signature := none',
     hash := 0, chain := 0, nonce := 0, bounds := ⟨[], Nat.zero_le _⟩, tip := 0, paymaster := none',
     nonceMode := 0, feeMode := 0, deployment := none', facts := none' },
   .external, zero, zero, zero, 5, none', ⟨100000, by decide⟩⟩

/-- The host contract allows the honest replies. It allows neither the failure flag 2 nor more gas
than was given. -/
theorem replies : conformsOk frame calls = true ∧ conformsOk frame (seen 24 2 27).1 = false ∧
    conformsOk frame (seen 15 91 25).1 = false := by decide +kernel

/-- Flag 2 is refused by the contract itself, not only by its computed form. The reader takes the
longer record of a failure, as compiled code does for every flag other than 0. -/
theorem flag_two : ¬ (starknet 8).Conforms frame [] (seen 24 2 27).1 := by
  rw [show (seen 24 2 27).1 = calls.take 1 ++ [⟨⟨text "EmitEvent", 70, [[6], [8]]⟩, ⟨60, .garbled⟩⟩] by
    decide +kernel]
  exact fun h => h.2.1.2

/-- In Sierra order is part of the meaning: the same calls the other way round are another trace. -/
theorem order : calls.reverse ≠ calls := by decide +kernel

/-! ## Hashes and prices -/

/-- Functions that are known at one point: some value 77 for the Pedersen hash of 3 and 4. -/
def known : Trust.AirFns := ⟨fun x => if x = [3, 4] then [77] else [], fun _ => [], fun _ => []⟩

/-- A Pedersen record at 1, a bitwise record of 12 and 10 at 4, and a price pointer at 10 to a table at 11. -/
def segments : Array Felt := #[0, 3, 4, 77, 12, 10, 8, 6, 14, 0, 11, 4050, 583, 4085, 491, 230, 604, 3334]

/-- The honest records are served. A run that used no record has nothing to show. -/
theorem honest_records : servedOk known .pedersen (solid segments) 1 4 = true ∧
    servedOk known .bitwise (solid segments) 4 9 = true ∧
    servedOk known .pedersen (solid segments) 4 4 = true := by decide +kernel

/-- **Another hash is refused by the rule itself**, not only by its computed form. -/
theorem wrong_hash : ¬ Served known .pedersen (solid (segments.set! 3 78)) 1 4 := fun h => by
  have one := h 1 (by decide +kernel) (by decide +kernel) 0 Nat.one_pos [3, 4] [78]
    ⟨rfl, rfl, 1, 0, by decide, by decide +kernel, by simp only [Heap.Cells]; decide +kernel,
      by simp only [Heap.Cells]; decide +kernel⟩
  exact absurd one (by decide +kernel)

/-- Another input and other bits are refused too. -/
theorem wrong_records : (∀ a ∈ [1, 2, 3], servedOk known .pedersen (solid (segments.set! a 5)) 1 4 = false) ∧
    ∀ a ∈ [4, 5, 6, 7, 8], servedOk known .bitwise (solid (segments.set! a 5)) 4 9 = false := by decide +kernel

/-- The rule for prices holds for the pinned table and for no table with another word. -/
theorem price_words : PriceTable ⟨solid segments, 9⟩ ∧
    ∀ s < prices.length, ¬ PriceTable ⟨solid (segments.set! (11 + s) 1), 9⟩ := by
  unfold PriceTable; decide +kernel

/-! ## Signatures -/

/-- Types of an entry point. Type 9 is its result, with this first argument. -/
def typesWith (user : Lean.Json) : Sierra :=
  let ty := fun (n : Nat) => Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", n)])]
  let ut := json% {"UserType": {"id": [7]}}
  { types := [(0, ⟨"GasBuiltin", []⟩), (1, ⟨"System", []⟩), (2, ⟨"felt252", []⟩), (3, ⟨"Array", [ty 2]⟩),
      (4, ⟨"Snapshot", [ty 3]⟩), (5, ⟨"Struct", [ut, ty 4]⟩), (6, ⟨"Struct", [ut, ty 5]⟩), (7, ⟨"Struct", [ut]⟩),
      (8, ⟨"Struct", [ut, ty 7, ty 3]⟩), (9, ⟨"Enum", [user, ty 6, ty 8]⟩), (10, ⟨"RangeCheck", []⟩),
      (11, ⟨"Struct", [ut, ty 2, ty 2, ty 2]⟩), (12, ⟨"Pedersen", []⟩), (13, ⟨"Struct", [ut, ty 2, ty 2]⟩)]
    libfuncs := [], stmts := #[], funcs := [], sizes := [] }

/-- A user type with this identifier, and maybe a debug name. -/
def userType (id : List Nat) (name : Option String) : Lean.Json :=
  let arg := [("id", Lean.toJson id)] ++ (name.map fun n => ("debug_name", Lean.Json.str n)).toList
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj arg)]

/-- A function with these builtins, this calldata type and this result type. -/
def entry (builtins : List Nat) (data result : Nat) : SFunc :=
  let ins := builtins ++ [0, 1, data]
  ⟨0, 0, ins.zipIdx.map fun x => (x.2, x.1), builtins ++ [0, 1, result]⟩

/-- **Only one identifier counts as the panic result.** It is accepted without a debug name and with a
wrong one. A user type with the same form is refused, even with the right debug name. Three plain cells are
refused too, although `widths` cannot tell them apart. The kernel does not compute hashes, so the identifier
is an argument here. The tool tests the real one. -/
theorem lookalike_refused :
    let name := "core::panics::PanicResult::<(core::array::Span::<core::felt252>,)>"
    signed (typesWith (userType [9] none)) (entry [10] 5 9) [9] = true ∧
    signed (typesWith (userType [9] (some "core::result::Result"))) (entry [10] 5 9) [9] = true ∧
    signed (typesWith (userType [8] none)) (entry [10] 5 9) [9] = false ∧
    signed (typesWith (userType [8] (some name))) (entry [10] 5 9) [9] = false ∧
    signed (typesWith (userType [9] none)) (entry [10] 5 11) [9] = false := by decide +kernel

/-- Builtins keep the order of the operating system, and calldata is a span and not any pair of cells. -/
theorem signature_order : let p := typesWith (userType [9] none)
    signed p (entry [12, 10] 5 9) [9] = true ∧ signed p (entry [10, 12] 5 9) [9] = false ∧
    signed p (entry [10, 10] 5 9) [9] = false ∧ signed p (entry [] 13 9) [9] = false ∧
    signed p (entry [2] 5 9) [9] = false := by decide +kernel

/-! ## Typing -/

/-- `ContractAddress` promises a range in ordinary programs. In a contract it is a cell like any other. -/
theorem address_shape : let p : Sierra :=
      { types := [(0, ⟨"ContractAddress", []⟩)], libfuncs := [], stmts := #[], funcs := [], sizes := [(0, ⟨1, false⟩)] }
    AutomaticSafe.shape p 0 unbounded = some (.cells 1) ∧ AutomaticSafe.shape p 0 ≠ some (.cells 1) := by
  decide +kernel

/-- `refund` accepts a counter without a bound. The rule for `withdraw_gas` does not, so a contract
that withdraws gas after a system call is refused. -/
theorem raw_counter :
    (AutomaticSafe.first false [.cells 1] ((hostRules (.redepositGas 5)).map (·.under _))).isSome = true ∧
    (AutomaticSafe.first false [.cells 1, .cells 1] ((hostRules (.withdrawGas 5)).map (·.under _))).isSome = false := by decide

/-- System calls take cells of the right widths only. -/
theorem call_widths : let op : SystemCall := ⟨"EmitEvent", [2, 2], []⟩
    (AutomaticSafe.first false [.cells 1, .cells 1, .cells 2, .cells 2] [(Refine.TypedFlow.Safe.call op).under _]).isSome = true ∧
    (AutomaticSafe.first false [.cells 1, .cells 1, .cells 2, .cells 1] [(Refine.TypedFlow.Safe.call op).under _]).isSome = false := by
  decide

/-- An entry point must accept every calldata span. A parameter with a narrower type is refused. -/
theorem entry_shapes : opensWith 1 [.cells 1, .gas 0, .cells 1, .cells 2] = true ∧
    opensWith 1 [.cells 1, .gas 5, .cells 1, .cells 2] = false ∧
    opensWith 1 [.cells 1, .gas 0, .cells 1, .cells 1] = false := by decide

end HairyCairoChecker.V1.Starknet.ClassControls
