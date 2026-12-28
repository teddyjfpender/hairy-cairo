import HairyCairoSpec.Refine.Recorded
import HairyCairoSpec.Sierra.Libfuncs.System
import HairyCairoSpec.Starknet.Host

/-!
# System calls in memory

A program asks the host by writing a record at its System pointer, and the host writes its reply
behind it. This file reads such records by content: pointers are followed and never shown.

`exchange` turns the values of one system call into an event. The Sierra side applies it to the
values of an executed statement, the CASM side to the cells of a record, so both sides mean the
same by a request and a reply. `record_read` proves that the two agree for every system call that
the compiled code performs, whatever the memory holds. A flag other than 0 and 1 gives `garbled`,
which only the host contract excludes. See docs/spec/26-starknet-host.md.
-/

namespace HairyCairoSpec.Starknet

open HairyCairoSpec.EndToEnd HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine (FieldMemory)

/-! ## Contents -/

/-- The content of a value: one word is itself, and two words are the start and the end of a list.
The length is the distance in the field, so every pair has a content. A pair that is no list has an
enormous one, which stops the transaction in the host instead of hiding the fault. -/
def content (H : Heap) : Value → Option (List Felt)
  | [a, b] => H.read a (b - a).val
  | v => some v

/-- The struct behind the pointer that `get_execution_info` returns, in the longest layout and in
the order of `Frame.info`. -/
def infoAt (H : Heap) (p : Felt) : Option (List (List Felt)) := do
  let [b, t, caller, address, selector] ← H.read p 5 | none
  let block ← H.read b 3
  let [version, account, fee, s₀, s₁, hash, chain, nonce, r₀, r₁, tip, p₀, p₁, nonceMode, feeMode,
    d₀, d₁, f₀, f₁] ← H.read t 19 | none
  let signature ← content H [s₀, s₁]
  let bounds ← content H [r₀, r₁]
  let paymaster ← content H [p₀, p₁]
  let deployment ← content H [d₀, d₁]
  let facts ← content H [f₀, f₁]
  return [block, [version, account, fee], signature, [hash, chain, nonce], bounds, [tip], paymaster,
    [nonceMode, feeMode], deployment, facts, [caller, address, selector]]

/-- The data of a successful reply. -/
def success (H : Heap) (op : SystemCall) (data : List Value) : Option (List (List Felt)) :=
  if op.name = "GetExecutionInfo" then
    match data with
    | [[p]] => infoAt H p
    | _ => none
  else data.mapM (content H)

/-- One system call by content, from its values. -/
def exchange (H : Heap) (op : SystemCall) (gas : Felt) (args : List Value) (left flag : Felt)
    (data : List Value) : Option (Event Request Reply) := do
  let asked ← args.mapM (content H)
  let answer ←
    if flag = 0 then (success H op data).map Answer.done
    else if flag = 1 then
      match data with
      | [reason] => (content H reason).map Answer.failed
      | _ => none
    else some .garbled
  return ⟨⟨Felt.ofInt op.selector, gas.val, asked⟩, ⟨left.val, answer⟩⟩

/-! ## Records -/

/-- The system calls of the reader, with the widths of the compiled code. They are the calls of
`decode`. -/
def calls : List SystemCall :=
  [⟨"StorageRead", [1, 1], [1]⟩, ⟨"StorageWrite", [1, 1, 1], []⟩, ⟨"EmitEvent", [2, 2], []⟩,
   ⟨"SendMessageToL1", [1, 2], []⟩, ⟨"GetExecutionInfo", [], [1]⟩, ⟨"CallContract", [1, 1, 2], [2]⟩,
   ⟨"LibraryCall", [1, 1, 2], [2]⟩, ⟨"Deploy", [1, 1, 2, 1], [1, 2]⟩, ⟨"ReplaceClass", [1], []⟩,
   ⟨"GetClassHashAt", [1], [1]⟩, ⟨"GetBlockHash", [1], [1]⟩]

/-- Consecutive values of the given widths. -/
def values (H : Heap) : Nat → List Nat → Option (List Value)
  | _, [] => some []
  | a, n :: ns => do
    let v ← (List.range n).mapM fun k => H (a + k)
    let vs ← values H (a + n) ns
    return v :: vs

/-- The record at a pointer, and the pointer behind it. It is `none` if the selector is unknown. -/
def recordAt (H : Heap) (p : Felt) : Option (Event Request Reply × Felt) := do
  let selector ← H p.val
  let op ← calls.find? fun op => Felt.ofInt op.selector = selector
  let gas ← H (p.val + 1)
  let args ← values H (p.val + 2) op.inputs
  let left ← H (p.val + op.request)
  let flag ← H (p.val + op.request + 1)
  let branch := if flag = 0 then 0 else 1
  let data ← values H (p.val + op.request + 2) (op.widths branch)
  let event ← exchange H op gas args left flag data
  return (event, p + Felt.ofNat' (op.cells branch))

/-- The records from `p` up to the pointer `z`. The flag says that they end exactly there. -/
def records (H : Heap) (z : Felt) : Nat → Felt → Trace Request Reply × Bool
  | 0, p => ([], p = z)
  | n + 1, p =>
    if p = z then ([], true) else
    match recordAt H p with
    | none => ([], false)
    | some (e, q) => let rest := records H z n q; (e :: rest.1, rest.2)

/-! ## A total memory of field addresses -/

variable {H : Heap}

theorem cells_total (total : ∀ a, (H a).isSome) (a n : Nat) :
    ∃ v, (List.range n).mapM (fun k => H (a + k)) = some v ∧ v.length = n := by
  generalize hl : List.range n = l
  have len : l.length = n := by rw [← hl, List.length_range]
  clear hl
  subst len
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons k l ih =>
    obtain ⟨v, hv, len⟩ := ih
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (total (a + k))
    exact ⟨x :: v, by simp [hx, hv], by simp [len]⟩

/-- Every pair of words has a content. -/
theorem content_total (total : ∀ a, (H a).isSome) (v : Value) : ∃ c, content H v = some c := by
  unfold content
  split
  · exact (cells_total total _ _).imp fun _ h => h.1
  · exact ⟨_, rfl⟩

theorem contents_total (total : ∀ a, (H a).isSome) : ∀ vs : List Value, ∃ cs, vs.mapM (content H) = some cs
  | [] => ⟨[], rfl⟩
  | v :: vs => by
    obtain ⟨c, hc⟩ := content_total total v
    obtain ⟨cs, hcs⟩ := contents_total total vs
    exact ⟨c :: cs, by simp [hc, hcs]⟩

private theorem listed {α : Type} : ∀ {v : List α} {n : Nat}, v.length = n + 1 →
    ∃ x w, v = x :: w ∧ w.length = n
  | x :: w, _, h => ⟨x, w, rfl, Nat.succ.inj h⟩

private theorem five {α : Type} : ∀ {v : List α}, v.length = 5 → ∃ a b c d e, v = [a, b, c, d, e]
  | [_, _, _, _, _], _ => ⟨_, _, _, _, _, rfl⟩

private theorem nineteen {α : Type} : ∀ {v : List α}, v.length = 19 →
    ∃ a b c d e f g h i j k l m n o p q r s, v = [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem infoAt_total (total : ∀ a, (H a).isSome) (p : Felt) : ∃ c, infoAt H p = some c := by
  obtain ⟨v, hv, lv⟩ := cells_total total p.val 5
  obtain ⟨b, t, _, _, _, rfl⟩ := five lv
  obtain ⟨block, hb, -⟩ := cells_total total b.val 3
  obtain ⟨w, hw, lw⟩ := cells_total total t.val 19
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := nineteen lw
  simp only [infoAt, Heap.read, hv, hb, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp only [content, Heap.read]
  obtain ⟨c₁, h₁, -⟩ := cells_total total _ _
  rw [h₁]
  obtain ⟨c₂, h₂, -⟩ := cells_total total _ _
  rw [Option.bind_some, h₂]
  obtain ⟨c₃, h₃, -⟩ := cells_total total _ _
  rw [Option.bind_some, h₃]
  obtain ⟨c₄, h₄, -⟩ := cells_total total _ _
  rw [Option.bind_some, h₄]
  obtain ⟨c₅, h₅, -⟩ := cells_total total _ _
  rw [Option.bind_some, h₅]
  exact ⟨_, rfl⟩

/-- Equal addresses in the field name one cell, also behind an offset. -/
theorem shifted (field : FieldMemory H) {p : Felt} {a : Nat} (same : a % PRIME = p.val) (k : Nat) :
    H (a + k) = H (p.val + k) := by
  rw [field (a + k), field (p.val + k), ← same, Nat.mod_add_mod]

/-- The address of a record is the address of its pointer. -/
theorem _root_.HairyCairoSpec.Sierra.SystemCall.Address.same {op : SystemCall} {p : Felt} {a : Nat}
    (h : op.Address p a) : a % PRIME = p.val := by
  obtain ⟨b, k, rfl, rfl, -⟩ := h
  rw [Felt.ofInt_natCast, Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod]

private theorem cells_append : ∀ {xs ys : Value} {a : Nat}, H.Cells a (xs ++ ys) →
    H.Cells a xs ∧ H.Cells (a + xs.length) ys
  | [], _, _, h => ⟨trivial, h⟩
  | x :: xs, ys, a, h => by
    obtain ⟨p, q⟩ := cells_append (xs := xs) h.2
    exact ⟨⟨h.1, p⟩, by simpa [Nat.add_assoc, Nat.add_comm 1] using q⟩

private theorem groups_of_cells : ∀ {xs : List Value} {a : Nat}, H.Cells a xs.flatten → H.Groups a xs
  | [], _, _ => trivial
  | x :: xs, a, h => by
    obtain ⟨p, q⟩ := cells_append (by simpa using h)
    exact ⟨p, groups_of_cells q⟩

private theorem values_groups (field : FieldMemory H) {p : Felt} {a : Nat} (same : a % PRIME = p.val) :
    ∀ {xs : List Value} {k : Nat}, H.Groups (a + k) xs → values H (p.val + k) (xs.map List.length) = some xs
  | [], _, _ => rfl
  | x :: xs, k, ⟨here, rest⟩ => by
    have own : (List.range x.length).mapM (fun i => H (p.val + k + i)) = some x := by
      rw [← here.readFrom]
      congr 1
      funext i
      rw [Nat.add_assoc, Nat.add_assoc, shifted field same]
    have more := values_groups field same (k := k + x.length) (by rwa [← Nat.add_assoc])
    rw [← Nat.add_assoc] at more
    simp only [List.map_cons, values, own, more, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Selectors tell the calls apart. -/
theorem calls_find {op : SystemCall} (mem : op ∈ calls) :
    calls.find? (fun x => Felt.ofInt x.selector = Felt.ofInt op.selector) = some op := by
  have all : ∀ op ∈ calls,
      calls.find? (fun x => Felt.ofInt x.selector = Felt.ofInt op.selector) = some op := by
    decide +kernel
  exact all op mem

/-- What the Sierra side sees of the flag: which branch was taken. -/
def shownFlag (branch : Nat) : Felt := if branch = 0 then 0 else 1

/-- **One system call is one record.** Take any memory in which the compiled code of a system call
ran. The reader finds a record at the System pointer that went in, and it ends at the pointer that
came out. Its content is that of the values in Sierra, unless the reply is garbled. -/
theorem record_read {op : SystemCall} {b : Nat} {vals outs : List Value} (mem : op ∈ calls)
    (total : ∀ a, (H a).isSome) (field : FieldMemory H) (rel : (syscallFrame op H).rel b vals outs) :
    ∃ gas p args left q data e e', vals = [gas] :: [p] :: args ∧ outs = [left] :: [q] :: data ∧
      q = p + Felt.ofNat' (op.cells b) ∧ (b = 0 ∨ b = 1) ∧
      exchange H op gas args left (shownFlag b) data = some e ∧ recordAt H p = some (e', q) ∧
      (e' = e ∨ e'.response.answer = .garbled) := by
  obtain ⟨gas, p, args, a, r, rfl, addr, ⟨widths, selector, hgas, cells⟩, ⟨hleft, hflag, len, groups⟩,
    rfl, rfl⟩ := rel
  have same := addr.same
  obtain ⟨asked, ha⟩ := contents_total total args
  have body : ∀ flag, (flag = 0 ↔ r.flag = 0) →
      ∃ e, exchange H op gas args r.gas flag r.data = some e := by
    intro flag same
    simp only [exchange, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    by_cases zero : flag = 0
    · have len := len
      simp only [SystemCall.Reply.branch, same.mp zero, ite_true, SystemCall.widths] at len
      simp only [zero, ite_true, success]
      split
      · rename_i name
        have one : op.outputs = [1] := by
          have all : ∀ op ∈ calls, op.name = "GetExecutionInfo" → op.outputs = [1] := by decide
          exact all op mem name
        rw [one] at len
        obtain ⟨d, rest, e, l⟩ := listed (n := 0) (by simpa using congrArg List.length len)
        cases List.eq_nil_of_length_eq_zero l
        rw [e] at len ⊢
        obtain ⟨x, w, rfl, l⟩ := listed (n := 0) (by simpa using len)
        cases List.eq_nil_of_length_eq_zero l
        obtain ⟨c, hc⟩ := infoAt_total total x
        simp [hc]
      · obtain ⟨c, hc⟩ := contents_total total r.data
        simp [hc]
    · simp only [zero, ite_false]
      split
      · have len := len
        simp only [SystemCall.Reply.branch, mt same.mpr zero, ite_false, SystemCall.widths] at len
        obtain ⟨d, rest, e, l⟩ := listed (n := 0) (by simpa using congrArg List.length len)
        cases List.eq_nil_of_length_eq_zero l
        rw [e]
        obtain ⟨c, hc⟩ := content_total total d
        simp [hc]
      · exact ⟨_, rfl⟩
  have branch : r.branch = 0 ∨ r.branch = 1 := by
    unfold SystemCall.Reply.branch; split <;> simp
  have flags : shownFlag r.branch = 0 ↔ r.flag = 0 := by
    unfold shownFlag SystemCall.Reply.branch
    have ne : (1 : Felt) ≠ 0 := by decide
    by_cases zero : r.flag = 0 <;> simp [zero, ne]
  obtain ⟨e, he⟩ := body _ flags
  obtain ⟨e', he'⟩ := body r.flag Iff.rfl
  refine ⟨gas, p, args, r.gas, _, r.data, e, e', rfl, rfl, rfl, branch, he, ?_, ?_⟩
  · have at0 : H p.val = some (Felt.ofInt op.selector) := by
      have := shifted field same 0; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact selector
    have at1 : H (p.val + 1) = some gas := by rw [← shifted field same]; exact hgas
    have at2 := values_groups field same (groups_of_cells cells)
    rw [widths] at at2
    have at3 : H (p.val + op.request) = some r.gas := by rw [← shifted field same]; exact hleft
    have at4 : H (p.val + op.request + 1) = some r.flag := by
      rw [Nat.add_assoc, ← shifted field same, ← Nat.add_assoc]; exact hflag
    have at5 := values_groups field same (k := op.request + 2) (by rwa [← Nat.add_assoc])
    rw [len, ← Nat.add_assoc] at at5
    simp only [recordAt, at0, calls_find mem, at1, at2, at3, at4, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    simp only [SystemCall.Reply.branch] at at5 ⊢
    simp only [at5, he', Option.bind_some]
  · by_cases zero : r.flag = 0
    · left
      have : shownFlag r.branch = r.flag := by rw [zero]; exact flags.mpr zero
      rw [this, he'] at he
      exact Option.some.inj he
    · by_cases one : r.flag = 1
      · left
        have : shownFlag r.branch = r.flag := by simp [shownFlag, SystemCall.Reply.branch, one]
        rw [this, he'] at he
        exact Option.some.inj he
      · right
        simp only [exchange, ha, Option.bind_eq_bind, Option.bind_some, zero, one, ite_false,
          Option.pure_def, Option.some.injEq] at he'
        rw [← he']

/-! ## Chains -/

/-- The records of these system calls, one behind the other, from the first to the last pointer. -/
inductive Chain (H : Heap) : Felt → Trace Request Reply → Felt → Prop where
  /-- No record. -/
  | nil {p : Felt} : Chain H p [] p
  /-- One record, then the rest. -/
  | cons {p q z : Felt} {e : Event Request Reply} {t : Trace Request Reply} :
      recordAt H p = some (e, q) → Chain H q t z → Chain H p (e :: t) z

/-- Two chains that meet are one chain. -/
theorem Chain.append {p q z : Felt} {t u : Trace Request Reply} (h : Chain H p t q) (g : Chain H q u z) :
    Chain H p (t ++ u) z := by
  induction h with
  | nil => exact g
  | cons r _ ih => exact .cons r (ih g)

/-- A record is not empty and has less than `2 ^ 6` cells. -/
theorem recordAt_step {p q : Felt} {e : Event Request Reply} (h : recordAt H p = some (e, q)) :
    ∃ k, 4 ≤ k ∧ k < 2 ^ 6 ∧ q = p + Felt.ofNat' k := by
  simp only [recordAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, _, op, found, _, _, _, _, _, _, flag, _, _, _, _, _, _, rfl⟩ := h
  have all : ∀ op ∈ calls, ∀ b < 2, op.cells b < 2 ^ 6 := by decide
  refine ⟨_, ?_, all op (List.mem_of_find?_eq_some found) _ (by split <;> decide), rfl⟩
  simp only [SystemCall.cells, SystemCall.request]
  omega

/-- Two offsets add up in the field. -/
theorem add_offset (p : Felt) (a b : Nat) :
    p + Felt.ofNat' a + Felt.ofNat' b = p + Felt.ofNat' (a + b) := by
  rw [Felt.add_assoc']
  congr 1
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofNat', ← Nat.add_mod]

/-- The distance of an offset pointer, also across the end of the field. -/
theorem add_distance {p : Felt} {d : Nat} (small : d < PRIME) : (p + Felt.ofNat' d - p).val = d := by
  have low := p.val_lt
  rw [Felt.val_sub, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt small]
  by_cases h : p.val + d < PRIME
  · rw [Nat.mod_eq_of_lt h, show PRIME - p.val + (p.val + d) = d + PRIME by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt small]
  · have wrap : (p.val + d) % PRIME = p.val + d - PRIME := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega)]
    rw [wrap, show PRIME - p.val + (p.val + d - PRIME) = d by omega, Nat.mod_eq_of_lt small]

/-- The distance between the ends of a chain. -/
theorem Chain.distance {p z : Felt} {t : Trace Request Reply} (h : Chain H p t z) :
    ∃ d, 4 * t.length ≤ d ∧ d ≤ 2 ^ 6 * t.length ∧ z = p + Felt.ofNat' d := by
  induction h with
  | @nil p =>
    refine ⟨0, Nat.le_refl _, Nat.le_refl _, ?_⟩
    apply Fin.ext
    rw [Felt.val_add, Felt.val_ofNat', Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt p.val_lt]
  | cons r _ ih =>
    obtain ⟨k, low, high, rfl⟩ := recordAt_step r
    obtain ⟨d, lo, hi, rfl⟩ := ih
    exact ⟨k + d, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
      add_offset _ _ _⟩

/-- Chains this long cannot come back to their start in the field. -/
def chainLimit : Nat := 2 ^ 128

/-- **The reader finds exactly the calls of a chain** from its first and its last pointer. The order
needs no assumption about who wrote the segment. `short` is what a bounded run gives. -/
theorem Chain.read {p z : Felt} {t : Trace Request Reply} (h : Chain H p t z) (short : t.length < chainLimit) :
    records H z (z - p).val p = (t, true) := by
  have go : ∀ {p z : Felt} {t : Trace Request Reply}, Chain H p t z → t.length < chainLimit →
      ∀ n, t.length ≤ n → records H z n p = (t, true) := by
    intro p z t h
    induction h with
    | nil => intro _ n _; cases n <;> simp [records]
    | @cons p q z e t r rest ih =>
      intro short n le
      obtain ⟨d, low, high, eq⟩ := (Chain.cons r rest).distance
      have big : d < PRIME := by
        have : 2 ^ 6 * (e :: t).length < 2 ^ 6 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left short (by decide)
        have : (2 : Nat) ^ 6 * 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
        omega
      have ne : p ≠ z := by
        intro same
        have dist := add_distance (p := p) big
        rw [← eq, ← same, Felt.val_sub] at dist
        have := p.val_lt
        rw [Nat.sub_add_cancel (Nat.le_of_lt this), Nat.mod_self] at dist
        simp only [List.length_cons] at low
        omega
      cases n with
      | zero => simp at le
      | succ n =>
        have := ih (Nat.lt_of_succ_lt short) n (Nat.le_of_succ_le_succ le)
        simp only [records, ne, ite_false, r, this]
  obtain ⟨d, low, high, eq⟩ := h.distance
  have big : d < PRIME := by
    have : 2 ^ 6 * t.length < 2 ^ 6 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left short (by decide)
    have : (2 : Nat) ^ 6 * 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
    omega
  exact go h short _ (by rw [eq, add_distance big]; omega)

end HairyCairoSpec.Starknet
