import HairyCairoSpec.Sierra.Dictionary.Summary
import HairyCairoSpec.Casm.Memory
import Lean.Data.Json

/-! Check the finite Quint histories against a single relocated memory.
The witnesses in this adapter refer to the existing Sierra definitions. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary
open Lean (FromJson Json)

private abbrev Check := Except String
private abbrev Evidence (p : Prop) := Subtype (fun _ : Unit => p)
private abbrev f := Felt.ofNat'

private def require (b : Bool) (error : String) : Check Unit :=
  if b then pure () else throw error

private def prove (p : Prop) [Decidable p] (error : String) : Check (Evidence p) :=
  if h : p then pure ⟨(), h⟩ else throw error

-- The default instance for Felt would enumerate Fin PRIME. Quantify over
-- the finite list of touched keys directly.
private def forKeys (keys : List Felt) (p : Felt → Prop) [DecidablePred p] (error : String) :
    Check (Evidence (∀ k ∈ keys, p k)) :=
  @prove _ (List.decidableBAll p keys) error

private structure Cell where
  addr : Nat
  value : Nat
  deriving FromJson

private structure Event where
  kind : String
  slot : Nat
  ptr : Nat
  writes : List Cell
  indices : List Nat
  keys : List Nat
  deriving FromJson

private def layout (e : Event) (addresses : List Nat) : Check Unit :=
  require (e.writes.map (·.addr) == addresses) "cell layout"

-- Repeated assertions about an existing cell are legal in Cairo. This log
-- contains only fresh assignments, each of which must have a distinct address.
private def memory (events : List Event) : Check Casm.Memory := do
  let mut H : Casm.Memory := fun _ => none
  let initial : List Cell := [⟨10,40⟩, ⟨11,0⟩, ⟨12,0⟩]
  for cell in initial ++ events.flatMap (·.writes) do
    require (cell.addr < 218 && cell.value < PRIME) "noncanonical cell"
    if let some old := H cell.addr then
      throw (if old.val == cell.value then "duplicate fresh cell" else "conflicting cell")
    let prev := H
    H := fun a => if a == cell.addr then some (f cell.value) else prev a
  return H

private def address (p : Felt) (a : Nat) : Check (Evidence (Address p a)) := do
  let _ : Decidable (Address p a) := by unfold Address; infer_instance
  prove (Address p a) "effective address"

-- Each open entry carries both the observed cells and the Sierra call.
private structure Entry (H : Heap) (a : Nat) (s : State) where
  key : Felt
  opened : Open H a key (s key)
  get : (dictGet H).rel 0 [[f a], [key]] [[f a + f 3], [s key]]

-- Completing an entry extends precisely this history, consuming the handle.
private structure Book (H : Heap) where
  base : Nat
  n : Nat
  state : State
  history : History H base n state
  pending : Option (Entry H (base+n*3) state)
  done : Bool

private def allocate (H : Heap) (e : Event) (d : Nat) : Check (Book H) := do
  let a := 13+3*d
  require (e.kind == "alloc" && e.slot == d && e.indices.isEmpty && e.keys.isEmpty) "allocation order"
  layout e [a,a+1,a+2,40+3*d]
  let c := f d
  let _ : Decidable (Allocation H a 40 c 0 (f e.ptr)) := by unfold Allocation; infer_instance
  let alloc ← prove (Allocation H a 40 c 0 (f e.ptr)) "allocation record"
  let bounds ← prove (c.val + 1 < PRIME ∧ (0 : Felt).val ≤ c.val ∧
    (40 : Felt).val + c.val*3 < PRIME) "arena bounds"
  let slots := List.range (c.val+1)
  -- Stricter than the contract, which lets an empty segment share its start:
  -- the model reserves 18 cells for each dictionary, so starts never repeat.
  let uniq ← prove (∀ i ∈ slots, ∀ j ∈ slots, H ((40 : Felt).val+i*3) = H ((40 : Felt).val+j*3) →
    i = j) "aliased arena slot"
  let arena : ArenaContract H 40 c 0 := {
    countBound := bounds.property.1
    ordered := bounds.property.2.1
    indexBound := bounds.property.2.2
    distinct := fun i j _ lt hj a b =>
      absurd (uniq.property i (List.mem_range.mpr (by omega)) j
        (List.mem_range.mpr (Nat.lt_succ_of_le hj)) (a.trans b.symm)) (Nat.ne_of_lt lt)
  }
  have _fresh := alloc.property.fresh arena
  let ptr ← address (f a) a
  have _new : (dictNew H).rel 0 [[f a]] [[f a + f 3], [f e.ptr]] :=
    ⟨rfl, f a, a, 40, c, 0, f e.ptr, rfl, ptr.property, alloc.property, rfl⟩
  return ⟨e.ptr, 0, fun _ => 0, .empty, none, false⟩

private def acquire {H : Heap} (b : Book H) (e : Event) : Check (Book H × Nat) := do
  require b.pending.isNone "entry still open"
  let a := b.base+b.n*3
  require (e.ptr == a && b.n < 6) "stale dictionary pointer"
  layout e [a,a+1]
  let [key, previous] := e.writes | throw "bad access"
  require (key.value < 3) "key domain"
  let k := f key.value
  let _ : Decidable (Open H a k (b.state k)) := by unfold Open; infer_instance
  let opened ← prove (Open H a k (b.state k)) "stale previous value"
  require (previous.value == (b.state k).val) "wrong observation"
  let ptr ← address (f a) a
  let entry : Entry H a b.state := ⟨k, opened.property,
    ⟨rfl, f a, k, a, b.state k, rfl, ptr.property, opened.property, rfl⟩⟩
  return ({ b with pending := some entry }, previous.value)

private def closeEntry {H : Heap} (b : Book H) (e : Event) : Check (Book H) := do
  let some entry := b.pending | throw "entry already consumed"
  let a := b.base+b.n*3
  require (e.ptr == a+3) "stale entry pointer"
  layout e [a+2]
  let [cell] := e.writes | throw "bad final value"
  require (cell.value < 6) "value domain"
  let v := f cell.value
  let _ : Decidable (Close H (a+3) v) := by unfold Close; infer_instance
  let closed ← prove (Close H (a+3) v) "close record"
  let ptr ← address (f a + f 3) (a+3)
  have finish : (dictFinalize H).rel 0 [[f a + f 3], [v]] [[f a + f 3]] :=
    ⟨rfl, f a + f 3, v, a+3, rfl, ptr.property, closed.property, rfl⟩
  have _linked := dict_result entry.get finish
  let hist := b.history.next entry.opened closed.property
  have contract : Contract H a (a+3) b.state (update b.state entry.key v) :=
    ⟨b.base,b.n,rfl,rfl,b.history,hist⟩
  have _result := contract.lookup entry.opened closed.property
  return ⟨b.base,b.n+1,update b.state entry.key v,hist,none,false⟩


-- Replay the claimed grouping independently of chronological entry processing.
private structure Reordered (H : Heap) (base : Nat) (s : State) (xs : List Nat) where
  final : State
  trace : Replay H base s xs final
  untouched : ∀ k, (∀ i ∈ xs, keyAt H base i ≠ k) → final k = s k

private def replay (H : Heap) (base : Nat) (s : State) (xs : List Nat) :
    Check (Reordered H base s xs) :=
  match xs with
  | [] => pure ⟨s, .nil, fun _ _ => rfl⟩
  | i :: rest => do
    let some v := H (base+i*3+2) | throw "missing record"
    let _ : Decidable (Access H base i s v) := by unfold Access Open Close; infer_instance
    let access ← prove (Access H base i s v) "invalid replay"
    let tail ← replay H base (update s (keyAt H base i) v) rest
    return ⟨tail.final, .cons access.property tail.trace, by
      intro k absent
      have ne := Ne.symm (absent i (by simp))
      rw [tail.untouched k (fun j hj => absent j (List.mem_cons_of_mem _ hj))]
      exact ite_eq_right ne⟩

private def stores (H : Heap) (s : State) (p : Felt) (keys : List Felt) :
    Check (Evidence (Stores H s p keys)) :=
  match keys with
  | [] => pure ⟨(), .nil⟩
  | k :: rest => do
    let lt ← forKeys rest (fun x => k.val < x.val) "unordered summary keys"
    let _ : Decidable (Record H p k 0 (s k)) := by unfold Record; infer_instance
    let recd ← prove (Record H p k 0 (s k)) "incorrect summary record"
    let suffix ← stores H s (p+3) rest
    return ⟨(), .cons recd.property lt.property suffix.property⟩

private def summary {H : Heap} (b : Book H) (out : Felt) (xs : List Nat) (keys : List Felt) :
    Check (Evidence (Summary H b.base b.n out (fun _ => 0) b.state xs keys ∧
      xs.Perm (List.range b.n))) := do
  let len ← prove (xs.length = b.n) "missing access"
  let within ← prove (∀ i ∈ xs, i < b.n) "invalid access index"
  let _ : Decidable (Stable H b.base xs) := by unfold Stable; infer_instance
  let stable ← prove (Stable H b.base xs) "unstable access order"
  require (decide (xs.Pairwise (fun i j => (keyAt H b.base i).val ≤ (keyAt H b.base j).val)))
    "interleaved groups"
  let r ← replay H b.base (fun _ => 0) xs
  have hist := r.trace.complete stable.property len.property within.property
  have eq := hist.unique b.history
  let stored ← stores H b.state out keys
  let hit ← forKeys keys (fun k => ∃ i ∈ xs, keyAt H b.base i = k) "extraneous summary key"
  let allKeys ← prove (∀ i ∈ xs, keyAt H b.base i ∈ keys) "missing summary key"
  have covered : ∀ k, k ∈ keys ↔ ∃ i ∈ xs, keyAt H b.base i = k := by
    intro k
    refine ⟨hit.property k, ?_⟩
    rintro ⟨i,hi,rfl⟩
    exact allKeys.property i hi
  have proof : Summary H b.base b.n out (fun _ => 0) b.state xs keys :=
    ⟨within.property, stable.property, eq ▸ r.trace, covered, stored.property, by
      intro k absent
      rw [← eq]
      exact r.untouched k (fun i hi hk => absent ((covered k).mpr ⟨i,hi,hk⟩))⟩
  return ⟨(), proof, covers len.property within.property stable.property.nodup⟩


-- Instantiate the five existential witnesses of the actual Finalize
-- relation and decide its conjunction, including the arena and RC cells.
private def witness (a b c d e : Felt) {P : Felt → Felt → Felt → Felt → Felt → Prop}
    [Decidable (P a b c d e)] : Check (Evidence (∃ u v w x y, P u v w x y)) := do
  let body ← prove (P a b c d e) "arena finalization"
  return ⟨(), a,b,c,d,e,body.property⟩

private def finalize (H : Heap) (rc arena last start closed slot gap : Felt) :
    Check (Evidence (Finalize H rc arena last start)) := by
  unfold Finalize
  apply witness 40 2 closed slot gap

private def squash {H : Heap} (b : Book H) (e : Event) (closed : Nat) : Check (List Nat) := do
  require b.pending.isNone "squash with open entry"
  require (e.ptr == b.base+b.n*3) "stale squash pointer"
  require (e.keys.length ≤ 3 && e.keys.all (· < 3)) "summary key domain"
  let a := 19+3*closed
  let rc := 60+2*closed
  let info := 40+3*e.slot
  let out := 200+9*e.slot
  layout e ([a,a+1,a+2,rc,rc+1,info+1,info+2] ++
    (List.range (3*e.keys.length)).map (out+·))
  let _ ← finalize H (f rc) (f a) (f e.ptr) (f b.base) (f closed) (f e.slot) (f (1-e.slot))
  let _ ← summary b (f out) e.indices (e.keys.map f)
  return (e.writes.drop 7).map (·.value)

private def observations (events : List Event) : Check (List Nat) := do
  let first :: second :: rest := events | throw "missing allocations"
  let H ← memory events
  let left ← allocate H first 0
  let right ← allocate H second 1
  require (100 ≤ left.base && left.base+18 ≤ 136 && 100 ≤ right.base && right.base+18 ≤ 136 &&
    (left.base+18 ≤ right.base || right.base+18 ≤ left.base)) "overlapping segments"
  let mut books := [left,right]
  let mut reads := []
  let mut counts := []
  let mut output := []
  for e in rest do
    let some b := books[e.slot]? | throw "unknown slot"
    require (!b.done) "consumed dictionary"
    if e.kind != "squash" then
      require (e.indices.isEmpty && e.keys.isEmpty) "unexpected summary"
    match e.kind with
    | "get" =>
      let (book, old) ← acquire b e
      reads := reads ++ [old]
      books := books.set e.slot book
    | "close" =>
      let book ← closeEntry b e
      books := books.set e.slot book
    | "squash" =>
      let values ← squash b e counts.length
      require (reads.length == 6 && books.all (·.pending.isNone)) "premature squash"
      counts := counts ++ [e.keys.length]
      output := output ++ values
      books := books.set e.slot { b with done := true }
    | _ => throw "unexpected event"
  require (counts.length == 2 && books.all (·.done)) "unfinished lifecycle"
  return reads ++ counts ++ output

private structure Trial where
  events : List Event
  native : List Nat
  upstream : List Nat
  reason : String
  deriving FromJson

private def compareVM (t : Trial) : Check Unit := do
  let expected ← observations t.events
  require (t.native == expected) "native observations"
  require (t.upstream == expected) "upstream observations"

private def check (trials : List Trial) : Check String := do
  let mut ok := 0
  let mut negative := 0
  for t in trials do
    match compareVM t with
    | .ok _ =>
      require t.reason.isEmpty s!"surviving mutation {t.reason}"
      ok := ok+1
    | .error why =>
      require (!t.reason.isEmpty && why == t.reason)
        s!"unexpected rejection {why} (expected {t.reason})"
      negative := negative+1
  require (ok > 0 && negative > 0) "empty dictionary test"
  return s!"Lean checked {ok} paired dictionary histories and rejected {negative} mutations."

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected input file")
  let data ← IO.FS.readFile path
  let result : Check String := do
    let j ← Json.parse data
    check (← Lean.fromJson? j)
  IO.println (← IO.ofExcept result)
