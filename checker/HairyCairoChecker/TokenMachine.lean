import HairyCairoChecker.TokenTrace
import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoSpec.Casm.Run

/-! # Constructive ABI executions on a pinned class image

The checker recomputes the CPU trace. The witness supplies assignments to
immutable data cells only. A fixed memory may contain several legal hint
values. Uniqueness here concerns runs on that same memory. Builtin hash
answers are external parameters restricted to complete known tuples.
-/

namespace HairyCairoChecker.TokenTrace

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoChecker.V1.Automatic
open HairyCairoSpec.Host.Token.Cells

/-- Resolved entry in the class under test. -/
structure Entry where
  /-- ABI function name. -/
  name : String
  /-- Selector for the execution context. -/
  selector : Nat
  /-- Offset in words, from the first class word. -/
  offset : Nat
  /-- Sierra implicit argument order. -/
  builtins : List String
  deriving Lean.FromJson

/-- The image and entry table are shared across every call. -/
structure Program where
  /-- Canonical words before relocation. -/
  words : Array Nat
  /-- Dispatch table. -/
  entries : List Entry
  deriving Lean.FromJson

/-- Expected gas, builtin use and syscall sequence shared by both paths. -/
structure Request where
  /-- Logical model input and observations. -/
  c : Call
  /-- Counter after the call. -/
  gas : Nat
  /-- Gas immediately before each request. -/
  before : List Nat
  /-- Pedersen instances. -/
  ped : Nat
  /-- Range-check cells. -/
  rc : Nat
  /-- Poseidon permutations. -/
  pose : Nat
  deriving Lean.FromJson

/-- No PC or register trace can be supplied. -/
structure Witness where
  /-- Exact number of VM steps including RET. -/
  steps : Nat
  /-- Stack, builtins, system segment, calldata and allocations. -/
  tail : Array Nat
  deriving Lean.FromJson

private def trailer := [0x208b7fff7fff7ffe]
private def stack (p : Program) := p.words.size + 11

/-- Load the code and the runner's cost-table footer independently of the witness. -/
def image (p : Program) (w : Witness) : Array Nat :=
  #[0] ++ p.words ++ trailer.toArray ++ #[p.words.size + 3,4050,0,0,491,0,0,0,0] ++ w.tail

/-- CPU memory has no implicit assignments beyond the image. -/
def memory (a : Array Nat) : Memory := fun i => a[i]?.map Felt.ofNat'

private def segment (a : Array Nat) (at' : Nat) (xs : List Nat) : Bool :=
  at' + xs.length ≤ a.size && a.extract at' (at' + xs.length) == xs.toArray

private def spanData (a : Array Nat) (minAddr i : Nat) (xs : List Nat) : Bool :=
  match a[i]?, a[i+1]? with
  | some x, some y => minAddr ≤ x && x + xs.length == y && segment a x xs
  | _, _ => false

private def system (a : Array Nat) (e : Entry) (r : Request) (first data : Nat) : Option Nat := do
  guard (r.before.length == r.c.effects.length)
  let mut i := first
  for (g, op) in r.before.zip r.c.effects do
    let cost := if op.head? == some 0 || op.head? == some 1 then 5000 else 1000
    guard (cost ≤ g)
    let left := g - cost
    match op with
    | [0,k,v] =>
      guard (segment a i [short "StorageRead",g,0,k,left,0,v])
      i := i+7
    | [1,k,v] =>
      guard (segment a i [short "StorageWrite",g,0,k,v,left,0])
      i := i+7
    | 2 :: topic :: x :: y :: fields =>
      guard (segment a i [short "EmitEvent",g] && segment a (i+6) [left,0])
      guard (spanData a data (i+2) [topic,x,y] && spanData a data (i+4) fields)
      i := i+8
    | [3] =>
      guard (segment a i [short "GetExecutionInfo",g,left,0])
      let info ← a[i+4]?
      guard (data ≤ info && segment a info [0,0,r.c.caller,r.c.t,e.selector])
      i := i+5
    | _ => none
  guard (i ≤ data)
  return i

private def pointers (p : Program) (e : Entry) (r : Request) : Option (List Nat × List Nat × Nat) := do
  let mut i := stack p + 2048
  let mut ins := []
  let mut outs := []
  -- The implicit pointer is returned unchanged on an early error.
  let ped := e.builtins.contains "pedersen"
  let pose := e.builtins.contains "poseidon"
  guard ((ped || r.ped == 0) && (pose || r.pose == 0))
  guard (e.builtins == (if ped then ["pedersen"] else []) ++ ["range_check"] ++
    (if pose then ["poseidon"] else []))
  for name in e.builtins do
    ins := i :: ins
    i := i + (if name == "pedersen" then 3*r.ped else if name == "poseidon" then 6*r.pose else r.rc)
    outs := i :: outs
  return (ins.reverse, outs.reverse, i)

/-- Check all consumed hash tuples against the supplied table and bound every range cell. -/
def builtins (answers : List (List Nat)) (p : Program) (r : Request) (a : Array Nat) : Bool :=
  let b := stack p + 2048
  let h := b + 3*r.ped
  let t := h + r.rc
  t + 6*r.pose ≤ a.size &&
    (List.range r.ped).all (fun i => answers.any fun xs => xs.length == 3 && segment a (b + 3*i) xs) &&
    (List.range r.rc).all (fun i => a[h+i]?.any (· < 2^128)) &&
    (List.range r.pose).all (fun i => answers.any fun xs => xs.length == 6 && segment a (t + 6*i) xs)

/-- Entry, builtin, system and exit stack agreement with a single logical observation. -/
def abi (p : Program) (e : Entry) (r : Request) (a : Array Nat) (t : Registers) : Bool :=
  (do
    let (ins,outs,sys) ← pointers p e r
    let data := sys + 256
    guard (segment a data r.c.args)
    guard (segment a (stack p) (ins ++ [2^40-10000,sys,data,data+r.c.args.length,0,0]))
    let after ← system a e r sys data
    let result := outs ++ [r.gas,after,if r.c.ok then 0 else 1]
    guard (stack p + ins.length + 6 + result.length + 2 ≤ t.ap && t.ap ≤ stack p + 2048)
    guard (segment a (t.ap - (result.length+2)) result && spanData a data (t.ap-2) r.c.output)
    return true : Option Bool).getD false

/-- Code includes the single return instruction used to obtain the price pointer. -/
def inside (p : Program) (pc : Nat) : Prop := 1 ≤ pc ∧ pc ≤ p.words.size + 1

instance (p : Program) (pc : Nat) : Decidable (inside p pc) := by
  unfold inside; infer_instance

/-- Entry frame sits immediately after the implicit pointers and six ABI words. -/
def startAt (p : Program) (e : Entry) : Registers :=
  let fp := stack p + e.builtins.length + 6
  ⟨1 + e.offset, fp, fp⟩

private def walk (p : Program) (m : Memory) :
    (n : Nat) → (s : Registers) → Option {t // RunIn m (inside p) n s t}
  | 0, s => some ⟨s, .done s⟩
  | n+1, s => do
    if live : inside p s.pc then
      guard (s.ap ≤ stack p + 2048 && s.fp ≤ stack p + 2048)
      guard (n != 0 || m s.pc == some (Felt.ofNat' 0x208b7fff7fff7ffe))
      let ⟨u,step⟩ ← hop m s
      let ⟨t,path⟩ ← walk p m n u
      return ⟨t, .step live step path⟩
    else none

/-- The CPU execution and ABI interpretation refer to the same immutable image. -/
structure Execution (answers : List (List Nat)) (p : Program) (r : Request)
    (w : Witness) (e : Entry) (t : Registers) : Prop where
  /-- Entry selected by the model. -/
  entry : p.entries.find? (fun x => x.name == r.c.name) = some e
  /-- Exact class bytes, starting at one. -/
  code : Loaded (memory (image p w)) 1 (p.words.toList.map Int.ofNat)
  /-- Each step is a normative Cairo step. -/
  path : RunIn (memory (image p w)) (inside p) w.steps (startAt p e) t
  /-- RET restores both sentinels. -/
  exit : t.pc = 0 ∧ t.fp = 0
  /-- Every range and hash instance was checked. -/
  builtin : builtins answers p r (image p w)
  /-- The actual return, calldata and system records agree. -/
  observed : abi p e r (image p w) t

/-- No witness assignment can alter the class words. -/
theorem classLoaded (p : Program) (w : Witness) :
    Loaded (memory (image p w)) 1 (p.words.toList.map Int.ofNat) := by
  intro i hi
  have bound : i < p.words.size := by simpa using hi
  unfold memory image
  rw [Array.getElem?_append_left (by simp; omega),
      Array.getElem?_append_left (by simp; omega),
      Array.getElem?_append_left (by simp; omega),
      Array.getElem?_append_right (by simp)]
  simp [Array.getElem?_eq_getElem bound, Felt.ofInt_natCast]

/-- Return an execution proof or refuse the witness. -/
def verify (answers : List (List Nat)) (p : Program) (r : Request) (w : Witness) :
    Option {et : Entry × Registers // Execution answers p r w et.1 et.2} := do
  let ⟨e,he⟩ ← (p.entries.find? (fun x => x.name == r.c.name)).attach
  let a := image p w
  guard (e.offset < p.words.size && w.steps > 0 && w.steps ≤ 2000 && a.size ≤ 20000 &&
    a.all (· < PRIME) && r.rc ≤ 2048 && r.ped ≤ 256 && r.pose ≤ 256)
  if hb : builtins answers p r a then
    let ⟨t,path⟩ ← walk p (memory a) w.steps (startAt p e)
    if ok : t.pc = 0 ∧ t.fp = 0 then
      if h : abi p e r a t then
        return ⟨(e,t), he, classLoaded p w, path, ok, hb, h⟩
      else none
    else none
  else none

/-- All exiting runs on this image have exactly the certified length and final registers. -/
theorem Execution.unique {answers : List (List Nat)} {p : Program} {r : Request}
    {w : Witness} {e : Entry} {t : Registers} (h : Execution answers p r w e t)
    {n : Nat} {u : Registers} (other : RunIn (memory (image p w)) (inside p) n (startAt p e) u)
    (stop : ¬ inside p u.pc) : n = w.steps ∧ u = t := by
  suffices ∀ {m : Memory} {i j : Nat} {s v z : Registers},
      RunIn m (inside p) i s v → ¬ inside p v.pc →
      RunIn m (inside p) j s z → ¬ inside p z.pc → j = i ∧ z = v by
    exact this h.path (by simp [inside,h.exit.1]) other stop
  intro m i j s v z path
  induction path generalizing j with
  | done => intro hv h' _; exact h'.stop hv
  | step live one _ ih =>
    intro hv other hz
    cases other with
    | done => exact (hz live).elim
    | step _ two rest =>
      cases uniqueStep one two
      obtain ⟨rfl,rfl⟩ := ih hv rest hz
      exact ⟨rfl,rfl⟩


/-- A pair of independent assignments sharing one logical request. -/
structure Pair where
  /-- Context and expected observations. -/
  request : Request
  /-- Reference data image. -/
  ref : Witness
  /-- Optimized data image. -/
  opt : Witness
  deriving Lean.FromJson

/-- Sequential correspondence. The next model state comes only from the previous call. -/
inductive Corresponds (k : Keys) (answers : List (List Nat)) (base opt : Program) :
    State → List Pair → State → Prop where
  /-- No calls, no changes. -/
  | nil (s : State) : Corresponds k answers base opt s [] s
  /-- Two real executions at the same selector and one successful model check. -/
  | cons {s t u : State} {x : Pair} {xs : List Pair} {e f : Entry} {a b : Registers} :
      call k s x.request.c = .ok t →
      Execution answers base x.request x.ref e a →
      Execution answers opt x.request x.opt f b →
      e.selector = f.selector → e.builtins = f.builtins →
      Corresponds k answers base opt t xs u →
      Corresponds k answers base opt s (x :: xs) u

/-- Check the paired images in order, retaining the proof of the whole history. -/
def history (k : Keys) (answers : List (List Nat)) (base opt : Program) :
    (s : State) → (xs : List Pair) → Except String {u // Corresponds k answers base opt s xs u}
  | s, [] => .ok ⟨s, .nil s⟩
  | s, x :: xs => do
    let name := x.request.c.name
    let ⟨t,ht⟩ ← attach (call k s x.request.c)
    let some ⟨(e,_a),ha⟩ := verify answers base x.request x.ref | throw s!"{name} reference execution"
    let some ⟨(f,_b),hb⟩ := verify answers opt x.request x.opt | throw s!"{name} optimized execution"
    if same : e.selector = f.selector ∧ e.builtins = f.builtins then
      let ⟨u,rest⟩ ← history k answers base opt t xs
      return ⟨u, .cons ht ha hb same.1 same.2 rest⟩
    else throw s!"{name} dispatch mismatch"

/-- Any accepted pair in a checked history has two complete CPU runs through RET. -/
theorem Corresponds.runs {k : Keys} {answers : List (List Nat)} {base opt : Program}
    {s u : State} {xs : List Pair} (h : Corresponds k answers base opt s xs u)
    {x : Pair} (member : x ∈ xs) :
    ∃ (e f : Entry) (a b : Registers), e.selector = f.selector ∧
      Execution answers base x.request x.ref e a ∧ Execution answers opt x.request x.opt f b ∧
      Casm.Run (memory (image base x.ref)) x.ref.steps (startAt base e) a ∧
      Casm.Run (memory (image opt x.opt)) x.opt.steps (startAt opt f) b := by
  induction h with
  | nil => simp at member
  | cons _ left right same _ _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_,_,_,_,same,left,right,left.path.toRun,right.path.toRun⟩
    · exact ih later

end HairyCairoChecker.TokenTrace
