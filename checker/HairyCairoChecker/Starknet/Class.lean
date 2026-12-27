import HairyCairoChecker.Starknet.Builtins
import HairyCairoChecker.Starknet.Given
import HairyCairoSpec.Starknet.Laws
import HairyCairoSpec.Target.EndToEnd

/-! # Contract classes as artifacts of the end-to-end statement

A class is code with two tables of entry points. `source` is its meaning in Sierra and `platform`
the operating system that runs its CASM. Both take a frame of the Starknet host and show a trace of
system calls and an outcome. They share the entry convention (`callArgs`), the refusals (`turned`)
and the reader of the result (`outcomeOf`), so the claim compares like with like.

Pointers are chosen by the loader (`Pointers`, `Layout`) and never shown. Calldata, the saved frame,
the code and the `ret` after it are public cells. The rules are five: addresses are field elements, the
range-check segment is good, the other builtin segments compute the functions `F`, the price table has
the pinned prices, and the trace is not absurdly long. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Casm (Memory Registers Loaded)
open HairyCairoSpec.Sierra (Heap RunContext SystemCall)
open HairyCairoSpec.Target (Layout Abi maxGrowth)
open HairyCairoSpec.Trust (AirFns)
open HairyCairoChecker.V1.Host (Traced Inst)
open HairyCairoChecker.V1.Target (Artifact gasOf widths)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

deriving instance DecidableEq for SFunc

/-! ## Classes -/

/-- Code with its entry points. A row is a selector and the place in the code: the index of a function
for a Sierra class, and an offset in the bytecode for a compiled one. -/
structure Class (C : Type) where
  /-- The code. -/
  code : C
  /-- Entry points for calls and library calls. -/
  external : List (Felt × Nat)
  /-- The constructor, if there is one. -/
  constructor : List (Felt × Nat)

variable {C : Type} {cap : Nat}

/-- The table that a frame uses. -/
def Class.rows (c : Class C) (k : Starknet.Kind) : List (Felt × Nat) :=
  match k with
  | .constructor => c.constructor
  | _ => c.external

/-- The entry point of a frame. -/
def Class.find (c : Class C) (i : Frame cap) : Option Nat := (c.rows i.kind).lookup i.selector

/-- Frames that the operating system turns away before the first step. -/
def turned (found : Option Nat) (i : Frame cap) : Option Outcome :=
  if found.isNone then some ⟨.refused [text "ENTRYPOINT_NOT_FOUND"], i.gas.val⟩
  else if i.gas.val < entryCost then some ⟨.refused [text "Out of gas"], i.gas.val⟩
  else none

/-! ## The entry convention -/

/-- Pointers that an entry point receives. No reader shows them. -/
structure Pointers where
  /-- Builtin pointers, in the order of the parameters. -/
  builtins : List Felt
  /-- The System pointer. -/
  system : Felt
  /-- Address of the calldata. -/
  data : Nat

/-- Arguments of an entry point: builtins, gas after the entry charge, System, calldata. -/
def callArgs (q : Pointers) (i : Frame cap) : List Value :=
  q.builtins.map ([·]) ++ [[Felt.ofNat' (i.gas.val - entryCost)], [q.system],
    [Felt.ofNat' q.data, Felt.ofNat' (q.data + i.calldata.val.length)]]

/-- Nothing readable. -/
def unreadable : Outcome := ⟨.malformed, 0⟩

/-- The last five returned cells: gas, System, and the panic result with its span. -/
def outcomeOf (H : Heap) (cells : List Felt) : Outcome :=
  match cells.drop (cells.length - 5) with
  | [gas, _, flag, a, b] =>
    match content H [a, b] with
    | some data => ⟨if flag = 0 then .returned data else .panicked data, gas.val⟩
    | none => unreadable
  | _ => unreadable

/-- The returned System pointer. -/
def systemOf (cells : List Felt) : Option Felt := (cells.drop (cells.length - 5))[1]?

/-! ## The meaning in Sierra -/

/-- No system call is outside the reader. Otherwise the trace would leave it out. -/
def modelled (p : Sierra) (md : Meta) : Bool :=
  (List.range p.stmts.size).all fun i => match sourceAt p md i with
    | some (.syscallFrame _, _, _) => (callAt p md i).isSome
    | _ => true

/-- An execution of function `f` for this frame, in some memory, that shows this trace and outcome. The loader
gives as many pointers and cells as the function declares.
Builtins compute the functions `F` in it, and prices are the pinned ones. The memory is that of a proof:
every address has a value and addresses are field elements. -/
def Performs (F : AirFns) (p : Sierra) (md : Meta) (f : SFunc) (i : Frame cap) (t : Trace Request Reply) (o : Outcome) :
    Prop :=
  ∃ (H : RunContext) (q : Pointers) (vs : List Value) (L : List Inst),
    p.sizesOf (f.params.map Prod.snd) = .ok ((callArgs q i).map List.length) ∧
    (∀ a, (H.heap a).isSome) ∧ FieldMemory H.heap ∧ Tabled p md H ∧
    content H.heap [Felt.ofNat' q.data, Felt.ofNat' (q.data + i.calldata.val.length)] = some i.calldata.val ∧
    Traced (meant F p md) (logged p md) H f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) (callArgs q i)) vs L ∧
    events p md H.heap L = some t ∧ o = outcomeOf H.heap vs.flatten

/-- What a Sierra class shows. -/
def Accepted (F : AirFns) (p : Sierra) (a : Class Gas.Costs) (i : Frame cap) (t : Trace Request Reply) (o : Outcome) :
    Prop :=
  match turned (a.find i) i with
  | some o' => t = [] ∧ o = o'
  | none => ∃ k f md, a.find i = some k ∧ p.funcs[k]? = some f ∧ gasOf p a.code = .ok md ∧ Performs F p md f i t o

/-- **The meaning of a Sierra class**, open to its host. The cost table fixes the gas amounts. An
honest run is stuck exactly at an invocation with inputs that its libfunc does not allow. -/
def source (F : AirFns) (p : Sierra) (cap : Nat) :
    Component (Class Gas.Costs) (Frame cap) Request Reply Outcome where
  admissible a := ∃ md, gasOf p a.code = .ok md ∧ modelled p md = true ∧ definite p md = true
  accepts a i t o := Accepted F p a i t o
  honest a i e r := match r with
    | some (t, o) => Accepted F p a i t o ∧ Follows e [] t
    | none => ∃ k f md H q, turned (a.find i) i = none ∧ a.find i = some k ∧ p.funcs[k]? = some f ∧
        gasOf p a.code = .ok md ∧
        IllTyped (meant F p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) (callArgs q i))
  honest_accepts h := h.1
  honest_follows h := h.2

/-- Only the trace bound of the platform is charged. Steps are not bounded by the source. -/
def steps (F : AirFns) (p : Sierra) (cap : Nat) : Meter (source F p cap) Nat where
  cost a i t o k := Accepted F p a i t o ∧ k = 2 ^ 48
  exact := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-! ## The operating system -/

/-- The function whose code starts at an offset, if exactly one does. -/
def home (p : Sierra) (A : Artifact) (e : Nat) : Option SFunc :=
  match (p.funcs.zip A.cert.entries).filter (·.2 == some e) with
  | [(f, _)] => some f
  | _ => none

theorem home_entry {p : Sierra} {A : Artifact} {e : Nat} {f : SFunc} (h : home p A e = some f) :
    (f, some e) ∈ p.funcs.zip A.cert.entries := by
  unfold home at h
  split at h
  · rename_i g x only
    cases h
    have mem : (f, x) ∈ (p.funcs.zip A.cert.entries).filter (·.2 == some e) := by
      rw [only]; exact List.mem_singleton_self _
    obtain ⟨mem, eq⟩ := List.mem_filter.mp mem
    rwa [show x = some e by simpa using eq] at mem
  · cases h

/-- What the loader chooses. -/
structure Seat where
  /-- Code, frame and caller. -/
  layout : Layout
  /-- The pointer arguments. -/
  pointers : Pointers

/-- A public placement: the frame has room for the arguments that the function declares, and calldata
does not wrap. -/
structure Seat.Fits (s : Seat) (p : Sierra) (A : Artifact) (f : SFunc) (i : Frame cap) : Prop where
  /-- Code, frame and caller. -/
  ok : s.layout.Ok A.casm.bytecode.toList.length
  /-- The declared arguments. -/
  sizes : p.sizesOf (f.params.map Prod.snd) = .ok ((callArgs s.pointers i).map List.length)
  /-- They have addresses. -/
  room : (callArgs s.pointers i).flatten.length + 2 ≤ s.layout.fp
  /-- So has the calldata. -/
  data : s.pointers.data + i.calldata.val.length < PRIME

/-- What an accepted run shows: the records between the two System pointers, and the outcome. A chain
of records that does not end at the last pointer is unreadable. -/
def readRun (m : Memory) (system : Felt) (cells : List Felt) : Trace Request Reply × Outcome :=
  match systemOf cells with
  | some z =>
    let r := records m z (z - system).val system
    (r.1, if r.2 then outcomeOf m cells else unreadable)
  | none => ([], unreadable)

/-- **The proof system serves every builtin segment of an entry point**, between the pointer that went in
and the pointer that came out at the place of the same type. -/
def BuiltinAir (F : AirFns) (p : Sierra) (f : SFunc) (m : Memory) (builtins cells : List Felt) : Prop :=
  ∀ K k r P Q, slot p K (f.params.map Prod.snd) = some k → slot p K f.rets = some r →
    builtins[k]? = some P → cells[r]? = some Q → Served F K m P Q

/-- **The operating system that runs a compiled class.** -/
def platform (F : AirFns) (p : Sierra) (cap : Nat) :
    Platform (Class Artifact) (Frame cap) Request Reply Outcome Nat Seat where
  admissible b := (callAbi p).legal b.code
  refuses b i := (turned (b.find i) i).map (·, 0)
  fits b i s := turned (b.find i) i = none → ∃ e f, b.find i = some e ∧ home p b.code e = some f ∧
    s.Fits p b.code f i
  start b i s := s.layout.start ((b.find i).getD 0)
  cells b i s := (callAbi p).cells b.code ⟨⟨0, 0, [], []⟩, callArgs s.pointers i⟩ s.layout ++
    block (s.layout.base + b.code.casm.bytecode.toList.length) (retInstr.words.map Felt.ofInt) ++
    block s.pointers.data i.calldata.val
  halt s := s.layout.fin
  rules b i s m n z := FieldMemory m ∧ s.layout.fp + n * maxGrowth < 2 ^ 64 ∧
    ∀ e f, b.find i = some e → home p b.code e = some f → RcAir p f m (s.layout.start e) z ∧
      BuiltinAir F p f m s.pointers.builtins (((stackRef (widths p f).sum).eval m z).getD []) ∧
      Tabled p b.code.md ⟨m, s.layout.base + b.code.casm.bytecode.toList.length⟩
  read b i s m n z :=
    let cells := match (b.find i).bind (home p b.code) with
      | some f => ((stackRef (widths p f).sum).eval m z).getD []
      | none => []
    let r := readRun m s.pointers.system cells
    (r.1, r.2, n)

/-! ## The signature of an entry point

`outcomeOf` reads results by position, so `widths` alone would let any type of three cells pass for a
panic result. The rules here are those of upstream (`from_contract_class` in `casm_contract_class.rs` of
`cairo-lang-starknet-classes` 2.22.0), and one more: the result type is the panic result of the corelib.
A user type is known by its identifier. Debug names are never read. -/

/-- The declared members of a struct or an enum. -/
private def membersOf (p : Sierra) (kind : String) (t : Nat) : Option (List Nat) :=
  (p.types.lookup t).bind (Automatic.members · kind)

/-- `Array<felt252>`. -/
def isWords (p : Sierra) (t : Nat) : Bool := (do
  let d ← p.types.lookup t
  guard (d.generic == "Array")
  let [a] ← d.args.mapM typeArg | none
  guard (plainType p a "felt252")).isSome

/-- `Span<felt252>`: one snapshot of an array. -/
def isSpan (p : Sierra) (t : Nat) : Bool := (do
  let [s] ← membersOf p "Struct" t | none
  let d ← p.types.lookup s
  guard (d.generic == "Snapshot")
  let [a] ← d.args.mapM typeArg | none
  guard (isWords p a)).isSome

/-- The identifier of the result type of every entry point: the hash of its name in the corelib. -/
def panicResult : List Nat := Keccak.userId "core::panics::PanicResult::<(core::array::Span::<core::felt252>,)>"

/-- `PanicResult<(Span<felt252>,)>` of the corelib, by its identifier `real` and by its declaration. -/
def isResult (p : Sierra) (t : Nat) (real : List Nat := panicResult) : Bool := (do
  let d ← p.types.lookup t
  guard (Automatic.userId d == some real)
  let [ok, err] ← membersOf p "Enum" t | none
  let [span] ← membersOf p "Struct" ok | none
  let [panic, data] ← membersOf p "Struct" err | none
  guard (isSpan p span && membersOf p "Struct" panic == some [] && isWords p data)).isSome

/-- Builtins of entry points, in the order that the operating system expects. -/
def builtinOrder : List String :=
  ["Pedersen", "RangeCheck", "Bitwise", "EcOp", "Poseidon", "SegmentArena", "RangeCheck96", "AddMod", "MulMod"]

/-- The names of declared types without arguments. -/
private def plainNames (p : Sierra) (ts : List Nat) : Option (List String) := ts.mapM fun t => do
  let d ← p.types.lookup t
  guard d.args.isEmpty
  return d.generic

/-- **The signature of an entry point**: builtins, gas, System and calldata go in. The same builtins, gas,
System and a panic result come out. -/
def signed (p : Sierra) (f : SFunc) (real : List Nat := panicResult) : Bool :=
  match (f.params.map Prod.snd).reverse, f.rets.reverse with
  | data :: system :: gas :: bs, result :: rest =>
    rest == system :: gas :: bs && plainType p system "System" && plainType p gas "GasBuiltin" &&
      isSpan p data && isResult p result real && (plainNames p bs.reverse).any (·.isSublist builtinOrder)
  | _, _ => false

/-! ## The premises of the class theorem -/

/-- Two tables with related rows for the same selectors, in the same order. -/
inductive Rows (R : Nat → Nat → Prop) : List (Felt × Nat) → List (Felt × Nat) → Prop where
  /-- Both ended. -/
  | nil : Rows R [] []
  /-- One more selector. -/
  | cons {s : Felt} {k e : Nat} {xs ys : List (Felt × Nat)} : R k e → Rows R xs ys →
      Rows R ((s, k) :: xs) ((s, e) :: ys)

theorem Rows.lookup {R : Nat → Nat → Prop} {xs ys : List (Felt × Nat)} (h : Rows R xs ys) (s : Felt) :
    (xs.lookup s = none ∧ ys.lookup s = none) ∨
      ∃ k e, xs.lookup s = some k ∧ ys.lookup s = some e ∧ R k e := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons r k e _ _ one _ ih =>
    simp only [List.lookup_cons]
    by_cases same : s == r
    · simp only [same]; exact .inr ⟨k, e, rfl, rfl, one⟩
    · simp only [same]; exact ih

/-- **Typing of an entry point.** Whatever cells arrive, with gas below `2 ^ 64`, and whatever the
host replies, no invocation gets inputs that its libfunc forbids, and results have their widths. -/
def Typed (p : Sierra) (md : Meta) (f : SFunc) (n : Nat) : Prop :=
  ∀ (bs : List Felt) (gas system a b : Felt), bs.length = n → gas.val < 2 ^ 64 → ∀ H, Tabled p md H →
    let V := Refine.Env.ofList (f.params.map Prod.fst)
      (bs.map ([·]) ++ [[gas], [system], [a, b]] : List Value)
    ¬ IllTyped (strictMeaning p md) H f.entry V ∧
      ∀ vs, Returns (strictMeaning p md) H f.entry V vs → vs.map List.length = List.replicate n 1 ++ [1, 1, 3]

/-- The pointer of a builtin goes through an entry point. It comes in at the place of its type, as one
cell among the builtins, and leaves at the place of its type. Or the function has no such pointer. -/
def Carried (p : Sierra) (plan : Array (Option Place)) (K : Trust.Kind) (f : SFunc) (n : Nat) : Prop :=
  ∃ out, (plan[f.entry]?).join = some ⟨none, out⟩ ∨ ∃ y j, (plan[f.entry]?).join = some ⟨some y, out⟩ ∧ j < n ∧ out < n ∧
    bound (f.params.map Prod.fst) j = some y ∧ slot p K (f.params.map Prod.snd) = some j ∧ slot p K f.rets = some out

/-- Plans for the builtin pointers that a program uses. -/
abbrev Plans := Trust.Kind → Array (Option Place)

/-- One entry point that both classes have. -/
structure Door (p : Sierra) (md : Meta) (A : Artifact) (plan : Array (Option Place)) (plans : Plans)
    (k e : Nat) : Prop where
  /-- The declared types are those of an entry point. So the last results are gas, System and a panic
  result, as `outcomeOf` reads them. -/
  signed : ∃ f, p.funcs[k]? = some f ∧ signed p f = true
  /-- The function, its number of builtins and the variable of its System pointer. -/
  shape : ∃ f n x, p.funcs[k]? = some f ∧ home p A e = some f ∧
    p.sizesOf (f.params.map Prod.snd) = .ok (List.replicate n 1 ++ [1, 1, 2]) ∧
    widths p f = List.replicate n 1 ++ [1, 1, 3] ∧
    bound (f.params.map Prod.fst) (n + 1) = some x ∧ (plan[f.entry]?).join = some ⟨some x, n + 1⟩ ∧
    Typed p md f n ∧ ∀ K, employs p md K = true → Carried p (plans K) K f n

/-- **What the checker establishes about a class.** Nothing in it mentions a memory or a prover. -/
structure Certified (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact) : Prop where
  /-- The kernel accepted, and accepted runs stay in the code. -/
  enclosed : Enclosed p b.code
  /-- The gas amounts come from the solver. -/
  priced : Target.Priced p a.code b.code
  /-- All system calls are in the reader. -/
  modelled : modelled p b.code.md = true
  /-- The Sierra program fixes its results. -/
  definite : definite p b.code.md = true
  /-- The program is not absurdly large. -/
  small : p.stmts.size < 2 ^ 64
  /-- The System pointer passes through every system call and each builtin pointer through every use of its
  segment, and the entry points correspond. -/
  plan : ∃ plan plans, threadOk p b.code.md (port p b.code.md) plan = true ∧
    (∀ K, employs p b.code.md K = true → threadOk p b.code.md (portOf p b.code.md K) (plans K) = true) ∧
    Rows (Door p b.code.md b.code plan plans) a.external b.external ∧
    Rows (Door p b.code.md b.code plan plans) a.constructor b.constructor

end HairyCairoChecker.V1.Starknet
