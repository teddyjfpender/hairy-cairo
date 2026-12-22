import HairyCairoSpec.Refine.Contents
import HairyCairoChecker.SierraCasm.AutomaticRegistry

/-! # Declared types, read from the Sierra declarations

`decls p` is the table that `Contents.Reads` follows for the program `p`. It is
computed from the type declarations only. No certificate, metadata or CASM can
change it, and neither can a debug name.

`signature p F` gives the declared argument and result types of a function, if
contents can be stated for every type reachable from them. `reader_closed` says
what that means. A type outside this list has no entry, so nothing reads at it:
dictionaries, elliptic-curve points and states, circuits, hash states, `qm31`,
`BuiltinCosts`, the circuit guarantees, and arrays of elements without cells.
`Uninitialized` has an entry that says nothing about its cells. It exists for
locals inside a function, and `signature` refuses it.

`numeric`, `box_refused` and `array_refused` are the reason to start from the
declarations: a function that returns a `Box` cannot be described by a number.
-/

namespace HairyCairoChecker.V1.Declared

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Contents

/-- The integer types `[lo, hi)` that take no arguments. Gas is a balance below `2^128`. -/
def integers : List (String × Int × Int) := [
  ("felt252", 0, PRIME), ("GasBuiltin", 0, 2 ^ 128),
  ("u8", 0, 2 ^ 8), ("u16", 0, 2 ^ 16), ("u32", 0, 2 ^ 32), ("u64", 0, 2 ^ 64), ("u128", 0, 2 ^ 128),
  ("i8", -2 ^ 7, 2 ^ 7), ("i16", -2 ^ 15, 2 ^ 15), ("i32", -2 ^ 31, 2 ^ 31), ("i64", -2 ^ 63, 2 ^ 63),
  ("i128", -2 ^ 127, 2 ^ 127),
  ("bytes31", 0, 2 ^ 248), ("ContractAddress", 0, 2 ^ 251), ("ClassHash", 0, 2 ^ 251),
  ("StorageAddress", 0, 2 ^ 251), ("StorageBaseAddress", 0, 2 ^ 251 - 256)]

/-- Pointers into builtin and system segments. A value says how far one moved. -/
def cursors : List String := ["RangeCheck", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon", "EcOp",
  "AddMod", "MulMod", "SegmentArena", "System"]

/-- The range of a number type. `BoundedInt` declares its own, with both ends included. -/
def range (d : Decl) : Option (Int × Int) :=
  if d.generic == "BoundedInt" then do
    let [lo, hi] ← d.args.mapM valueArg | none
    return (lo, hi + 1)
  else if d.args.isEmpty then integers.lookup d.generic
  else none

/-- Numbers that belong together, with `hi` excluded. -/
def words (rs : List (Int × Int)) (sorted : Bool := false) : Option Shape :=
  if fits : ∀ r ∈ rs, r.2 - r.1 ≤ PRIME then some (.words rs sorted fits) else none

/-- What a declaration says about its cells, below `Snapshot` and `NonZero`. -/
def shape (p : Sierra) (d : Decl) : Option Shape :=
  match range d with
  | some (lo, hi) => if fits : hi - lo ≤ PRIME then some (.num lo hi fits) else none
  | none =>
    match d.generic with
    | "Struct" => (Automatic.members d "Struct").map .struct
    | "Enum" => (Automatic.members d "Enum").bind fun ts =>
      if few : ts.length ≤ 2 ^ 30 then some (.enum ts few) else none
    | "Box" => match d.args.map typeArg with
      | [some a] => some (.box a)
      | _ => none
    | "Array" => match d.args.map typeArg with
      | [some a] => some (.arr a)
      | _ => none
    | "Nullable" => match d.args.map typeArg with
      | [some a] => some (.nullable a)
      | _ => none
    | "Uninitialized" => some .junk
    -- The first number to give, and the end. The end is not below the first.
    | "IntRange" => match d.args.map typeArg with
      | [some a] => ((p.types.lookup a).bind range).bind fun r => words [r, r] true
      | _ => none
    -- Two factors, then the high and the low half of their product.
    | "U128MulGuarantee" => if d.args.isEmpty then words [(0, 2 ^ 128), (0, 2 ^ 128), (0, PRIME), (0, PRIME)] else none
    | "BoundedIntGuarantee" => match d.args.map valueArg with
      | [some lo, some hi] => words [(lo, hi + 1)]
      | _ => none
    | g => if d.args.isEmpty && cursors.contains g then some .cursor else none

/-- The declaration below the wrappers, and whether `NonZero` is among them. A
snapshot has the contents of the original value. -/
def unwrap (p : Sierra) : Nat → Nat → Option (Bool × Decl)
  | 0, _ => none
  | fuel + 1, t => do
    let d ← p.types.lookup t
    if d.generic == "Snapshot" then
      let [a] := d.args | none
      unwrap p fuel (← typeArg a)
    else if d.generic == "NonZero" then
      let [a] := d.args | none
      return (true, (← unwrap p fuel (← typeArg a)).2)
    else return (false, d)

/-- The two pointers of an array give its length only if its elements have cells. -/
def countable (p : Sierra) : Shape → Bool
  | .arr t => (p.typeSize t).any (0 < ·)
  | _ => true

/-- **The declared types of a program.** -/
def decls (p : Sierra) : Decls where
  node t := (p.typeSize t).bind fun _ => (unwrap p (p.types.length + 1) t).bind fun (nz, d) =>
    ((shape p d).filter (countable p)).map (⟨nz, ·⟩)
  size t := (p.typeSize t).getD 0

/-! ## Signatures -/

/-- The types a value of this shape contains. -/
def inside : Shape → List Nat
  | .struct ts | .enum ts _ => ts
  | .box t | .arr t | .nullable t => [t]
  | .num .. | .cursor | .words .. | .junk => []

/-- Does the shape say what its cells are? -/
def stated : Shape → Bool
  | .junk => false
  | _ => true

private def reach (D : Decls) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, t :: todo, seen =>
    if seen.contains t then reach D fuel todo seen
    else reach D fuel (((D.node t).map (inside ·.shape)).getD [] ++ todo) (t :: seen)

/-- Every type in the list is declared, with all it contains. -/
def closed (D : Decls) (seen : List Nat) : Bool :=
  seen.all fun t => (D.node t).any fun n => stated n.shape && (inside n.shape).all seen.contains

/-- The types reachable from `ts`, if contents can be stated for all of them. -/
def reader (p : Sierra) (ts : List Nat) : Option (List Nat) :=
  let edges := (p.types.map fun (_, d) => d.args.length + 1).sum
  let seen := reach (decls p) (ts.length + edges + 1) ts []
  if ts.all seen.contains && closed (decls p) seen then some seen else none

/-- **Declared argument and result types of a function.** -/
def signature (p : Sierra) (F : SFunc) : Option (List Nat × List Nat) :=
  let ins := F.params.map Prod.snd
  (reader p (ins ++ F.rets)).map fun _ => (ins, F.rets)

/-- Nothing below an accepted type is left out. -/
theorem reader_closed {p : Sierra} {ts seen : List Nat} (h : reader p ts = some seen) :
    (∀ t ∈ ts, t ∈ seen) ∧ ∀ t ∈ seen, ∃ n, (decls p).node t = some n ∧
      stated n.shape = true ∧ ∀ u ∈ inside n.shape, u ∈ seen := by
  simp only [reader] at h
  split at h <;> cases h
  next ok =>
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, closed, Option.any_eq_true] at ok
  exact ok

/-- The types are the ones in the function's own declaration. -/
theorem signature_declared {p : Sierra} {F : SFunc} {ins outs : List Nat} (h : signature p F = some (ins, outs)) :
    ins = F.params.map Prod.snd ∧ outs = F.rets := by
  simp only [signature, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- Where each builtin pointer of a call starts: at the argument of its type. -/
def starts (F : SFunc) (args : List Refine.Value) (t : Nat) : Option Felt :=
  (((F.params.map Prod.snd).zip args).lookup t).bind List.head?

/-- How a call of `F` with these raw arguments is read through a memory. -/
def view (p : Sierra) (F : SFunc) (args : List Refine.Value) (cap : Nat) (H : HairyCairoSpec.Sierra.Heap) : View :=
  ⟨decls p, cap, starts F args, H⟩

/-! ## An address is not a number -/

/-- The declarations that hold a number. -/
def numbers : List String := "BoundedInt" :: integers.map Prod.fst

private theorem lookup_mem {g : String} : ∀ {xs : List (String × Int × Int)} {r : Int × Int},
    xs.lookup g = some r → g ∈ xs.map Prod.fst
  | [], _, h => by cases h
  | (k, _) :: xs, _, h => by
    rw [List.lookup_cons] at h
    split at h
    · next e => simp [eq_of_beq e]
    · exact List.mem_cons_of_mem _ (lookup_mem h)

private theorem range_number {d : Decl} {r : Int × Int} (h : range d = some r) : d.generic ∈ numbers := by
  unfold range at h
  split at h
  · next e => simp [numbers, eq_of_beq e]
  · split at h
    · exact List.mem_cons_of_mem _ (lookup_mem h)
    · cases h

private theorem words_no_number {rs : List (Int × Int)} {b : Bool} {lo hi : Int} {fits : hi - lo ≤ PRIME} :
    words rs b ≠ some (.num lo hi fits) := by
  unfold words
  split <;> simp

private theorem shape_number {p : Sierra} {d : Decl} {lo hi : Int} {fits : hi - lo ≤ PRIME}
    (h : shape p d = some (.num lo hi fits)) :
    range d = some (lo, hi) := by
  unfold shape at h
  split at h
  · next e =>
    split at h <;> cases h
    exact e
  · split at h
    · simp at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      split at h <;> cases h
    · split at h <;> cases h
    · split at h <;> cases h
    · split at h <;> cases h
    · cases h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact absurd h words_no_number
      · cases h
    · split at h
      · exact absurd h words_no_number
      · cases h
    · split at h
      · exact absurd h words_no_number
      · cases h
    · split at h <;> cases h

/-- **If cells read as a number, the declaration below the wrappers is a number
type**, and the number is in its range. -/
theorem numeric {p : Sierra} {W : View} (from_ : W.decls = decls p) {x : Int} {t : Nat} {c : Refine.Value}
    (h : Reads W (.num x) t c) : ∃ nz d lo hi, unwrap p (p.types.length + 1) t = some (nz, d) ∧
      d.generic ∈ numbers ∧ range d = some (lo, hi) ∧ lo ≤ x ∧ x < hi := by
  obtain ⟨nz, lo, hi, fits, n, l, r⟩ := h.numeric
  simp only [from_, decls, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff,
    Node.mk.injEq] at n
  obtain ⟨_, _, ⟨_, d⟩, e, _, ⟨s, _⟩, rfl, rfl⟩ := n
  exact ⟨_, d, lo, hi, e, range_number (shape_number s), shape_number s, l, r⟩

/-- Any other declaration refuses every number. -/
theorem address_refused {p : Sierra} {W : View} (from_ : W.decls = decls p) {t : Nat} {d : Decl}
    (declared : p.types.lookup t = some d) (plain : d.generic ≠ "Snapshot" ∧ d.generic ≠ "NonZero")
    (other : d.generic ∉ numbers) (x : Int) (c : Refine.Value) : ¬Reads W (.num x) t c := by
  intro h
  obtain ⟨_, d', _, _, e, mem, _⟩ := numeric from_ h
  simp only [unwrap, declared, Option.bind_eq_bind, Option.bind_some, beq_iff_eq, plain.1, plain.2, ite_false,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  exact other (e.2 ▸ mem)

/-- A declared box is never a number, whatever its cell holds. -/
theorem box_refused {p : Sierra} {W : View} (from_ : W.decls = decls p) {t : Nat} {args : List Lean.Json}
    (declared : p.types.lookup t = some ⟨"Box", args⟩) (x : Int) (c : Refine.Value) : ¬Reads W (.num x) t c :=
  address_refused from_ declared (by simp) (show "Box" ∉ numbers by decide) x c

/-- Neither is a declared array. -/
theorem array_refused {p : Sierra} {W : View} (from_ : W.decls = decls p) {t : Nat} {args : List Lean.Json}
    (declared : p.types.lookup t = some ⟨"Array", args⟩) (x : Int) (c : Refine.Value) : ¬Reads W (.num x) t c :=
  address_refused from_ declared (by simp) (show "Array" ∉ numbers by decide) x c

/-- Neither is a builtin or system pointer. -/
theorem cursor_refused {p : Sierra} {W : View} (from_ : W.decls = decls p) {t : Nat} {d : Decl}
    (declared : p.types.lookup t = some d) (pointer : d.generic ∈ cursors) (x : Int) (c : Refine.Value) :
    ¬Reads W (.num x) t c := by
  refine address_refused from_ declared ?_ ?_ x c <;>
    (revert pointer; generalize d.generic = g; intro pointer
     simp only [cursors, List.mem_cons, List.not_mem_nil, or_false] at pointer
     rcases pointer with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

end HairyCairoChecker.V1.Declared
