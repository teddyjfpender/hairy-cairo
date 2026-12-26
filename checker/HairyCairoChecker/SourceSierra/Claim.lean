import HairyCairoChecker.SourceSierra.Recorded
import HairyCairoChecker.Target.Pass
import HairyCairoSpec.Cairo.Cells
import HairyCairoSpec.Cairo.Reader
import HairyCairoSpec.SourceSierra.Length

/-!
# What an accepted check says

`Follows` is the statement of the source-to-Sierra validator: every accepted Sierra run of every
entry shows the ending that the source text has for the same arguments. It starts from the bytes of
the file and speaks about every context, so about every address and hint that a prover may choose.
`Link` fixes which Sierra call belongs to a source call, and `Reads` how results are compared.

**`Follows` speaks about finished runs.** Alone it holds for a Sierra program that never returns. If
the source has no loop and no recursion, `Validated` adds `Stops`, which excludes such a program. For
a source with a loop or recursion nothing in `Validated` does (`Controls.forever_validated`).

These definitions are trusted. They are the same for every program.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Source
open HairyCairoSpec.Cairo (Observation SourceInput)
open HairyCairoChecker.V1.Target (Input isRc isGas wrapped unwrap gasLeft widths)

/-! ## The source side -/

/-- A source call with a base for the range-check segment. -/
abbrev Call (src : ByteArray) := SourceInput src .unmetered × { rc : Nat // rc < 2 ^ 63 }

/-- The function that a call names. A call of an unknown function does not occur in `SourceInput`.
-/
def declOf (src : ByteArray) (i : Cairo.Invocation) : Cairo.Decl :=
  match Cairo.read src with
  | .ok P => (P[i.entry]?).getD ⟨[], [], .unit, .lit .unit, false, false⟩
  | .error _ => ⟨[], [], .unit, .lit .unit, false, false⟩

/-- The cells of each argument, in the order of the Sierra signature. -/
def userArgs (d : Cairo.Decl) (i : Cairo.Invocation) : List (List Felt) :=
  ((d.args ++ d.refs).zip (i.args ++ i.refs)).map fun x => x.1.cells x.2

/-- An ending of the source as an outcome of the platform. -/
def shown (d : Cairo.Decl) (o : Observation) : EndToEnd.Outcome :=
  ⟨o.ending.fold d .returned .panicked (.refused []) .diverged, o.gas⟩

/-- **The source side of the claim.** Only the bytes `src` occur in it. -/
def source (src : ByteArray) : Semantics ByteArray (Call src) EndToEnd.Outcome :=
  ((Cairo.meaning src .unmetered .free).comap Prod.fst).through fun j o =>
    shown (declOf src j.1.1) o

/-! ## Which Sierra call belongs to a source call -/

/-- **The Sierra call of each source call.** The table gives positions of functions in both files.
It is printed with the claim and compared with the names in the files. -/
structure Link (p : Sierra) (src : ByteArray) (table : List (Nat × Nat)) where
  /-- The Sierra call. -/
  place : Call src → Input p
  /-- It calls the function that the table gives. -/
  entry : ∀ j, ∃ k, table.lookup j.1.1.entry = some k ∧ p.funcs[k]? = some (place j).f
  /-- With the same base. -/
  base : ∀ j, (place j).rc = j.2.1
  /-- With exactly the source arguments. `Input.placed` fixes the others. -/
  args : ∀ j, (((place j).f.params.map Prod.snd).zip (place j).args).filterMap
      (fun x => if isRc p x.1 then none else some x.2) = userArgs (declOf src j.1.1) j.1.1

private theorem same_args {p : Sierra} : ∀ {ts : List Nat} {as bs : List Sierra.Value},
    as.length = ts.length → bs.length = ts.length →
    (∀ (k t : Nat), ts[k]? = some t → isRc p t = true → as[k]? = bs[k]?) →
    (ts.zip as).filterMap (fun x => if isRc p x.1 then none else some x.2) =
      (ts.zip bs).filterMap (fun x => if isRc p x.1 then none else some x.2) → as = bs
  | [], [], [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _, _, _ | _ :: _, _, [], _, h, _, _ => by cases h
  | [], _ :: _, _, h, _, _, _ | [], _, _ :: _, _, h, _, _ => by cases h
  | t :: ts, a :: as, b :: bs, ha, hb, rc, e => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    have tail := fun k u h => rc (k + 1) u h
    simp only [List.getElem?_cons_succ] at tail
    simp only [List.zip_cons_cons, List.filterMap_cons] at e
    by_cases q : isRc p t = true
    · simp only [q, ite_true] at e
      rw [Option.some.inj (rc 0 t rfl q), same_args ha hb tail e]
    · simp only [q, Bool.false_eq_true, ite_false, List.cons.injEq] at e
      rw [e.1, same_args ha hb tail e.2]

/-- **The table leaves no choice**: two links place every call in the same way. -/
theorem Link.only {p : Sierra} {src : ByteArray} {table : List (Nat × Nat)} (L M : Link p src table)
    (j : Call src) : (L.place j).f = (M.place j).f ∧ (L.place j).args = (M.place j).args := by
  obtain ⟨k, a, b⟩ := L.entry j
  obtain ⟨l, c, d⟩ := M.entry j
  cases a.symm.trans c
  have f := Option.some.inj (b.symm.trans d)
  refine ⟨f, ?_⟩
  have long : ∀ N : Link p src table, (N.place j).args.length =
      ((N.place j).f.params.map Prod.snd).length := fun N => by
    obtain ⟨ins, dom, typed⟩ := (N.place j).typed
    have := Automatic.inputDomains_length dom
    rw [typed.length, this, List.length_map]
  have la := long L
  have eq := (L.args j).trans (M.args j).symm
  have pl := (L.place j).placed
  rw [f] at la eq pl
  refine same_args la (long M) (fun k t h q => ?_) eq
  rw [pl k t h q, (M.place j).placed k t h q, L.base, M.base]

/-! ## How results are compared -/

/-- The type is a panic result of the corelib. The name must hash to the identifier of the type, and
no other crate can declare a name in `core::panics`. -/
def panics (p : Sierra) (t : Nat) : Bool := (p.types.lookup t).any AutomaticBook.corePanicResult

/-- The type has the form of a panic result, whatever its name is: an enum with two variants, where a
field of the second one is an array. -/
def panicForm (p : Sierra) (t : Nat) : Bool := (do
  let [_, err] ← Automatic.members (← p.types.lookup t) "Enum" | none
  let fields ← Automatic.members (← p.types.lookup err) "Struct"
  guard (fields.any fun a => (p.types.lookup a).any fun (d : Decl) => d.generic == "Array")).isSome

/-- The size of the value in a panic result of the corelib, or `none` for another type, or if the
typing gate does not know the type of the value. -/
def panicResult (p : Sierra) (t : Nat) : Option Nat :=
  if panics p t then (Automatic.successLayout p t).map (·.1.cells.length) else none

/-- The size of the value in the result `t` when `t` is a panic result, and `none` otherwise. The
CASM pass reads the results of its class. Loops and functions without a range check are outside that
class, and their panic results are found by name. -/
def valueSize (p : Sierra) (mode : Semantic.Mode) (f : SFunc) (t : Nat) : Option Nat :=
  match mode with
  | .deterministic => wrapped p .deterministic f t
  | .family => match Target.Typing.declaredPost p f with
    | some _ => wrapped p .family f t
    | none => panicResult p t

/-- The returned value: without the range-check pointer, the gas counter and the wrapper of a panic
result. `readable` says that every panic result has its wrapper removed, and nothing else has. It is
`Target.returned` for the class of the CASM pass (`results_covered`). -/
def results (p : Sierra) (mode : Semantic.Mode) (f : SFunc) (vs : List Sierra.Value) : List Felt :=
  (f.rets.zip vs).flatMap fun x =>
    if isRc p x.1 || isGas p x.1 then [] else unwrap (valueSize p mode f x.1) x.2

/-- The selector of a panic result. It is 0 for a function without one that `valueSize` reads, and
`readable` excludes the others. -/
def selector (p : Sierra) (mode : Semantic.Mode) (f : SFunc) (vs : List Sierra.Value) : Felt :=
  match f.rets.getLast?, vs.getLast? with
  | some t, some v => if (valueSize p mode f t).isSome then v.headD 0 else 0
  | _, _ => 0

/-- The last two cells point at an array in memory with exactly these words. There are fewer than
`PRIME` of them, so the two pointers give their number. -/
def PanicWords (heap : Sierra.Heap) (cells : List Felt) (words : List Felt) : Prop :=
  words.length < PRIME ∧ ∃ front a b, cells = front ++ [a, b] ∧ b = a + Felt.ofNat' words.length ∧
    ∀ k x, words[k]? = some x → heap ((a.val + k) % PRIME) = some x

/-- **The Sierra results show this outcome.** A return is compared cell by cell. A panic is compared
by its selector and, when the run records its appends, by every word of its data. -/
inductive Reads (full : Prop) (p : Sierra) (mode : Semantic.Mode) (f : SFunc) (heap : Sierra.Heap)
    (vs : List Sierra.Value) : EndToEnd.Outcome → Prop where
  /-- A return. -/
  | returned : selector p mode f vs = 0 →
      Reads full p mode f heap vs ⟨.returned (results p mode f vs), gasLeft p f vs⟩
  /-- A panic, with the gas cell next to it. Only the policy for panic results can read it. -/
  | panicked {words : List Felt} : mode = .family → selector p mode f vs = 1 →
      (full → PanicWords heap vs.flatten words) →
      Reads full p mode f heap vs ⟨.panicked words, gasLeft p f vs⟩

/-- **The statement of the validator.** Every accepted Sierra run of every entry shows a behaviour
of the source. `full` limits the claim to runs that have their appends in memory, and adds the exact
words of a panic. -/
def Follows (full : Prop) (p : Sierra) (md : Meta) (mode : Semantic.Mode) (src : ByteArray)
    {table : List (Nat × Nat)} (L : Link p src table) : Prop :=
  ∀ (j : Call src) (H : Sierra.RunContext) (vs : List Sierra.Value),
    Refine.Returns (recorded full p md) H (L.place j).f.entry
      (Refine.Env.ofList ((L.place j).f.params.map Prod.fst) (L.place j).args) vs →
    vs.map List.length = widths p (L.place j).f ∧
    ∃ o, (source src).possible src j o ∧ Reads full p mode (L.place j).f H.heap vs o

/-- The range check and the gas counter come before every other type, as in the calling convention. -/
def implicitsFirst (p : Sierra) (ts : List Nat) : Bool :=
  (ts.dropWhile fun t => isRc p t || isGas p t).all fun t => !(isRc p t || isGas p t)

/-- **Exactly the panic results of the corelib are read as panic results.** Such a type must have a
known size of its value, and only the last result can have one. No other type may have a size, and none
may have the form of a panic result: a user can declare a type with that form, and a file can leave out
the name of the real one. -/
def panicsRead (p : Sierra) (mode : Semantic.Mode) (f : SFunc) : Bool :=
  (f.rets.dropLast.all fun t => (valueSize p mode f t).isNone) &&
  f.rets.all fun t => if (valueSize p mode f t).isSome then panics p t
    else !(panicForm p t || panics p t)

/-- The return type of an entry can be read: an ordinary result, or one panic result at the end. A
panic result with a value of an unknown type cannot, under either policy. The pointer and the counter
come first also in a function whose declared result the typing gate knows. -/
def readable (p : Sierra) (mode : Semantic.Mode) (f : SFunc) : Bool :=
  panicsRead p mode f && match mode with
  | .deterministic => true
  | .family => implicitsFirst p (f.params.map Prod.snd) && implicitsFirst p f.rets &&
    match Target.Typing.declaredPost p f with
    | some (.ordinary _) => true
    | some (.result id _ _) =>
      f.rets.getLast? == some id && panics p id && f.rets.all fun t => !isGas p t
    | some (.panicking _ (some (id, _))) => f.rets.getLast? == some id && panics p id && !isGas p id
    | some _ => false
    | none => true

/-- A function that returns no gas counter leaves no gas. -/
theorem gasLeft_none {p : Sierra} {f : SFunc} (h : (f.rets.all fun t => !isGas p t) = true)
    (vs : List Sierra.Value) : gasLeft p f vs = 0 := by
  unfold gasLeft
  rw [List.find?_eq_none.mpr fun x m => ?_]
  · rfl
  · simpa using List.all_eq_true.mp h x.1 (List.of_mem_zip m).1

/-- The source has no loop and no recursion, so each of its runs ends (`Cairo.Behaves.ends`). -/
def Straight (src : ByteArray) : Prop :=
  ∃ P, Cairo.read src = .ok P ∧ P.halts .unmetered = true

/-- **Every Sierra run of the call stops**: one number bounds the length of all of them, in every
context. `Runs` counts the statements from the start, also in a run that never returns. A run may
still stop at a statement that permits no result. -/
def Stops (p : Sierra) (md : Meta) (i : Input p) : Prop :=
  ∃ N, ∀ full H n, SourceSierra.Runs (recorded full p md) H n i.f.entry
    (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) → n ≤ N

/-- **What an accepted check gives.** -/
structure Validated (p : Sierra) (md : Meta) (mode : Semantic.Mode) (src : ByteArray)
    (table : List (Nat × Nat)) : Prop where
  /-- The source has an entry that can be called. -/
  inhabited : Nonempty (Call src)
  /-- Every source call has its Sierra call, and every Sierra run of it shows the source. -/
  follows : ∃ L : Link p src table, (∀ full, Follows full p md mode src L) ∧
    (∀ j, readable p mode (L.place j).f = true) ∧
    -- Without this a program that never returns would satisfy `Follows`.
    (Straight src → ∀ j, Stops p md (L.place j))

end HairyCairoChecker.V1.SourceSierra
