import HairyCairoSpec.Improve.Reach
import HairyCairoChecker.Same.Renumber

/-! # System calls that a function never makes

`Prepared.accepts` checks a set of statements that has the first statement of a function and everything that it can
lead to. The set comes from `search`, which is not trusted. `asks_sound` and `never_asks` say what an accepted
set means: each request of each run comes from a system call in the set. They are about the Sierra program as it was
read, on values, with the declarations as `Same/Meaning.lean` describes them, where a read is a system call like
all others (`Reads.calls`). They say nothing about CASM, and
nothing about what another contract does when it is called.

A function that can reach a libfunc without a meaning is refused. In the model a run would stop there, and nothing
would be known about the real one. -/

namespace HairyCairoChecker.Effects

open Lean (Json)
open HairyCairoChecker.V1 HairyCairoChecker.Same
open HairyCairoSpec (Felt)
open HairyCairoSpec.Improve (Val Shows Mode)
open HairyCairoSpec.Improve.Reach (Marked leads closed closed_sound asked_within)
open HairyCairoSpec.EndToEnd (Request Reply Ending)
open HairyCairoSpec.Simulation (Listing Row)

/-- PREMISE. A system call announces itself to the host with its own selector. -/
def Named (w : World) (selector : String → Felt) : Prop :=
  ∀ g args vs q, w.request (.decl g args) vs = some q → q.1 = selector g

/-- A program, prepared once for all its functions. -/
structure Prepared (p : Sierra) where
  /-- The declarations, spelled out. The program is compared with itself. -/
  merged : Merged
  /-- They are right. -/
  right : merge p p = .ok merged
  /-- What each of them does. -/
  table : Array (Option HairyCairoSpec.Same.Decl) := merged.table.terms.map (describe .calls)
  /-- It is that. -/
  tabled : table = merged.table.terms.map (describe .calls) := by rfl
  /-- The statements. -/
  code : Listing := Matching.listing p
  /-- They are those of the program. -/
  codes : code = Matching.listing p := by rfl

/-- Prepare a program. -/
def prepare (p : Sierra) : Except String (Prepared p) :=
  match h : merge p p with
  | .ok m => .ok { merged := m, right := h }
  | .error e => .error e

variable {p : Sierra}

/-- What a libfunc of the program does. -/
def Prepared.does (x : Prepared p) (lib : Nat) : Option HairyCairoSpec.Same.Decl :=
  (x.table[x.merged.lib x.merged.old lib]?).join

theorem Prepared.does_eq (x : Prepared p) (lib : Nat) : x.does lib = spelled p lib >>= describe .calls := by
  rw [(merge_sound x.right lib).1]
  simp only [does, x.tabled, Array.getElem?_map, Merged.name]
  cases x.merged.table.terms[x.merged.lib x.merged.old lib]? <;> rfl

/-- The generic name of a libfunc. -/
def Prepared.generic (x : Prepared p) (lib : Nat) : Option String :=
  match x.merged.table.terms[x.merged.lib x.merged.old lib]? with
  | some (.decl g _) => some g
  | _ => none

/-- A statement of an accepted set: its libfunc has a meaning, and if this is a system call, it is in `names`. -/
def Prepared.fine (x : Prepared p) (names : List String) : Row → Bool
  | .op lib .. => match x.does lib with
    | none => false
    | some (.syscall _) => (x.generic lib).any names.contains
    | some _ => true
  | _ => true

/-- The set `inside` has the function `f` and all that it can reach, and its system calls are in `names`. -/
def Prepared.accepts (x : Prepared p) (f : SFunc) (inside : Array Bool) (names : List String) : Bool :=
  inside[f.entry]? == some true && closed x.code inside &&
    (List.range x.code.rows.size).all fun i => inside[i]? != some true || (x.code.rows[i]?).all (x.fine names)

private theorem asks_syscall {w : World} {name : Nat → Option Term} {lib request reply}
    (h : w.model .calls name lib = some (.ask request reply)) :
    ∃ t widths, name lib = some t ∧ describe .calls t = some (.syscall widths) ∧ request = w.request t := by
  unfold World.model HairyCairoSpec.Same.model at h
  cases ht : name lib with
  | none => simp [ht] at h
  | some t =>
    simp only [ht, Option.bind_eq_bind, Option.bind_some, classify] at h
    cases hd : describe .calls t with
    | none => simp [hd] at h
    | some d =>
      cases d with
      | syscall widths =>
        refine ⟨t, widths, rfl, hd, ?_⟩
        simp only [hd, Option.map_some, numbered, Option.some.injEq,
          HairyCairoSpec.Improve.Act.ask.injEq] at h
        rw [← h.1]
        simp only [World.through, ht, Option.getD_some]
      | sure k f h' => cases f <;> simp [hd, numbered] at h
      | _ => simp [hd, numbered] at h

/-- **Every request comes from a listed system call.** For all arguments and hosts, at all prices and budgets, for honest and
dishonest provers, and also in a run that has not ended: what the function asks the host has the selector of a
system call in `names`. -/
theorem asks_sound (x : Prepared p) {f : SFunc} {inside : Array Bool} {names : List String}
    (ok : x.accepts f inside names = true) {w : World} {selector : String → Felt} (named : Named w selector)
    {decode : List Val → Ending} {m : Mode} {host price args gas seen}
    (run : Shows ((entry .calls w p f).lts decode m host price) ((entry .calls w p f).init args gas) seen)
    {q : Request} {r : Reply} (asks : .ask q r ∈ seen.1) : ∃ g ∈ names, q.selector = selector g := by
  simp only [Prepared.accepts, Bool.and_eq_true, beq_iff_eq, x.codes] at ok
  obtain ⟨⟨start, shut⟩, fine⟩ := ok
  obtain ⟨n, t, steps, _⟩ := run
  obtain ⟨i, lib, site, as, brs, request, reply, vs, hi, row, act, asked⟩ :=
    asked_within (closed_sound shut) steps (S := Marked inside) ⟨start, nofun⟩ asks
  obtain ⟨d, widths, name, does, rfl⟩ := asks_syscall act
  have here := List.all_eq_true.mp fine i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp row).1)
  have what : x.does lib = some (.syscall widths) := by rw [x.does_eq, name]; exact does
  rw [show inside[i]? = some true from hi, row] at here
  simp only [bne_self_eq_false, Bool.false_or, Option.all_some, Prepared.fine, what] at here
  have term : x.merged.table.terms[x.merged.lib x.merged.old lib]? = some d := by
    rw [← name, (merge_sound x.right lib).1]; rfl
  unfold Prepared.generic at here
  rw [term] at here
  cases d with
  | decl g ts =>
    simp only [Option.any_some] at here
    exact ⟨g, List.contains_iff_mem.mp here, named g ts vs _ asked⟩
  | _ => simp at here

/-- **A system call that is not listed is never made**, if no listed one has the same selector. -/
theorem never_asks (x : Prepared p) {f : SFunc} {inside : Array Bool} {names : List String}
    (ok : x.accepts f inside names = true) {w : World} {selector : String → Felt} (named : Named w selector)
    {absent : String} (other : ∀ g ∈ names, selector g ≠ selector absent)
    {decode : List Val → Ending} {m : Mode} {host price args gas seen}
    (run : Shows ((entry .calls w p f).lts decode m host price) ((entry .calls w p f).init args gas) seen)
    {q : Request} {r : Reply} (asks : .ask q r ∈ seen.1) : q.selector ≠ selector absent := by
  obtain ⟨g, hg, eq⟩ := asks_sound x ok named run asks
  exact eq ▸ other g hg

/-! ## The report -/

/-- All statements that `first` can lead to. Not trusted. -/
def search (code : Listing) (first : Nat) : Array Bool := Id.run do
  let mut inside := Array.replicate code.rows.size false
  let mut todo := [first]
  repeat
    let i :: rest := todo | break
    todo := rest
    if inside[i]? == some false then
      inside := inside.set! i true
      if let some r := code.rows[i]? then todo := leads i r ++ todo
  return inside

/-- The system calls in a set, and its first statement without a meaning. -/
def Prepared.found (x : Prepared p) (inside : Array Bool) : List String × Option Nat := Id.run do
  let mut names := []
  let mut stop := none
  for h : i in [0:x.code.rows.size] do
    if inside[i]? != some true then continue
    let .op lib .. := x.code.rows[i] | continue
    match x.does lib, x.generic lib with
    | some (.syscall _), some g => if !names.contains g then names := g :: names
    | none, _ => if stop.isNone then stop := some i
    | _, _ => pure ()
  return (names.mergeSort (· ≤ ·), stop)

/-- For each function at these positions, the system calls that it can make. All others are proved to be absent. -/
def report (p : Sierra) (functions : List Nat) : Except String (Bool × Json) := do
  let x ← prepare p
  let mut all := true
  let mut rows := #[]
  for k in functions do
    let some f := p.funcs[k]? | throw s!"the program has no function {k}"
    let inside := search x.code f.entry
    let (names, stop) := x.found inside
    if x.accepts f inside names then
      rows := rows.push <| Json.mkObj [("function", .num k), ("evidence", .str "proved"),
        ("system_calls", .arr (names.map Json.str).toArray)]
    else
      all := false
      let lib := stop.bind fun i => x.code.rows[i]?.bind fun
        | .op lib .. => p.libfuncs.lookup lib
        | _ => none
      rows := rows.push <| Json.mkObj [("function", .num k), ("evidence", .str "unknown"),
        ("statement", stop.elim .null fun i => .num i),
        ("libfunc", lib.elim .null fun d => .str d.generic)]
  return (all, Json.mkObj [("format", .str "hc-check/effects/v1"), ("functions", .arr rows)])

end HairyCairoChecker.Effects
