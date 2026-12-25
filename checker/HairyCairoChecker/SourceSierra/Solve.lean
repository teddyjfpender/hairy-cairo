import HairyCairoChecker.SourceSierra.Widen

/-!
# Building the table of cut points

`solve` explores a cut point and first settles every callee that the exploration asks for. A proved
table holds only cut points whose list of endings is complete. A function outside every call cycle
is explored once. The functions of a cycle are solved together: `settle` starts with no endings,
explores, adds what it finds, and widens the arguments and the endings until nothing changes. Then
`close` explores the group once more and proves it with `closed_right`.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra
open HairyCairoSpec.Sierra (RunContext)

variable {cx : Context}

/-- A table of cut points that are right. -/
abbrev Table (cx : Context) := { T : List Point // ∀ c ∈ T, c.Right cx }

/-- What `solve` returns: a table, and the endings of the cut point. -/
structure Solved (cx : Context) (c : Point) where
  /-- The table with everything that was solved. -/
  table : Table cx
  /-- The endings. -/
  alts : List Alt
  /-- They are complete. -/
  right : Point.Right cx { c with alts }

/-- Adds a cut point. -/
def Table.add (T : Table cx) (c : Point) (h : c.Right cx) : Table cx :=
  ⟨c :: T.1, fun d m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (T.2 d)⟩

/-- **A successful exploration completes the cut point.** -/
theorem explored {gs : Guess} {T : Table cx} {c : Point} {n : Nat} {as : List Alt}
    (e : explore gs cx T.1 n c.start = .ok as) : Point.Right cx { c with alts := as } :=
  fun full H _ => explore_sound (fun d m k _ => T.2 d m full H k) e

/-- The refusal of an exploration. -/
def Stop.message : Stop → String
  | .refuse pc why => s!"at Sierra statement {pc}: {why}"
  | .need c .. => s!"at Sierra entry {c.pc}: a call outside its cut point"

/-! ## Groups -/

/-- Explores each cut point of a group with the group as its table. -/
def closeEach (gs : Guess) (cx : Context) (steps : Nat) (T : List Point) : (A : List Point) →
    Except String (PLift (∀ c ∈ A, c.Closed cx T))
  | [] => .ok ⟨nofun⟩
  | c :: cs => match e : explore gs cx T steps c.start with
    | .error s => .error s.message
    | .ok as =>
      if fit : (as.all fun a => c.alts.any fun b => a.fits c.ints b (matchAlt c.ints a b)) = true
      then match closeEach gs cx steps T cs with
        | .error e => .error e
        | .ok ⟨rest⟩ => .ok ⟨fun d m => (List.mem_cons.mp m).elim (fun q => q ▸ ⟨gs, steps, as, e,
            fun a am => by
              obtain ⟨b, bm, ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp fit a am)
              exact ⟨b, bm, _, ok⟩⟩) (rest d)⟩
      else .error s!"at Sierra entry {c.pc}: an ending outside the invariant"

/-- Adds a group that closes. -/
def close (gs : Guess) (cx : Context) (steps : Nat) (T : Table cx) (A : List Point) :
    Except String (Table cx) :=
  match closeEach gs cx steps (A ++ T.1) A with
  | .error e => .error e
  | .ok ⟨all⟩ => .ok ⟨A ++ T.1, fun c m =>
      (List.mem_append.mp m).elim (closed_right T.2 all c) (T.2 c)⟩

/-- What one pass over a group found. -/
inductive Pass where
  /-- Nothing new. -/
  | stable
  /-- The group with something new. -/
  | grown (A : List Point)
  /-- A call to a function outside the cycle. -/
  | outside (d : Point)
  /-- Refused. -/
  | refused (why : String)

/-- The source parts of the starts have one form. -/
def sameStart : Option (Start × List SV) → Option (Start × List SV) → Bool
  | none, none => true
  | some (a, _), some (b, _) => a.here b.focus
  | _, _ => false

/-- The group with a cut point for a call that it does not cover: a wider one, or a new one. -/
def absorb (cx : Context) (d : Point) (s : State) (args : List Cells) : List Point → List Point
  | [] => [d]
  | c :: cs =>
    let types := ((cx.p.funcs.find? (·.entry == c.pc)).map (·.params.map (·.2))).getD []
    match (if c.pc = d.pc && c.purse == d.purse && sameStart c.fn d.fn then widen cx.p types c s args else none) with
    | some e => e :: cs
    | none => c :: absorb cx d s args cs

/-- Explores the cut points of a group until something changes. `done` is the part before. -/
def pass (gs : Guess) (cx : Context) (steps : Nat) (T : List Point) : List Point → List Point →
    Pass
  | _, [] => .stable
  | done, c :: cs => match explore gs cx (done ++ c :: cs ++ T) steps c.start with
    | .error (.refuse pc why) => .refused (Stop.refuse pc why).message
    | .error (.need d s args) =>
      if cx.cycles.lookup d.pc == cx.cycles.lookup c.pc then
        .grown (absorb cx d s args (done ++ c :: cs))
      else .outside d
    | .ok as =>
      let types := ((cx.p.funcs.find? (·.entry == c.pc)).map (·.rets)).getD []
      match grow cx.p types c.facts c.ints c.alts as false with
      | none => .refused s!"at Sierra entry {c.pc}: no invariant for the endings"
      | some (_, false) => pass gs cx steps T (done ++ [c]) cs
      | some (alts, true) => .grown (done ++ { c with alts } :: cs)

/-- Solves a cut point, or the group of a call cycle, with everything that it calls. -/
def settle (gs : Guess) (cx : Context) (steps : Nat) : Nat → Table cx → List Point →
    Except String (Table cx)
  | 0, _, _ => .error "too many cut points"
  | n + 1, T, A =>
    let outside := fun d => match settle gs cx steps n T [d] with
      | .error e => .error e
      | .ok T => settle gs cx steps n T A
    match A with
    | [] => .ok T
    | c :: cs =>
      if (cx.cycles.lookup c.pc).isSome then match pass gs cx steps T.1 [] (c :: cs) with
        | .stable => close gs cx steps T (c :: cs)
        | .grown A => settle gs cx steps n T A
        | .outside d => outside d
        | .refused why => .error why
      else match e : explore gs cx T.1 steps c.start with
        | .ok _ => .ok (T.add _ (explored e))
        | .error (.need d ..) => outside d
        | .error s => .error s.message

/-- Explores a cut point and everything that it calls. -/
def solve (gs : Guess) (cx : Context) (steps : Nat) : Nat → Table cx → (c : Point) →
    Except String (Solved cx c)
  | 0, _, _ => .error "too many cut points"
  | n + 1, T, c => match e : explore gs cx T.1 steps c.start with
    | .ok as => .ok ⟨if (cx.cycles.lookup c.pc).isSome then T else T.add _ (explored e), as,
        explored e⟩
    | .error (.need d ..) => match settle gs cx steps n T [d] with
      | .error e => .error e
      | .ok T => solve gs cx steps n T c
    | .error s => .error s.message

end HairyCairoChecker.V1.SourceSierra
