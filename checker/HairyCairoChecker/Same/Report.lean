import HairyCairoChecker.Same.Build

/-! # The report on two programs

One line for each pair of functions: `same`, which `same_sound` proves, or `not decided` with the
first place where the search stopped. A report never says that the behaviour changed, because the
search shows no such thing. -/

namespace HairyCairoChecker.Same

open Lean (Json)
open HairyCairoChecker.V1

/-- A value, for a reader. -/
private def value : HairyCairoSpec.Improve.Val → String
  | .word n => if n < 2 ^ 64 then toString n else s!"0x{String.ofList (Nat.toDigits 16 n)}"
  | .cons x y => s!"[{value x} . {value y}]"
  | .variant i x => s!"variant {i} {value x}"
  | .nil => "nil"
  | _ => "?"

/-- An expression, for a reader. -/
private def show_ (names : Nat → Option Term) : Nat → HairyCairoSpec.Same.Ex → String
  | 0, _ => "..."
  | _, .atom c => s!"x{c}"
  | _, .lit v => value v
  | n + 1, .app h xs =>
    let f : HairyCairoSpec.Same.Fn → String
      | .lib i _ | .sole i _ => match names i with
        | some (.decl g _) => g
        | _ => "?"
      | .fn f => ((reprStr f).splitOn "Fun.").getLastD ""
    let h := match h with
      | .index g => s!"branch of {f g}"
      | .result g j => if j == 0 then f g else s!"{f g}.{j}"
      | .same => "equal" | .flip => "not" | .less => "less"
    s!"{h}({", ".intercalate (xs.args.map (show_ names n))})"
  | _, _ => "()"

/-- What both programs hold at an obstacle. -/
private def explain (names : Nat → Option Term) (s : State) : Json :=
  let places (ps : HairyCairoSpec.Same.Places) := Json.arr (ps.map fun (x, e) =>
    Json.str s!"{x.1}:{x.2} = {show_ names 7 e}").toArray
  Json.mkObj [("old", places s.old), ("new", places s.new),
    ("known", .arr (s.known.map fun (e, b) => Json.str s!"{show_ names 7 e} = {b}").toArray),
    ("pending", .arr (s.pending.map fun ((e, b), k) =>
      Json.str s!"{if k then "new" else "old"}: {show_ names 7 e} = {b}").toArray)]

/-- A constant, for a reader. The number of an unknown value would say nothing. -/
private def constant : HairyCairoSpec.Same.Ex → Json
  | .lit (.word n) => .str s!"0x{String.ofList (Nat.toDigits 16 n)}"
  | _ => .null

/-- The statements of one program on a path, without repetitions. -/
private def statements (path : List Nat) : Json :=
  .arr <| (path.foldl (init := #[]) fun out n => if out.back? == some n then out else out.push n).map
    fun n : Nat => (n : Json)

/-- Some things in one sentence. -/
private def listed : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | a :: more => s!"{a}, {listed more}"

/-- The name of the answer. One that leaves something out has another name, because it says less. -/
def Scope.word (s : Scope) : String :=
  let apart := (if s.reads matches .steady then ["reads"] else []) ++ (if s.quiet then ["panic data"] else []) ++
    if s.paid then ["running out of gas"] else []
  if apart.isEmpty then "same" else s!"same apart from {listed apart}"

/-- What the reader has to know about an answer that leaves something out. -/
def Scope.premise (s : Scope) : Option String :=
  let steady := if s.reads matches .steady then
    ["All storage reads are in address domain 0. The proof takes it that such a read succeeds and changes nothing, that its answer depends only on the \
      address and on the other system calls before it, and that the execution info is the same during the whole \
      call. The two programs may read other places, and in another order."] else []
  let quiet := if s.quiet then
    ["If a call panics, both programs panic after the same system calls, but the data of the panic can differ. A \
      contract that calls this one can read these data."] else []
  let paid := if s.paid then
    ["Calls in which a withdrawal of gas fails were left out. The two programs may ask for gas at other places, so \
      with little gas one can stop where the other one goes on or stops in another way."] else []
  match steady ++ quiet ++ paid with
  | [] => none
  | parts => some (" ".intercalate parts)

/-- Compare the functions at these positions, and tell whether all are the same. With `full` an
obstacle comes with the values that both programs hold there. -/
def report (scope : Scope) (p q : Sierra) (pairs : List (Nat × Nat)) (full : Bool := false) :
    Except String (Bool × Json) := do
  let x ← ready scope p q
  let mut fs := #[]
  for (i, j) in pairs do
    let some f := p.funcs[i]? | throw s!"OBL-SAME: the first program has no function {i}"
    let some f' := q.funcs[j]? | throw s!"OBL-SAME: the second program has no function {j}"
    fs := fs.push (f, f')
  let mut all := true
  let mut rows := #[]
  for ((i, j), ⟨(f, f'), a⟩) in pairs.zip (answers x x.guide fs.toList) do
    let ids := [("old", Json.num i), ("new", Json.num j)]
    -- The search can find a graph that the checker refuses, so the reason comes first.
    let (one, other) := (x.foreign x.old f, x.foreign x.new f')
    let a := if one.isNone && other.isNone then a else
      .undecided { old := one.getD f.entry, new := other.getD f'.entry, reason := "a storage read names an \
        address domain that is not known to be 0, so the proof cannot take it that the read succeeds" }
    match a with
    | .same .. =>
      rows := rows.push <| Json.mkObj <| ids ++ [("result", .str scope.word), ("evidence", .str "proved")]
    | .undecided why =>
      all := false
      rows := rows.push <| Json.mkObj <| ids ++ [("result", .str "not decided"), ("obstacle",
        Json.mkObj <| [("reason", .str why.reason), ("old_statement", .num why.old),
          ("new_statement", .num why.new), ("old_path", statements (why.path.map (·.1))),
          ("new_path", statements (why.path.map (·.2)))] ++
          (match why.differs with
            | some (e, e') => [("old_operand", constant e), ("new_operand", constant e')]
            | none => []) ++ match why.state with
            | some s => if full then [("state", explain x.merged.name s)] else []
            | none => [])]
  let premise := (scope.premise.map fun text => ("premise", Json.str text)).toList
  return (all, Json.mkObj <| [("format", .str "hc-check/same/v1"),
    ("exception", .str "Both programs were compared without gas. A run that runs out of gas in one \
      program need not do so in the other.")] ++ premise ++
    [("functions", .arr rows)])

/-- What `classify` says about each libfunc: its kind, the number of cursors that come first and the
number of results on each branch. For a read of the state the number of operands that it does not look at
comes before. A test compares them with the signatures of the pinned compiler. -/
def declarations (view : View) (p : Sierra) : Json :=
  let named : HairyCairoSpec.Same.Fun → String
    | .keep => "keep" | .second => "second" | .copy => "copy" | .nothing => "nothing" | .const _ => "const"
    | .build _ => "build" | .split _ => "split" | .init .. => "init" | .pick _ => "pick" | .not => "not"
    | .equal => "equal" | .isZero => "is-zero" | .wideZero => "wide-zero" | .add => "add" | .sub => "sub"
    | .mul => "mul" | .base => "base" | .below _ => "below"
    | .constrain _ => "constrain" | .trim _ => "trim" | .trimLast _ => "trim-last" | .overSub _ => "over-sub" | .overAdd _ => "over-add"
    | .divide => "divide" | .append => "append" | .length => "length"
    | .front _ => "front" | .tag _ => "tag" | .halves => "halves" | .which => "which"
  let kind : Option HairyCairoSpec.Same.Decl → String × List Nat
    | none => ("refused", [])
    | some (.sure k (.fn f) _) => (named f, k :: f.widths)
    | some (.sure k (.lib _ ws) _) => ("function", k :: ws)
    | some (.sure k (.sole _ ws) h) => ("read", h :: k :: ws)
    | some (.other _) => ("other", [])
    | some (.syscall widths) => ("syscall", widths)
    | some .withdraw => ("withdraw", [])
    | some .refund => ("refund", [])
    | some .squash => ("squash", [])
  Json.arr <| (p.libfuncs.map fun (lib, d) =>
    let (k, ns) := kind (spelled p lib >>= classify view lib)
    Json.arr #[.num lib, .str d.generic, .str k, .arr (ns.map fun n : Nat => (n : Json)).toArray]).toArray

end HairyCairoChecker.Same
