import HairyCairoChecker.Same.Build

/-! # The report on two programs

One line for each pair of functions: `same`, which `same_sound` proves, or `not decided` with the
first place where the search stopped. A report never says that the behaviour changed, because the
search shows no such thing. -/

namespace HairyCairoChecker.Same

open Lean (Json)
open HairyCairoChecker.V1

/-- Compare the functions at these positions, and tell whether all are the same. -/
def report (p q : Sierra) (pairs : List (Nat × Nat)) : Except String (Bool × Json) := do
  let x ← ready p q
  let g := x.guide
  let mut all := true
  let mut rows := #[]
  for (i, j) in pairs do
    let some f := p.funcs[i]? | throw s!"OBL-SAME: the first program has no function {i}"
    let some f' := q.funcs[j]? | throw s!"OBL-SAME: the second program has no function {j}"
    let ids := [("old", Json.num i), ("new", Json.num j)]
    match compare x g f f' with
    | .same nodes _ _ =>
      rows := rows.push <| Json.mkObj <| ids ++
        [("result", .str "same"), ("evidence", .str "proved"), ("pairs", .num nodes.size)]
    | .undecided why =>
      all := false
      rows := rows.push <| Json.mkObj <| ids ++ [("result", .str "not decided"), ("obstacle",
        Json.mkObj [("reason", .str why.reason), ("old_statement", .num why.old),
          ("new_statement", .num why.new)])]
  return (all, Json.mkObj [("format", .str "hc-check/same/v1"),
    ("exception", .str "Both programs were compared without gas. A run that runs out of gas in one \
      program need not do so in the other."),
    ("functions", .arr rows)])

/-- What `classify` says about each libfunc: its kind and the numbers that fix its form. A test
compares them with the signatures of the pinned compiler. -/
def declarations (p : Sierra) : Json :=
  let kind : Option HairyCairoSpec.Improve.Decl → String × List Nat
    | none => ("refused", [])
    | some (.syscall widths) => ("syscall", widths)
    | some (.function n) => ("function", [n])
    | some .squash => ("squash", [])
    | some .other => ("other", [])
    | some (.known op) => match op with
      | .keep => ("keep", []) | .store => ("store", []) | .nothing => ("nothing", [])
      | .drop => ("drop", []) | .dup => ("dup", []) | .const _ => ("const", [])
      | .build n => ("build", [n]) | .split n => ("split", [n]) | .init i => ("init", [i])
      | .pick n => ("pick", [n]) | .not => ("not", []) | .feltAdd => ("sum", [])
      | .feltMul => ("product", []) | .withdraw => ("withdraw", []) | .refund => ("refund", [])
      | _ => ("known", [])
  Json.arr <| (p.libfuncs.map fun (lib, d) =>
    let (k, ns) := kind (spelled p lib >>= classify)
    Json.arr #[.num lib, .str d.generic, .str k, .arr (ns.map fun n : Nat => (n : Json)).toArray]).toArray

end HairyCairoChecker.Same
