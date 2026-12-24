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

end HairyCairoChecker.Same
