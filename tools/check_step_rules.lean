import HairyCairoChecker.SierraCasm.AutomaticOutcome

/-! Controls for the general interval rules and for steps with free results.

Every rule is selected through the implementation that the registry derives from
the declaration. Expected branches and results are computed here on integers.
Each accepted declaration is then damaged: a missing or repeated type, another
name, another argument list or another implementation must have no rule. -/

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker HairyCairoChecker.V1

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"[OBL-AUTO-TYPE] {what}")

private def ctx : ImplCtx := { align := 0, outs := [], code := fun _ => [] }

private def arg (i : Nat) : Lean.Json :=
  .mkObj [("Type", .mkObj [("id", Lean.toJson i)])]

private def limbs (n : Nat) : List Nat :=
  (((List.range 9).map fun j => (n >>> (32*j)) % 2^32).reverse.dropWhile (· == 0)).reverse

private def value (n : Int) : Lean.Json :=
  .mkObj [("Value", .arr #[Lean.toJson n.sign, Lean.toJson (limbs n.natAbs)])]

private def user (id : List Nat) : Lean.Json := .mkObj [("UserType", .mkObj [("id", Lean.toJson id)])]

private def make (ts : List (Nat × Decl)) (fs : List (Nat × Decl) := []) (stmts : Array SStmt := #[])
    (funcs : List SFunc := []) : V1.Sierra :=
  { types := ts, libfuncs := fs, funcs, stmts,
    sizes := Sierra.typeSizes (ts.map fun (i, t) => ⟨i, t.generic, t.args.map typeArgOf⟩) }

private def bounded (lo hi : Int) : Decl := ⟨"BoundedInt", [value lo, value hi]⟩

private def felt (n : Int) : Felt := Felt.ofInt n

/-! ## Interval rules -/

private structure Row where
  decl : Decl
  -- Types from the statement, then the output types that the rule must find.
  types : List (Nat × Decl)
  samples : List (List Int × Nat × List Int)

private def u8 : Decl := ⟨"u8", []⟩
private def rc : Nat × Decl := (99, ⟨"RangeCheck", []⟩)

private def rows : List Row := [
  -- Endpoint tests at both ends, over ordinary and nonzero-free ranges.
  { decl := ⟨"bounded_int_trim_min", [arg 1]⟩, types := [(1, ⟨"u32", []⟩), (2, bounded 1 (2^32-1))]
    samples := [([0], 0, []), ([1], 1, [1]), ([2^32-1], 1, [2^32-1])] },
  { decl := ⟨"bounded_int_trim_max", [arg 1]⟩, types := [(1, ⟨"u64", []⟩), (2, bounded 0 (2^64-2))]
    samples := [([2^64-1], 0, []), ([0], 1, [0]), ([2^64-2], 1, [2^64-2])] },
  { decl := ⟨"bounded_int_trim_max", [arg 1]⟩, types := [(1, bounded (-5) 9), (2, bounded (-5) 8)]
    samples := [([9], 0, []), ([-5], 1, [-5]), ([0], 1, [0])] },
  -- Arithmetic, with the extreme results of every sign.
  { decl := ⟨"bounded_int_add", [arg 1, arg 2]⟩
    types := [(1, bounded (-3) 7), (2, u8), (3, bounded (-3) 262)]
    samples := [([-3, 0], 0, [-3]), ([7, 255], 0, [262])] },
  { decl := ⟨"bounded_int_sub", [arg 1, arg 2]⟩
    types := [(1, ⟨"u32", []⟩), (2, bounded 1 1), (3, bounded (-1) (2^32-2))]
    samples := [([0, 1], 0, [-1]), ([2^32-1, 1], 0, [2^32-2])] },
  { decl := ⟨"bounded_int_mul", [arg 1, arg 2]⟩
    types := [(1, bounded (-3) 7), (2, bounded (-2) 5), (3, bounded (-15) 35)]
    samples := [([-3, 5], 0, [-15]), ([7, 5], 0, [35]), ([-3, -2], 0, [6])] },
  -- A split at any boundary.
  { decl := ⟨"bounded_int_constrain", [arg 1, value 100]⟩
    types := [(1, u8), (2, bounded 0 99), (3, bounded 100 255), rc]
    samples := [([7, 99], 0, [8, 99]), ([7, 100], 1, [8, 100])] },
  -- Quotient and remainder ranges come from both operands.
  { decl := ⟨"bounded_int_div_rem", [arg 1, arg 2]⟩
    types := [(1, ⟨"u32", []⟩), (2, bounded 3 10), (3, ⟨"NonZero", [arg 2]⟩), (4, bounded 0 1431655765),
      (5, bounded 0 9), rc]
    samples := [([7, 2^32-1, 3], 0, [10, 1431655765, 0]), ([7, 29, 10], 0, [10, 2, 9])] },
  -- Casts between unsigned ranges and into a wider range.
  { decl := ⟨"downcast", [arg 1, arg 2]⟩, types := [(1, ⟨"u64", []⟩), (2, bounded 0 30), rc]
    samples := [([7, 30], 0, [8, 30]), ([7, 31], 1, [8])] },
  { decl := ⟨"downcast", [arg 1, arg 2]⟩, types := [(1, bounded 5 100), (2, bounded 5 30), rc]
    samples := [([7, 5], 0, [8, 5]), ([7, 30], 0, [8, 30]), ([7, 31], 1, [8])] },
  { decl := ⟨"downcast", [arg 1, arg 2]⟩, types := [(1, ⟨"felt252", []⟩), (2, bounded (-5) 9), rc]
    samples := [([7, -5], 0, [9, -5]), ([7, 9], 0, [9, 9]), ([7, 10], 1, [10]), ([7, -6], 1, [10])] },
  -- A divisor above the first limit uses four range checks.
  { decl := ⟨"bounded_int_div_rem", [arg 1, arg 2]⟩
    types := [(1, ⟨"u128", []⟩), (2, bounded (2^127) (2^128-1)), (3, ⟨"NonZero", [arg 2]⟩), (4, bounded 0 1),
      (5, bounded 0 (2^128-2)), rc]
    samples := [([7, 2^128-1, 2^127], 0, [11, 1, 2^127-1]), ([7, 0, 2^128-1], 0, [11, 0, 0])] },
  { decl := ⟨"upcast", [arg 1, arg 2]⟩, types := [(1, bounded (-3) 7), (2, ⟨"i8", []⟩)]
    samples := [([-3], 0, [-3]), ([7], 0, [7])] },
  { decl := ⟨"upcast", [arg 1, arg 2]⟩, types := [(1, bounded 1 200), (2, bounded 0 500)]
    samples := [([1], 0, [1]), ([200], 0, [200])] }]

private def rule? (ts : List (Nat × Decl)) (d : Decl) (op : Impl) : Option (Rule op.sem) :=
  Automatic.ruleFor (make ts) d op

private def interval (row : Row) : IO Nat := do
  let d := row.decl
  let tag := s!"{d.generic} {repr (d.args.map typeArg)}"
  let some op := (make row.types).implFor d ctx | throw (IO.userError s!"{tag}: no implementation")
  let some r := rule? row.types d op | throw (IO.userError s!"{tag}: no rule")
  require (r.inputs.all Ty.readable) s!"{tag}: unreadable input"
  for (xs, b, ys) in row.samples do
    let vs := xs.map fun x => [felt x]
    require (decide (Typed r.inputs vs)) s!"{tag}: refused operand {xs}"
    require (r.eval vs == (b, ys.map fun y => [felt y])) s!"{tag}: wrong result on {xs}"
    let some ts := r.outputs[b]? | throw (IO.userError s!"{tag}: missing branch")
    require (decide (Typed ts (r.eval vs).2)) s!"{tag}: result outside its declaration"
  let mut refused := 0
  for (id, t) in row.types do
    let without := row.types.filter (·.1 != id)
    require (rule? without d op).isNone s!"{tag}: accepted without type {id}"
    require (rule? ((id + 50, t) :: row.types) d op).isNone s!"{tag}: accepted a second name for type {id}"
    refused := refused + 2
    -- A declared range that is off by one at either end is another type.
    if let (some lo, some hi) := (t.args[0]? >>= valueArg, t.args[1]? >>= valueArg) then
      unless d.args.any (fun a => typeArg a == some id) do
        for u in [bounded (lo+1) hi, bounded (lo-1) hi, bounded lo (hi+1), bounded lo (hi-1)] do
          require (rule? ((id, u) :: without) d op).isNone s!"{tag}: accepted a different range at {id}"
          refused := refused + 1
  for bad in [Decl.mk (d.generic ++ "_other") d.args, ⟨d.generic, d.args ++ [arg 1]⟩, ⟨d.generic, []⟩] do
    require (rule? row.types bad op).isNone s!"{tag}: accepted a damaged declaration"
    refused := refused + 1
  return refused

/-- The parameter of the implementation is part of the rule. -/
private def parameters : IO Unit := do
  let ts := [(1, Decl.mk "u32" []), (2, bounded 1 (2^32-1)), (3, bounded 0 99), (4, bounded 100 (2^32-1)),
    (5, bounded 0 30), rc]
  for (d, good, bad) in [
      (Decl.mk "bounded_int_trim_min" [arg 1], Impl.trim 0, [Impl.trim 1, .trim (2^32-1), .trim PRIME]),
      (⟨"bounded_int_constrain", [arg 1, value 100]⟩, .constrainInt 100, [.constrainInt 99, .constrainInt 101]),
      (⟨"downcast", [arg 1, arg 5]⟩, .downcast (2^32) 31,
        [.downcast (2^32-1) 31, .downcast (2^32) 32, .positiveCast 1 (2^32) 31])] do
    require (rule? ts d good).isSome s!"{d.generic}: lost the correct parameter"
    for op in bad do require (rule? ts d op).isNone s!"{d.generic}: accepted another parameter"
  -- A cast that would lose the lower half of the source has no rule.
  let signed := [(1, Decl.mk "i32" []), (2, bounded 0 30), rc]
  require (rule? signed ⟨"downcast", [arg 1, arg 2]⟩ (.downcast (2^32) 31)).isNone "negative operand cast"
  -- An upcast into a narrower range is refused at either end.
  for t in [bounded (-2) 7, bounded (-3) 6, Decl.mk "u8" []] do
    require (rule? [(1, bounded (-3) 7), (2, t)] ⟨"upcast", [arg 1, arg 2]⟩ .passthrough).isNone
      "narrowing upcast"
  -- A divisor whose range contains zero needs its NonZero wrapper.
  let div := [(1, Decl.mk "u8" []), (2, bounded 0 9), (4, bounded 0 255), (5, bounded 0 8), rc]
  let d := Decl.mk "bounded_int_div_rem" [arg 1, arg 2]
  require (rule? (div ++ [(3, ⟨"NonZero", [arg 2]⟩)]) d (.boundedDiv 256 10)).isSome "missing wrapped divisor"
  require (rule? div d (.boundedDiv 256 10)).isNone "unwrapped divisor"
  for (n, m) in [(255, 10), (256, 9), (257, 10), (256, 11)] do
    require (rule? (div ++ [(3, ⟨"NonZero", [arg 2]⟩)]) d (.boundedDiv n m)).isNone "wrong division limit"
  let single := [(1, u8), (2, bounded 10 10), (3, ⟨"NonZero", [arg 2]⟩), (4, bounded 0 25), (5, bounded 0 9), rc]
  let compact := {make single with compactDivisions := true}
  require (Automatic.ruleFor compact d (.constantDiv 256 10)).isSome "constant divisor"
  require (rule? single d (.constantDiv 256 10)).isNone "constant divisor without its profile"
  for (n, m) in [(256, 9), (256, 11), (255, 10), (257, 10)] do
    require (Automatic.ruleFor compact d (.constantDiv n m)).isNone "wrong constant divisor"
  let plain := fun name op => (rule? [] ⟨name, []⟩ op).isSome
  require (plain "finalize_locals" (.finalizeLocals 3) && !plain "finalize" (.finalizeLocals 3)) "finalize_locals"
  require (plain "enable_ap_tracking" .passthrough && !plain "enable_tracking" .passthrough) "enable_ap_tracking"
  for (name, op) in [("finalize_locals", Impl.finalizeLocals 0), ("enable_ap_tracking", .passthrough)] do
    require (rule? [(1, u8)] ⟨name, [arg 1]⟩ op).isNone s!"{name} with an argument"

/-! ## Uninitialized locals -/

-- One function from a field element and a word to a pair of returns.
private def localTypes : List (Nat × Decl) := [(1, ⟨"felt252", []⟩), (2, ⟨"Uninitialized", [arg 1]⟩),
  (3, ⟨"u32", []⟩), (4, ⟨"Uninitialized", [arg 3]⟩), (5, ⟨"Array", [arg 1]⟩), (6, ⟨"Uninitialized", [arg 5]⟩)]

private def localLibs : List (Nat × Decl) := [(1, ⟨"alloc_local", [arg 1]⟩), (2, ⟨"finalize_locals", []⟩),
  (3, ⟨"store_local", [arg 1]⟩), (4, ⟨"drop", [arg 2]⟩), (5, ⟨"store_temp", [arg 1]⟩),
  (6, ⟨"store_local", [arg 3]⟩), (7, ⟨"store_temp", [arg 2]⟩), (8, ⟨"dup", [arg 2]⟩),
  (9, ⟨"felt252_add", []⟩), (10, ⟨"rename", [arg 2]⟩), (11, ⟨"felt252_is_zero", []⟩),
  (12, ⟨"branch_align", []⟩), (13, ⟨"drop", [arg 7]⟩), (14, ⟨"alloc_local", [arg 5]⟩), (15, ⟨"dup", [arg 1]⟩)]

private def step (f : Nat) (args outs : List Nat) : SStmt := .invoke f args [⟨none, outs⟩]

private def body (stmts : List SStmt) (rets : List Nat := [1]) : V1.Sierra × SFunc :=
  let f : SFunc := ⟨0, 0, [(0, 1)], rets⟩
  (make (localTypes ++ [(7, ⟨"NonZero", [arg 1]⟩)]) localLibs stmts.toArray [f], f)

private def runs (stmts : List SStmt) (rets : List Nat := [1]) (x : Nat := 5) : Except String (List Value) :=
  let (p, f) := body stmts rets
  Automatic.evaluate p {} f [[Felt.ofNat' x]]

private def refuses (what : String) (stmts : List SStmt) (reason : String) (rets : List Nat := [1]) : IO Unit := do
  let .error e := runs stmts rets | throw (IO.userError s!"accepted {what}")
  require ((e.splitOn reason).length == 2) s!"{what}: unexpected refusal {e}"

private def locals : IO Unit := do
  let store := [step 1 [] [1], step 2 [] [], step 3 [1, 0] [2], .ret [2]]
  require ((runs store).toOption == some [[5]]) "initialized local"
  -- One arm initializes the slot and the other drops it.
  let split := [step 1 [] [1], step 2 [] [], step 15 [0] [0, 3], .invoke 11 [3] [⟨none, []⟩, ⟨some 7, [2]⟩],
    step 12 [] [], step 3 [1, 0] [4], .ret [4], step 12 [] [], step 13 [2] [], step 4 [1] [], .ret [0]]
  for x in [0, 5] do require ((runs split (x := x)).toOption == some [[Felt.ofNat' x]]) "slot across a branch"
  refuses "a slot returned as a value" [step 1 [] [1], step 2 [] [], step 3 [1, 0] [2], step 1 [] [3], .ret [3]]
    "live"
  refuses "a slot with a return type" [step 1 [] [1], step 2 [] [], .ret [1]]
    "unsupported parameter or return type" [2]
  let begin := [step 1 [] [1], step 2 [] []]
  for (what, s) in [("a moved slot", step 7 [1] [2]), ("a renamed slot", step 10 [1] [2]),
      ("a duplicated slot", step 8 [1] [2, 3])] do
    refuses what (begin ++ [s, .ret [0]]) "no typing rule"
  refuses "arithmetic on a slot" (begin ++ [step 9 [1, 0] [2], .ret [2]]) "incorrect inputs"
  refuses "a slot of another type" (begin ++ [step 6 [1, 0] [2], .ret [2]]) "incorrect inputs"
  refuses "a slot of an array" [step 14 [] [1], step 2 [] [], .ret [0]] "no typing rule"
  refuses "a live slot" (begin ++ [.ret [0]]) "live"
  require ((runs (begin ++ [step 4 [1] [], .ret [0]])).toOption == some [[5]]) "dropped slot"
  -- The slot declaration itself: droppable, not storable and never a domain.
  let (p, _) := body store
  require (Automatic.properties p 2 == some [false, true, false, false] && (Automatic.domain p 2).isNone &&
    (Automatic.properties p 6).isNone) "slot properties"
  let twice := make (localTypes ++ [(8, ⟨"Uninitialized", [arg 1]⟩)]) localLibs
  require ((Automatic.slotType p 2).isSome && (Automatic.slotType twice 2).isNone) "repeated slot declaration"

/-! ## Inversion and free multiplication tokens -/

private def inverseTypes : List (Nat × Decl) := [(1, ⟨"u128", []⟩),
  (2, ⟨"Struct", [user [1436093362,3199161217,137809529,1090733744,1992983881,3635953396,3091818690,39726244],
    arg 1, arg 1]⟩),
  (3, ⟨"NonZero", [arg 2]⟩), (4, ⟨"U128MulGuarantee", []⟩), rc]

private def inversion : IO Unit := do
  let d := Decl.mk "u256_guarantee_inv_mod_n" []
  let p := make inverseTypes
  let some s := Automatic.inverseStep p d | throw (IO.userError "missing inversion")
  let k := 2^128
  let pair := fun (n : Nat) => [Felt.ofNat' (n % k), Felt.ofNat' (n / k)]
  let mut count := 0
  for n in [1, 2, 3, 9, 17, k, k+1, 2^255-19, k*k-1] do
    for a in [0, 1, 2, 3, 6, k-1, k, k*k-1] do
      let vs := [[(5 : Felt)], pair a, pair n]
      require (decide (Typed s.inputs vs)) "inversion operand"
      let (b, ys) := s.eval vs
      let some ts := s.outputs[b]? | throw (IO.userError "inversion branch")
      require (decide (Typed ts ys)) "untyped inversion result"
      if n > 1 && Nat.gcd a n == 1 then
        let some [lo, hi] := ys[1]? | throw (IO.userError "inverse limbs")
        let r := lo.val + k * hi.val
        require (b == 0 && ys.length == 10 && ys[0]? == some [14] && 0 < r && r < n && r * a % n == 1)
          s!"wrong inverse of {a} modulo {n}"
      else require (b == 1 && ys.length == 3 && ys[0]? == some [12]) s!"inverse of {a} modulo {n}"
      count := count + 1
  require (count == 72) "inversion samples"
  -- A token is never readable, so no ordinary rule can take one.
  require (s.outputs.all fun ts => ts.all fun t => t.readable || t == .product 4) "token type"
  require (!(Ty.product 4).readable) "readable token"
  for (id, _) in inverseTypes do
    require (Automatic.inverseStep (make (inverseTypes.filter (·.1 != id))) d).isNone s!"inversion without {id}"
  require (Automatic.inverseStep p ⟨"u256_guarantee_inv_mod_n", [arg 1]⟩).isNone "inversion with an argument"
  require (Automatic.ruleFor p d .inverse).isNone "deterministic rule for a free token"
  -- The verifier takes the token of this declaration and nothing else.
  let some v := Automatic.stepFor p ⟨"u128_mul_guarantee_verify", []⟩ .verifyMul | throw (IO.userError "verifier")
  require (v.inputs == [scalar .rc, .product 4]) "verifier operands"
  let unwrap := Decl.mk "unwrap_non_zero" [arg 2]
  let some r := Automatic.ruleFor p unwrap .passthrough | throw (IO.userError "unwrap")
  require (r.inputs == [.divisor256 3] && r.eval [[7, 9]] == (0, [[7, 9]])) "unwrapped limbs"
  let forged := inverseTypes.map fun (i, t) => if i == 2 then (i, {t with args := user [1] :: t.args.drop 1}) else (i, t)
  require ((Automatic.ruleFor (make forged) unwrap .passthrough).isNone &&
    (Automatic.inverseStep (make forged) d).isNone) "forged u256"

def main : IO Unit := do
  let mut refused := 0
  for row in rows do refused := refused + (← interval row)
  parameters
  locals
  inversion
  IO.println s!"checked {rows.length} interval rules, {refused} damaged declarations, locals and inversion"
