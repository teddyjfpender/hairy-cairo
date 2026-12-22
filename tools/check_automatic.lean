import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.LirSierra.Numeric

/-! Dynamic argument probes on the real programs compiled by check_automatic.py.
Entry selection is deliberately independent of the untrusted debug-name strings. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoChecker.V1

-- Exercise the independent LIR interval check even when Sierra.parse already
-- rejects the declaration. LIR retains its stricter field representative range.
open HairyCairoChecker.LirSierra in
private def lirLiterals : IO Unit := do
  let felt : Concrete := ⟨⟨"felt252", []⟩, .felt, true, true, true, false⟩
  let byte : Concrete := ⟨⟨"i8", []⟩, .bounded ⟨-128,127⟩, true, true, true, false⟩
  let t : Table := ⟨#[felt,byte], .ofList [(felt.op,0),(byte.op,1)], {}, #[]⟩
  let check := fun (actual : Except String Unit) (expected : String) => do
    let got := match actual with | .ok _ => "" | .error e => e
    unless got == expected do throw (IO.userError s!"unexpected LIR result {got}, expected {expected}")
  let div := fun k => checkNumeric t ⟨"felt252_div_const", [.val k]⟩ [0] [[0]]
  let p : Int := PRIME
  for k in [0,p,-p,2*p] do check (div k) "LIR: zero constant divisor"
  for k in [1-p,-1,1,p-1] do check (div k) ""
  check (div (p+5)) "LIR: out-of-range constant"
  for k in [-129,-128,127,128,p-128] do
    let result := if -128 ≤ k && k ≤ 127 then "" else "LIR: out-of-range constant"
    check (checkNumeric t ⟨"i8_const", [.val k]⟩ [] [[1]]) result
    let c : Concrete := ⟨⟨"Const",[.ty 1,.val k]⟩,.opaqueValue,false,false,false,false⟩
    check (verifyIntervals {t with types := t.types.push c}) result

private def expectAt (root name : String) (function : Option Nat) (inputs : List Value)
    (answer : Option (List Value)) : IO Unit := do
  let text ← IO.FS.readFile s!"{root}/{name}.sierra.json"
  let .ok p := Lean.Json.parse text >>= Sierra.parse
    | throw (IO.userError s!"could not parse {name}")
  let entry := match function with | none => p.funcs.getLast? | some i => p.funcs[i]?
  let some f := entry | throw (IO.userError s!"no entry for {name}")
  match Automatic.evaluate p {} f inputs, answer with
  | .ok actual, some wanted =>
    unless actual == wanted do
      throw (IO.userError s!"{name} {repr inputs}: {repr actual}, expected {repr wanted}")
  | .error why, none =>
    unless why.endsWith "arguments outside semantic domain" do
      throw (IO.userError s!"{name} failed for the wrong reason: {why}")
  | .ok actual, none =>
    throw (IO.userError s!"{name} admitted {repr inputs} and returned {repr actual}")
  | .error why, some _ => throw (IO.userError s!"{name} failed: {why}")

-- Exercise the evaluator directly. Only the full metered checker may establish
-- that a particular refund belongs to the artifact under review.
private def gasReads (root : String) : IO Unit := do
  let text ← IO.FS.readFile s!"{root}/gas_balance.sierra.json"
  let .ok p := Lean.Json.parse text >>= Sierra.parse | throw (IO.userError "bad gas balance fixture")
  let [f] := p.funcs | throw (IO.userError "expected one function")
  let run := fun (k : Nat) (g : Nat) =>
    Automatic.evaluate p {gas := [(1,k)]} f [[Felt.ofNat' g]]
  let largest : Nat := 2^128 - 2^64
  for g in [0, 2^40-300, 2^64-1] do
    for k in [0, 300, largest] do
      let .ok actual := run k g | throw (IO.userError s!"rejected in-range counter {g}, refund {k}")
      unless actual.map (·.map Fin.val) == [[g],[g,g+k]] do
        throw (IO.userError "gas observation changed the counter or the sum")
  for g in [2^64, 2^128-1, PRIME-1] do
    let .error e := run 0 g | throw (IO.userError "accepted a non-u64 gas counter")
    unless e.endsWith "arguments outside semantic domain" do throw (IO.userError e)
  for k in [largest + 1, 2^128, PRIME, PRIME+300] do
    -- Zero here still cannot validate a rule that is unsafe on the full domain.
    for g in [0, 2^64-1] do
      let .error e := run k g | throw (IO.userError "accepted a wrapping gas refund")
      unless e.startsWith "OBL-AUTO-TYPE: statement 1: no typing rule for get_unspent_gas" do
        throw (IO.userError e)
  let .error missing := Automatic.evaluate p {} f [[0]]
    | throw (IO.userError "invented a missing refund")
  unless missing.startsWith "OBL-AUTO-TYPE: statement 1:" do throw (IO.userError missing)
  let paid : Meta := { gas := [(1,300)], usages := [(1,[1,0,0,0,0,0,0])] }
  let .error e := Automatic.evaluate p paid f [[0]]
    | throw (IO.userError "priced refund treated as a constant refund")
  unless e.startsWith "OBL-AUTO-TYPE: statement 1: no typing rule for get_unspent_gas" do
    throw (IO.userError e)

-- Keep the declared operation independent of the selected implementation.
-- The noncommutative cases also detect reversed operands.
private def fieldOperations (p : Sierra) : IO Unit := do
  let two := Lean.Json.mkObj [("Value", .arr #[.num 1, .arr #[.num 2]])]
  let ops : List (String × Refine.CellOp × Felt) :=
    [("felt252_add", .add, 22), ("felt252_sub", .sub, 18), ("felt252_mul", .mul, 40),
     ("felt252_div", .div, 10)]
  let probe := fun d op xs (y : Option Felt) => do
    match Automatic.ruleFor p d op, y with
    | none, none => pure ()
    | some rule, some v =>
      unless rule.eval xs == (0, [[v]]) do throw (IO.userError s!"wrong field result for {d.generic}")
    | _, _ => throw (IO.userError s!"field name and rule disagree for {d.generic}")
  for (name, _, result) in ops do
    for (candidate, op, _) in ops do
      let target := if candidate == name then some result else none
      let impl := if op == .div then HairyCairoChecker.Impl.feltDiv else .feltBinOp op
      probe ⟨name, []⟩ impl [[20],[2]] target
      probe ⟨name, [two]⟩ impl [[20],[2]] none
      probe ⟨name ++ "_const", [two]⟩ (.feltOpConst op 2) [[20]] target
      probe ⟨name ++ "_const", [two]⟩ (.feltOpConst op 3) [[20]] none
    probe ⟨name, []⟩ (.feltBinOp .div) [[20],[2]] none

-- Pair every declaration with every implementation independently of the registry.
private def operationNames (root : String) : IO Unit := do
  let read := fun name => do
    IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{root}/{name}.sierra.json") >>= Sierra.parse)
  let p ← read "booleans"
  let mut rows : List (String × HairyCairoChecker.Impl) :=
    [("jump", .jump), ("branch_align", .branchAlign 0), ("revoke_ap_tracking", .revokeAp),
     ("bool_not_impl", .boolNot), ("bool_and_impl", .boolBinary .conj),
     ("bool_or_impl", .boolBinary .disj), ("bool_xor_impl", .boolBinary .xor)]
  for bits in [8,16,32,64,128] do
    let limit := 2^bits
    rows := (s!"u{bits}_overflowing_add", if bits == 128 then .u128Add else .smallAdd limit) ::
      (s!"u{bits}_overflowing_sub", .sub limit) ::
      (s!"u{bits}_safe_divmod", if bits == 128 then .uint128Divmod else .divmod limit) :: rows
    if bits < 128 then rows := (s!"u{bits}_wide_mul", .wideMul limit) :: rows
  for (name, op) in rows do
    for (other, _) in rows do
      unless (Automatic.ruleFor p ⟨other, []⟩ op).isSome == (other == name) do
        throw (IO.userError s!"{name} implementation paired incorrectly with {other}")
    unless (Automatic.ruleFor p ⟨name, [.null]⟩ op).isNone do
      throw (IO.userError s!"unexpected argument for {name}")
  unless (Automatic.ruleFor p ⟨"u128_overflowing_add", []⟩ (.smallAdd (2^128))).isNone &&
      (Automatic.ruleFor p ⟨"u128_safe_divmod", []⟩ (.divmod (2^128))).isNone do
    throw (IO.userError "used small arithmetic for a full-width word")
  for (name, expected, wrong) in [("literal", HairyCairoChecker.Impl.const 42, .const 43),
      ("aggregate", .constCells [1,2], .constCells [2,1])] do
    let q ← read name
    let some (_, d) := q.libfuncs.find? (·.2.generic == "const_as_immediate")
      | throw (IO.userError "missing const_as_immediate control")
    unless (Automatic.ruleFor q d expected).isSome && (Automatic.ruleFor q d wrong).isNone do
      throw (IO.userError s!"incorrect constant binding for {name}")

private def unaryWords (root : String) : IO Unit := do
  let .ok p := Lean.Json.parse (← IO.FS.readFile s!"{root}/root8.sierra.json") >>= Sierra.parse
    | throw (IO.userError "could not parse root8")
  fieldOperations p
  operationNames root
  -- Reject incompatible arguments even when the implementation is supplied
  -- directly. The parser only ever pairs real names with their own builder.
  let refuse (name : String) (op : HairyCairoChecker.Impl) : IO Unit := do
    if (Automatic.ruleFor p ⟨name, []⟩ op).isSome then
      throw (IO.userError s!"unexpected unary rule for {name}")
  refuse "u4_sqrt" .uintSqrt
  refuse "u256_sqrt" .uintSqrt
  refuse "i16_sqrt" .uintSqrt
  refuse "u8_try_from_felt252" (.narrowInterval 0 (2^16))
  refuse "u8_try_from_felt252" (.narrowInterval (2^7) (2^8))
  refuse "u128_try_from_felt252" (.narrowInterval 0 (2^128))
  refuse "u128_try_from_felt252" .uint128sFromFelt
  for suffix in ["", "_legacy"] do
    for b in [8, 16, 32, 64, 128] do
      let run := expectAt root s!"root{b}{suffix}" none
      let top := Felt.ofNat' (2^b - 1)
      let floor := Felt.ofNat' (2^(b / 2) - 1)
      run [[10], [0]] (some [[14], [0]])
      run [[10], [143]] (some [[14], [11]])
      run [[10], [144]] (some [[14], [12]])
      run [[10], [top]] (some [[14], [floor]])
      run [[10], [top + 1]] none
      run [[10], [Felt.ofInt (-1)]] none
      if b < 128 then
        let cast := expectAt root s!"cast{b}{suffix}" none
        for x in [0, 1, top] do cast [[10], [x]] (some [[12], [x]])
        for x in [top + 1, top + 2, Felt.ofInt (-1)] do cast [[10], [x]] (some [[13], [7]])
        cast [[10], []] none
    -- The u256 adapter returns low, high after consuming high, low from
    -- u128s_from_felt252. Distinct limbs detect a reversed ordering.
    let split := expectAt root ("limbs" ++ suffix) none
    let m := Felt.ofNat' (2^128)
    for x in [0, 1, m - 1] do split [[10], [x]] (some [[11], [x, 0]])
    split [[10], [m]] (some [[13], [0, 1]])
    split [[10], [m + 7]] (some [[13], [7, 1]])
    split [[10], [Felt.ofInt (-1)]] (some [[13], [0, Felt.ofNat' (2^123 + 17 * 2^64)]])
    split [[10], [0, 1]] none

-- Count the declarations actually refused by the executable domain decoder.
-- The predicate for a gas-only gap requires an ordinary one-cell GasBuiltin.
-- The program is never modified and no signature assumption is introduced.
-- `types` lists every refused declaration ID in order, parameters first, so a
-- reader can tell a refused parameter from a refused result of the same kind.
private def signatures (path : String) : IO Unit := do
  let .ok p := Lean.Json.parse (← IO.FS.readFile path) >>= Sierra.parse
    | throw (IO.userError s!"could not parse {path}")
  let mut failures : Array Lean.Json := #[]
  for f in p.funcs do
    let inputs := (f.params.map (·.2)).filter fun n => (Automatic.domain p n).isNone
    let bad := inputs ++ f.rets.filter fun n => (Automatic.resultDomain p n).isNone
    let accepted := (Automatic.inputDomains p f).isSome && (Automatic.outputDomains p f).isSome
    unless accepted == bad.isEmpty do throw (IO.userError s!"signature mismatch {path}")
    if !bad.isEmpty then
      let gasOnly := bad.all fun n => plainType p n "GasBuiltin" && p.typeSize n == some 1
      let names := bad.map fun n => ((p.types.lookup n).map (·.generic)).getD "<missing>"
      failures := failures.push (Lean.Json.mkObj [("entry", Lean.toJson f.entry),
        ("gas_only", Lean.toJson gasOnly), ("domains", Lean.toJson names.eraseDups),
        ("types", Lean.toJson bad)])
  IO.println (Lean.Json.mkObj [("path", .str path), ("functions", Lean.toJson p.funcs.length),
    ("refusals", .arr failures)]).compress

-- Probe the traversal allowance separately from the backend. The first function
-- returns immediately. Each later entry calls its predecessor twice, then
-- returns, so the twelfth entry has 4,095 leaves. Two more callers add one each.
private def pathBudget (root : String) : IO Unit := do
  let text ← IO.FS.readFile s!"{root}/literal.sierra.json"
  let .ok base := Lean.Json.parse text >>= Sierra.parse | throw (IO.userError "bad path fixture")
  let mut p := { base with libfuncs := [], stmts := #[], funcs := [] }
  for i in [:14] do
    let f : SFunc := ⟨i, p.stmts.size, [], []⟩
    let user := Lean.Json.mkObj [("UserFunc", Lean.Json.mkObj [("id", Lean.toJson i)])]
    let d : Decl := ⟨"function_call", [user]⟩
    let call := SStmt.invoke (i-1) [] [⟨none, []⟩]
    let calls := if i == 0 then #[] else if i < 12 then #[call, call] else #[call]
    p := { p with funcs := f :: p.funcs, libfuncs := (i, d) :: p.libfuncs,
                  stmts := (p.stmts ++ calls).push (.ret []) }
    if i == 12 then
      let .ok [] := Automatic.evaluateClosed p {} f | throw (IO.userError "refused 4096 return leaves")
    if i == 13 then
      let .error e := Automatic.evaluateClosed p {} f | throw (IO.userError "accepted 4097 return leaves")
      unless e.endsWith "branch or call budget exhausted" do throw (IO.userError e)

-- A callee is analysed at its declared domains, so a call back into an entry
-- that is still being inlined repeats an identical subproblem. Both direct and
-- mutual recursion get the distinct refusal; a repeated non-recursive callee
-- (the path-budget fixture) is unaffected.
private def recursion (root : String) : IO Unit := do
  let text ← IO.FS.readFile s!"{root}/literal.sierra.json"
  let .ok base := Lean.Json.parse text >>= Sierra.parse | throw (IO.userError "bad recursion fixture")
  let call := fun (target : Nat) =>
    (Lean.Json.mkObj [("UserFunc", Lean.Json.mkObj [("id", Lean.toJson target)])])
  let make := fun (targets : List Nat) =>
    let ids := List.range targets.length
    let funcs := ids.map fun i => (⟨i, 2 * i, [], []⟩ : SFunc)
    let libfuncs := (ids.zip targets).map fun (i, t) => (i, (⟨"function_call", [call t]⟩ : Decl))
    let stmts := ids.foldl (fun acc i =>
      (acc.push (SStmt.invoke i [] [⟨none, []⟩])).push (.ret [])) #[]
    { base with libfuncs, stmts, funcs }
  for (targets, f) in [([0], 0), ([1, 0], 0), ([1, 0], 1)] do
    let p := make targets
    let some g := p.funcs.find? (·.id == f) | throw (IO.userError "missing recursion entry")
    let .error e := Automatic.evaluateClosed p {} g | throw (IO.userError "accepted a recursive call")
    unless e.endsWith "recursive call: needs gas measure" do throw (IO.userError e)

-- A function that calls itself is typed only through the gas fixpoint: each
-- recursive call must follow a successful withdraw_gas whose amount, less any
-- redeposit, leaves positive slack. The program is built directly, so no
-- compiled panic path (which allocates) is involved.
private def gasRecursion : IO Unit := do
  let types : List (Nat × Decl) := [(0, ⟨"RangeCheck", []⟩), (1, ⟨"GasBuiltin", []⟩)]
  let ty := fun (n : Nat) => Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]
  let user := Lean.Json.mkObj [("UserFunc", Lean.Json.mkObj [("id", Lean.toJson (0 : Nat))])]
  let libfuncs : List (Nat × Decl) := [(0, ⟨"withdraw_gas", []⟩), (1, ⟨"function_call", [user]⟩),
    (2, ⟨"redeposit_gas", []⟩), (3, ⟨"store_temp", [ty 1]⟩)]
  let f : SFunc := ⟨0, 0, [(0, 0), (1, 1)], [0, 1]⟩
  let sizes := typeSizes (types.map fun (id, d) => ⟨id, d.generic, []⟩)
  let make := fun (stmts : Array SStmt) =>
    ({ types := types, libfuncs := libfuncs, stmts := stmts, funcs := [f], sizes := sizes } : Sierra)
  let withdraw := fun (fail : Nat) =>
    SStmt.invoke 0 [0, 1] [⟨none, [2, 3]⟩, ⟨some fail, [4, 5]⟩]
  let plain := make #[withdraw 3, .invoke 1 [2, 3] [⟨none, [6, 7]⟩], .ret [6, 7], .ret [4, 5]]
  let refunded := make #[withdraw 5, .invoke 2 [3] [⟨none, [8]⟩], .invoke 3 [8] [⟨none, [9]⟩],
    .invoke 1 [2, 9] [⟨none, [6, 7]⟩], .ret [6, 7], .ret [4, 5]]
  let expect := fun (p : Sierra) (md : Meta) (g : Nat) (rc out : Nat) => do
    let .ok vs := Automatic.evaluate p md f [[10], [Felt.ofNat' g]]
      | throw (IO.userError s!"refused metered recursion at gas {g}")
    unless vs.map (·.map Fin.val) == [[rc], [out]] do
      throw (IO.userError s!"wrong recursive result at gas {g}: {vs.map (·.map Fin.val)}")
  let refuse := fun (p : Sierra) (md : Meta) (reason : String) => do
    let .error e := Automatic.evaluate p md f [[10], [3]]
      | throw (IO.userError s!"accepted unmeasured recursion ({reason})")
    unless e.endsWith reason do throw (IO.userError e)
  -- k = 1: g successful withdrawals, then one failure; each moves the pointer.
  for g in [0, 1, 7] do expect plain {gas := [(0, 1)]} g (11 + g) 0
  expect plain {gas := [(0, 3)]} 7 13 1
  -- Each round withdraws 5 and refunds 4, so the counter falls by one.
  expect refunded {gas := [(0, 5), (1, 4)]} 9 16 4
  -- The largest admitted counter, with an amount that keeps the unfolding short.
  expect plain {gas := [(0, 2^62)]} (2^64 - 1) 14 (2^62 - 1)
  -- No slack: a free withdrawal, or a refund of the whole amount, is refused.
  refuse plain {gas := [(0, 0)]} "recursive call: needs gas measure"
  refuse refunded {gas := [(0, 5), (1, 5)]} "recursive call: needs gas measure"
  -- A refund larger than the slack would leave the gas domain.
  refuse refunded {gas := [(0, 5), (1, 6)]} "no typing rule for redeposit_gas or its arguments"
  -- The gas domain is still enforced on entry.
  let .error e := Automatic.evaluate plain {gas := [(0, 1)]} f [[10], [Felt.ofNat' (2^64)]]
    | throw (IO.userError "accepted a non-u64 gas counter")
  unless e.endsWith "arguments outside semantic domain" do throw (IO.userError e)

def main : List String → IO Unit
  | "--signatures" :: paths => paths.forM signatures
  | [root] => do
    lirLiterals
    gasReads root
    pathBudget root
    recursion root
    gasRecursion
    unaryWords root
    let run := fun name => expectAt root name none
    run "linear_gas" [[7,9,4]] (some [[4,7,9]])
    run "linear_gas" [[7,Felt.ofNat' (2^64),4]] none
    run "aggregate" [] (some [[1,2]])
    let m := Felt.ofNat' (2 ^ 128 - 1)
    run "field" [[5], [6]] (some [[30]])
    run "field" [[5, 6]] none
    run "field" [[5], [], [6]] none
    run "call" [[3], [4]] (some [[25]])
    run "branch" [[0]] (some [[7]])
    run "branch" [[27]] (some [[28]])
    run "boolean" [[0]] (some [[42]])
    run "boolean" [[1]] (some [[7]])
    run "boolean" [[2]] none
    run "as_field" [[0]] (some [[0]])
    run "as_field" [[1]] (some [[1]])
    run "as_field" [[2]] none
    run "negate" [[0]] (some [[1]])
    run "negate" [[1]] (some [[0]])
    run "negate" [[2]] none
    run "not_equals" [[9], [9]] (some [[0]])
    run "not_equals" [[9], [10]] (some [[1]])
    run "booleans" [[0], [0]] (some [[0, 0, 0]])
    run "booleans" [[0], [1]] (some [[0, 1, 1]])
    run "booleans" [[1], [0]] (some [[0, 1, 1]])
    run "booleans" [[1], [1]] (some [[1, 1, 0]])
    run "booleans" [[2], [0]] none
    run "legacy" [[1]] (some [[7]])
    run "pair" [[255], [0]] (some [[255, 0]])
    run "pair" [[0], [256]] none
    run "unsigned" [[42], [255], [1]] (some [[43], [0]])
    run "unsigned" [[42], [100], [155]] (some [[43], [255]])
    run "unsigned" [[42], [256], [0]] none
    run "unsigned" [[42], [0], [256]] none
    run "unsigned" [[], [0], [0]] none
    run "subtract" [[99], [1], [1]] (some [[100], [0]])
    run "subtract" [[99], [0], [1]] (some [[100], [Felt.ofNat' (2 ^ 32 - 1)]])
    run "large" [[77], [m], [1]] (some [[78], [0]])
    run "large" [[77], [m + 1], [0]] none
    run "wide" [[255], [255]] (some [[65025]])
    run "zero" [[0]] (some [[5]])
    run "zero" [[1]] (some [[9]])
    run "zero" [[256]] none
    run "tofield" [[255]] (some [[255]])
    run "tofield" [[256]] none
    run "divide" [[80], [254]] (some [[83], [84]])
    run "divide128" [[80], [254]] (some [[84], [2]])
    run "parameter" [[80], [254], [3]] (some [[83], [84]])
    run "parameter" [[80], [254], [0]] none
    run "parameter" [[80], [254], [256]] none
    run "literal" [] (some [[42]])
    run "literal" [[]] none
    run "literal_signed" [] (some [[Felt.ofInt (-128)]])
    for b in [8,16,32,64,128] do
      let edge : Int := 2 ^ (b-1)
      for k in [-edge,-1,0,edge-1] do
        let x := Felt.ofInt k
        run s!"signed_i{b}" [[x]] (some [[x,x]])
      for k in [-edge-1,edge,2^128] do
        run s!"signed_i{b}" [[Felt.ofInt k]] none
    run "field_div" [[1],[2]] (some [[Felt.ofNat' ((PRIME+1)/2)]])
    run "field_div" [[1],[0]] none
    run "field_div" [[6],[Felt.ofInt (-2)]] (some [[Felt.ofInt (-3)]])
    for name in ["nonzero","equivalent_nonzero"] do
      run name [[30]] (some [[6]])
    let positive := Felt.ofNat' (255 + 65535 + 4000000000 + 18000000000000000000 + 2 ^ 128 - 1)
    let negative := Felt.ofInt (-128 + 32767 - 2147483648 - 5 - 2 ^ 127)
    -- -(12345 + 7 + 3) * 1000003 / 5
    for name in ["int_consts", "int_consts_legacy", "stock-int_consts-2.19.6", "equivalent_div"] do
      run name [] (some [[positive, negative, Felt.ofInt (-2471007413)]])
    run "stock-legacy_constants-2.19.6" [] (some [[Felt.ofInt (-11),2309737967]])
    run "stock-conversions-2.19.6" [[0]] (some [[3],[12827635657]])
    let bytes := Felt.ofNat' (2^248)
    run "bytes31_literal" [] (some [[bytes - 1]])
    run "bytes31" [[bytes - 1]] (some [[bytes - 1]])
    run "bytes31" [[bytes]] none
    let convert := expectAt root "stock-conversions-2.19.6" (some 0)
    for width in [8,32,64,128] do
      for x in [2^width - 1,2^width] do
        let v := Felt.ofNat' x
        let branch := fun bits => if x < 2 ^ bits then [0,v] else [1,0]
        let expected := [[10],branch 8 ++ branch 32 ++ branch 64 ++ [v]]
        convert [[7],[v]] (if x < 2^128 then some expected else none)
    let limit := Felt.ofNat' (2^251)
    for name in ["ClassHash", "ContractAddress"] do
      run (name ++ "_literal") [] (some [[limit - 1]])
      run name [[0]] (some [[0]])
      run name [[limit - 1]] (some [[limit - 1]])
      run name [[limit]] none
      run name [[Felt.ofInt (-1)]] none
    for name in ["sn_addresses", "sn_addresses_legacy", "stock-sn_addresses-2.19.6"] do
      run name [[10]] (some [[25], [7720]])
      for (index, fallback) in [(0,(1 : Felt)),(1,2)] do
        let cast := expectAt root name (some index)
        for x in [0,1,limit-1] do cast [[5],[x]] (some [[8],[x]])
        for x in [limit,limit+1,Felt.ofInt (-1)] do cast [[5],[x]] (some [[8],[fallback]])
    IO.println "Automatic Sierra evaluation passed on typed arguments and rejected malformed inputs."
  | _ => throw (IO.userError "expected the check_automatic.py fixture directory")
