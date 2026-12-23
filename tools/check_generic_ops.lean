import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.Source.Construct

/-! Held-out test for receipt-free layout families.

Withhold the typed Option-like enumeration rule and the dispatch family:
every Option-like `enum_match_v2` declaration in the fixtures becomes
uncovered. Restore only the generic dispatch family: each one is covered
again with the identical rules version. Mutated declaration tables must
then be refused by the generic path alone. The production classifier is
the empty withholding (`Coverage.classify_eq`, checked here on every row).
The same is done for the trim, withdrawal, array read and box families;
the width-generic families must also derive a different layout, or none,
when the element's declared width changes. The families built from an
operation's own relation are withheld one by one.
-/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.Math

section Template
open HairyCairoSpec.Casm HairyCairoChecker.Source

/-- The family template expands and closes a decoded step with `hc_side`. -/
private def push : Instr := ⟨.assertEq ⟨.ap,0⟩ (.deref ⟨.fp,-3⟩),true⟩

private def image : Memory := fun i => some (if i < 2 then Felt.ofInt ((0 :: wordsOf [push])[i]?.getD 0) else 7)

private abbrev inside (s : Registers) : Prop := 1 ≤ s.pc ∧ s.pc < 2

example : RunS image inside 1 ⟨1,9,9⟩ ⟨2,10,9⟩ := by derive_family [push]

example (n : Nat) (block : List Instr) :
    (Construct.repeat (n+1) block).length = block.length + n * block.length := by
  rw [Construct.repeat_length,Nat.succ_mul]; hc_side

end Template

private def fail (s : String) : IO.Error := IO.userError s!"[OBL-LF-REFINE] generic operations: {s}"

private def require (label : String) (ok : Bool) : IO Unit := unless ok do throw (fail label)

/-- Two-arm modern matches do not read the program words. -/
private def ctx : V1.ImplCtx := {align := 0, outs := [], code := fun _ => []}

private def load (folder fixture : String) : IO V1.Sierra := do
  let raw ← IO.FS.readFile (folder ++ "/" ++ fixture ++ "/program.sierra.json")
  IO.ofExcept (V1.Sierra.parse (← IO.ofExcept (Lean.Json.parse raw)))

private def rule (w : Layout.Withhold) (p : V1.Sierra) (d : V1.Decl) : Option String :=
  (Coverage.classifyWith w p d ctx).map Subtype.val

private def heldOut : Layout.Withhold := {rules := ["enumeration","dispatch"]}
private def generic : Layout.Withhold := {rules := ["enumeration"]}

/-- Claim one more cell for the operand type than its variants need. -/
private def widen (p : V1.Sierra) (id : Nat) : V1.Sierra :=
  {p with sizes := p.sizes.map fun (n,s) => (n, if n == id then {s with size := s.size + 1} else s)}

private def mutations (p : V1.Sierra) (d : V1.Decl) : IO Unit := do
  let some id := d.args.head?.bind V1.typeArg | throw (fail "missing operand type")
  let some t := p.types.lookup id | throw (fail "missing operand declaration")
  for (why,q) in [("empty size table",{p with sizes := []}),
      ("empty permission table",{p with declared := []}),
      ("duplicated type key",{p with types := (id,t) :: p.types}),
      ("widened enum in the size table",widen p id)] do
    require s!"generic dispatch accepted {why}" (rule generic q d).isNone
  require "generic dispatch accepted a legacy spelling" (rule generic p {d with generic := "enum_match"}).isNone

private def fixture (folder name : String) : IO Nat := do
  let p ← load folder name
  let mut restored := 0
  for (_,d) in p.libfuncs do
    unless d.generic == "enum_match_v2" do continue
    let base := rule {} p d
    require s!"{name}: classify differs from the empty withholding"
      (base == (Coverage.classify p d ctx).map Subtype.val)
    -- Option-like: the typed enumeration rule covers it in production.
    unless (Enumeration.resolve p d ctx).isSome do continue
    require s!"{name}: typed row lost its version" (base == some HairyCairoSpec.Math.Enumeration.version)
    require s!"{name}: withholding dispatch alone changed a typed row" (rule {rules := ["dispatch"]} p d == base)
    require s!"{name}: held-out row still covered" (rule heldOut p d).isNone
    require s!"{name}: generic dispatch did not restore the row under its own version"
      (rule generic p d == some Dispatch.version && some Dispatch.version != base)
    require s!"{name}: dispatch family did not resolve"
      (Layout.resolve Dispatch.family p d ctx).isSome
    mutations p d
    restored := restored + 1
  return restored

/-- Withhold the interval trim family: every trim declaration becomes
uncovered, and restoring the generic family alone covers it again with
the same version. A corrupted type table or name is refused. -/
private def trims (folder name : String) : IO Nat := do
  let p ← load folder name
  let mut restored := 0
  for (_,d) in p.libfuncs do
    unless d.generic == "bounded_int_trim_max" || d.generic == "bounded_int_trim_min" do continue
    let base := rule {} p d
    require s!"{name}: trim not covered by the family version" (base == some Trim.version)
    require s!"{name}: classify differs from the empty withholding"
      (base == (Coverage.classify p d ctx).map Subtype.val)
    require s!"{name}: withheld trim still covered" (rule {rules := ["trim"]} p d).isNone
    require s!"{name}: trim family did not resolve" (Layout.resolve Trim.family p d ctx).isSome
    require s!"{name}: trim accepted an empty type table" (rule {} {p with types := []} d).isNone
    require s!"{name}: trim accepted a wrong name"
      (Layout.resolve Trim.family p {d with generic := "bounded_int_constrain"} ctx).isNone
    restored := restored + 1
  return restored

/-- Constant withdrawal needs the metadata charge and no token counts. -/
private def withdrawals (folder name : String) : IO Nat := do
  let p ← load folder name
  let mut restored := 0
  for (_,d) in p.libfuncs do
    unless d.generic == "withdraw_gas" do continue
    let charged : V1.ImplCtx := {ctx with gas := some 2470}
    require s!"{name}: withdrawal without metadata covered" (rule {} p d).isNone
    require s!"{name}: withdrawal not covered"
      ((Coverage.classifyWith {} p d charged).map Subtype.val == some Withdraw.version)
    require s!"{name}: withheld withdrawal still covered"
      ((Coverage.classifyWith {rules := ["withdraw"]} p d charged).map Subtype.val).isNone
    require s!"{name}: priced withdrawal covered"
      ((Coverage.classifyWith {} p d {charged with tokens := [1,0,0,0,0,0,0]}).map Subtype.val).isNone
    restored := restored + 1
  return restored

/-- Withhold a width-generic family: each of its declarations becomes
uncovered and the family alone restores the identical version. An empty
size table, a changed element width or a wrong name is refused. -/
private def widths (folder name key version : String) (F : Layout.Family) : IO Nat := do
  let p ← load folder name
  let mut restored := 0
  for (_,d) in p.libfuncs do
    unless F.names.contains d.generic do continue
    let base := rule {} p d
    require s!"{name}: {d.generic} classify differs from the empty withholding"
      (base == (Coverage.classify p d ctx).map Subtype.val)
    -- Rules ahead of the family keep their rows; count only family rows.
    unless base == some version do continue
    require s!"{name}: withheld {d.generic} still covered" (rule {rules := [key]} p d).isNone
    require s!"{name}: {d.generic} family did not resolve" (Layout.resolve F p d ctx).isSome
    require s!"{name}: {d.generic} accepted an empty size table"
      (Layout.resolve F {p with sizes := []} d ctx).isNone
    require s!"{name}: {d.generic} accepted a wrong name"
      (Layout.resolve F p {d with generic := "array_snapshot_pop_back"} ctx).isNone
    let some id := d.args.head?.bind V1.typeArg | throw (fail "missing element type")
    let l := (Layout.resolve F p d ctx).map (fun x => F.Admits p d ctx x.val)
    require s!"{name}: {d.generic} admission not decided" l.isSome
    let wide := {p with sizes := p.sizes.map fun (n,s) => (n, if n == id then {s with size := s.size + 1} else s)}
    require s!"{name}: {d.generic} resolved the old layout after widening"
      ((Layout.resolve F wide d ctx).all fun x => (Layout.resolve F p d ctx).all fun y =>
        @decide (x.val = y.val) (F.deq _ _) = false)
    restored := restored + 1
  return restored

/-- The families built from an operation's own relation, by withholding key. -/
private def relational : List (String × String × Layout.Family) := [
  ("arraySpan",ArraySpan.version,ArraySpan.family), ("interval",Interval.version,Interval.family),
  ("division",Division.version,Division.family), ("wordPair",WordPair.version,WordPair.family),
  ("curvePoint",CurvePoint.version,CurvePoint.family), ("token",Token.version,Token.family),
  ("storageKey",StorageKey.version,StorageKey.family), ("reserve",Reserve.version,Reserve.family),
  ("snapshotMatch",SnapshotMatch.version,SnapshotMatch.family),
  ("builtinRecord",BuiltinRecord.version,BuiltinRecord.family),
  ("dictAccess",DictAccess.version,DictAccess.family), ("boxedMatch",BoxedMatch.version,BoxedMatch.family),
  ("accumulator",Accumulator.version,Accumulator.family),
  ("circuitData",CircuitData.version,CircuitData.family),
  ("coefficients",Coefficients.version,Coefficients.family),
  ("hostRequest",HostRequest.version,HostRequest.family),
  ("wideDivision",WideDivision.version,WideDivision.family),
  ("blakeRound",BlakeRound.version,BlakeRound.family),
  ("byteOrder",ByteOrder.version,ByteOrder.family),
  ("pricedGas",PricedGas.version,PricedGas.family),
  ("programPointer",ProgramPointer.version,ProgramPointer.family),
  ("syscallRecord",SyscallRecord.version,SyscallRecord.family),
  ("circuitRun",CircuitRun.version,CircuitRun.family),
  ("curveRoot",CurveRoot.version,CurveRoot.family),
  ("modularInverse",ModularInverse.version,ModularInverse.family),
  ("dictSquash",DictSquash.version,DictSquash.family),
  ("hostReply",HostReply.version,HostReply.family),
  ("unwrap",Unwrap.version,Unwrap.family)]

/-- Withhold each relational family on its own: its declarations become
uncovered and the family alone restores the identical version. A name no
family knows and an extra argument are refused by the family. Under the name
of another family's operation the declaration never keeps this version. -/
private def relations (folder name : String) : IO Nat := do
  let p ← load folder name
  let mut restored := 0
  for (_,d) in p.libfuncs do
    for (key,version,F) in relational do
      unless F.names.contains d.generic do continue
      require s!"{name}: {d.generic} classify differs from the empty withholding"
        (rule {} p d == (Coverage.classify p d ctx).map Subtype.val)
      unless rule {} p d == some version do continue
      require s!"{name}: withheld {d.generic} still covered" (rule {rules := [key]} p d).isNone
      require s!"{name}: {d.generic} family did not resolve" (Layout.resolve F p d ctx).isSome
      require s!"{name}: {d.generic} accepted a wrong name"
        (Layout.resolve F p {d with generic := d.generic ++ "_"} ctx).isNone
      require s!"{name}: {d.generic} accepted an extra argument"
        (Layout.resolve F p {d with args := d.args ++ [Lean.Json.mkObj []]} ctx).isNone
      for (_,_,G) in relational do
        for other in G.names do
          unless F.names.contains other do
            require s!"{name}: {d.generic} kept its rules as {other}"
              (rule {} p {d with generic := other} != some version)
      restored := restored + 1
  return restored

def main (args : List String) : IO Unit := do
  let folder := args.headD "../build/targets/2.22.0/corpus"
  let mut total := 0
  for name in ["struct_option","tuple_struct"] do
    let n ← fixture folder name
    require s!"{name}: no Option-like enum_match_v2 declaration" (n > 0)
    IO.println s!"held-out {name}: {n} Option-like enum_match_v2 declarations withheld and restored"
    total := total + n
  IO.println s!"held-out dispatch restored {total} declarations with its own receipt-free version"
  let mut trimmed := 0
  for name in ["small_checks","mutual_recursion"] do
    let n ← trims folder name
    require s!"{name}: no trim declaration" (n > 0)
    trimmed := trimmed + n
  IO.println s!"held-out trim family restored {trimmed} declarations"
  let n ← withdrawals folder "loop_sum"
  require "loop_sum: no withdraw_gas declaration" (n > 0)
  IO.println s!"held-out withdrawal family restored {n} declarations"
  let mut reads := 0
  let mut boxes := 0
  for name in ["array_ops","byte_array","struct_option"] do
    reads := reads + (← widths folder name "arrayRead" ArrayRead.version ArrayRead.family)
    boxes := boxes + (← widths folder name "box" Box.version Box.family)
  require "no array read declaration" (reads > 0)
  require "no box declaration" (boxes > 0)
  IO.println s!"held-out array read family restored {reads} declarations"
  IO.println s!"held-out box family restored {boxes} declarations"
  let mut related := 0
  for name in ["account_multisig", "blake_blocks", "blake_guarantees", "boxed_enum_gas",
      "boxes_spans", "circuit_failure", "debug_branch", "ec_ops",
      "ec_points", "gas_with_builtins", "integer_sqrt", "keccak_u256",
      "multicall_calldata", "nullable_box", "panic_message", "qm31_ops",
      "range_iterator", "sha512_block", "sn_storage", "u256_checked_math",
      "u256_inv_mod", "u8_math", "uint_narrow"] do
    related := related + (← relations folder name)
  require "no relational declaration" (related > 0)
  IO.println s!"held-out relational families restored {related} declarations"
