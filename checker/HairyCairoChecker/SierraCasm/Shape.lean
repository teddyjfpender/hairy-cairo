import HairyCairoChecker.SierraCasm.Casm
import HairyCairoChecker.Registry
import HairyCairoSpec.Refine.Glue

/-! # Structural checks for uncertified statements

A partial certificate is still conditional on each of these statements. Before propagating its
references, check that the word stream can be a compiler body, its hints respect the effect
boundary, and statically known jumps and stack changes agree with the certificate. These are
necessary conditions, never a reason to count a statement as proved. See ADR 0012.
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- The syscall selector is stored before the request is written. At the hint pc, the original
system buffer is therefore relative to an allocation pointer one cell further along. -/
private def systemHint (ins : List RefExpr) (start : Nat) : Except String (Nat × String) := do
  let [_] :: system :: args := ins | throw "malformed syscall arguments"
  let some (c, offset) := system.asBuffer | throw "expected a system buffer"
  let base := renderCell (c.shift 1)
  let operand := if offset == 0 then s!"Deref({base})" else
    s!"BinOp(BinOpOperand \{ op: Add, a: {base}, b: Immediate(BigIntAsHex \{ value: {offset} }) })"
  pure (start + 4 + args.flatten.length, s!"Starknet(SystemCall \{ system: {operand} })")

/-- Only a system libfunc can enter the Starknet handler, a cheatcode can invoke the cheatcode
handler, and a trace instruction can emit an external trace. -/
private def checkEffects (generic : String) (ins : List RefExpr) (start : Nat)
    (hints : List (Nat × String)) : Except String Unit := do
  if generic.endsWith "_syscall" then
    unless hints == [← systemHint ins start] do throw "system call hint, address or pc mismatch"
  else if generic == "cheatcode" then
    unless hints.length == 1 && hints.all (·.2.startsWith "Starknet(Cheatcode {") do
      throw "expected exactly one cheatcode"
  else if generic == "trace" then
    unless hints.length == 1 && hints.all (·.2.startsWith "External(AddTrace {") do
      throw "expected exactly one trace"
  else
    unless hints.all (·.2.startsWith "Core(Core(") do throw "unexpected external hint"

/-- The image of the relevant instruction constructors is narrower than the VM encoding.
A Stone NOP with linear PC must be an explicit AP addition. BLAKE and QM31 use separate
fields in the word, so a missing assertion in Stone cannot be explained as either one. -/
private def possibleOp (g : String) (op : Instruction) : Bool :=
  match op.opcodeExtension with
  | .stone => op.opcode != .nop || op.pcUpdate != .regular || op.apUpdate == .add
  | .blake2s => g == "blake2s_compress" || g == "blake2s_compress_guarantees"
  | .blake2sFinalize => g == "blake2s_finalize" || g == "blake2s_finalize_guarantees"
  | .qm31 => (g.startsWith "qm31_" || g.startsWith "m31_") && op.opcode == .assertEq

/-- The return address of a call to the final RET anchors the pointer one word after it.
The two relocations independently name that same end, including any constant segments. -/
private def checkCostTable (c : Casm) (g : String) (start stop : Nat)
    (code : Array (Nat × Instruction)) : Except String Unit := do
  if g == "get_builtin_costs" || (["withdraw_gas", "get_unspent_gas", "redeposit_gas"].contains g &&
      code.any (·.2.opcode == .call)) then
    let k := (c.bytecode.size : Int) - start
    let add : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -1⟩ (.imm (k - 1))), true⟩
    unless start + 4 ≤ stop && c.slice start 4 == wordsOf [callInstr k, add] do
      throw s!"OBL-GLUE-INSTANCE: wrong builtin cost table relocation at pc {start}"

/-- Compare words and hint operands to an existing builder even where the producer
claims no refinement. In particular, gas reserve and subtraction share code but not results. -/
private def compareBody (c : Casm) (start stop : Nat) (impl : Impl)
    (ins : List RefExpr) (exits : List (Nat × Option Nat)) : Except String Unit := do
  let t := ((exits[1]?.map (·.1)).getD 0 : Int) - start
  let some body := impl.build t ins
    | throw s!"OBL-GLUE-INSTANCE: invalid input shape at pc {start}"
  unless c.slice start (stop - start) == wordsOf body.code do
    throw s!"OBL-GLUE-INSTANCE: inconsistent body at pc {start}"
  unless c.hintsIn start stop == (impl.hints ins).map (fun (o, h) => (start + o, h)) do
    throw s!"OBL-GLUE-HINT: inconsistent hints at pc {start}"

/-- The consecutive writes feeding a builtin are entirely determined by the inputs. -/
private def checkWrites (c : Casm) (start stop : Nat) (ins : List RefExpr)
    (count : Nat) : Except String Unit := do
  let ptr :: args := ins | throw "OBL-GLUE-INSTANCE: missing builtin"
  let some (base, k) := ptr.asBuffer | throw "OBL-GLUE-INSTANCE: invalid builtin"
  unless args.length == count && stop == start + count && (c.hintsIn start stop).isEmpty do
    throw s!"OBL-GLUE-INSTANCE: wrong builtin body at pc {start}"
  for (arg, i) in args.zipIdx do
    let some src := arg.asDeref | throw "OBL-GLUE-INSTANCE: expected a cell input"
    let write : Instr := ⟨.assertEq src (.doubleDeref base (k + i)), false⟩
    unless write.valid && c.slice (start + i) 1 == wordsOf [write] do
      throw s!"OBL-GLUE-INSTANCE: incorrect builtin write at pc {start + i}"

/-- The first addition with an immediate contributes the constant to the total price.
With no builtin charge the immediate instead appears in the gas subtraction. Both encode
an addition because subtraction is asserted backwards. Other charges remain conditional. -/
private def checkTotal (c : Casm) (code : Array (Nat × Instruction))
    (gas : Option Nat) : Except String Unit := do
  if let some amount := gas then
    let some (pc, _) := code.find? (fun (_, i) => i.res == .add && i.op1Addr == .imm)
      | throw "OBL-LF-COST: no constant in the builtin withdrawal"
    unless c.bytecode[pc + 1]? == some (amount : Int) do
      throw s!"OBL-LF-COST: inconsistent builtin withdrawal constant at pc {pc}"

/-- Check necessary instruction patterns. In the absence of gas metadata the constant in
a withdrawal is checked for internal consistency only. It cannot supply a proof premise. -/
private def checkTemplate (c : Casm) (g : String) (ins : List RefExpr) (start stop : Nat)
    (code : Array (Nat × Instruction)) (exits : List (Nat × Option Nat))
    (gas : Option Nat) : Except String Unit := do
  match g with
  | "withdraw_gas" =>
    if code.any (·.2.opcode == .call) then
      checkTotal c (code.extract 2 code.size) gas
    else
      let some amt := c.bytecode[start + 8]? | throw "OBL-GLUE-INSTANCE: short withdrawal"
      compareBody c start stop (.withdrawGas (gas.getD amt.toNat)) ins exits
  | "withdraw_gas_all" => checkTotal c code gas
  | "gas_reserve_create" => compareBody c start stop (.sub (2 ^ 128)) ins exits
  | "store_local" => compareBody c start stop .storeLocal ins exits
  | "pedersen" | "bitwise" | "u8_bitwise" | "u16_bitwise" | "u32_bitwise" | "u64_bitwise" =>
    checkWrites c start stop ins 2
  | "hades_permutation" => checkWrites c start stop ins 3
  | "class_hash_try_from_felt252" | "contract_address_try_from_felt252"
  | "storage_address_try_from_felt252" =>
    -- For a 251-bit address, the successful two-limb comparison ends by writing
    -- the upper-bound check into the third range-check cell.
    let some (base, k) := ins.head?.bind RefExpr.asBuffer
      | throw "OBL-GLUE-INSTANCE: invalid range-check buffer"
    let last : Instr := ⟨.assertEq ⟨.ap, -2⟩ (.doubleDeref (base.shift 5) (k + 2)), false⟩
    unless stop > start && last.valid && c.slice (stop - 1) 1 == wordsOf [last] do
      throw s!"OBL-GLUE-INSTANCE: missing upper bound check at pc {stop - 1}"
  | _ => pure ()

/-- AP can be unknown, for example after a call, a dynamic increment, or a join where
statically possible paths disagree. No stack equality is inferred across such a join. -/
private def advanceAp (op : Instruction) (ap : Option Nat) (imm : Option Int) : Option Nat := do
  let a ← ap
  match op.apUpdate with
  | .add2 => none
  | .regular => some a
  | .add1 => some (a + 1)
  | .add =>
    let k ← imm
    if op.res == .op1 && 0 ≤ k then some (a + k.toNat) else none

/-- A single forward pass checks direct targets and the AP at every statically known exit.
Dynamic jumps and calls are opaque. A backward edge is checked for instruction alignment
without assuming its target has the same AP on every trip. -/
private def checkEdges (c : Casm) (start stop : Nat) (code : Array (Nat × Instruction))
    (exits : List (Nat × Option Nat)) : Except String Unit := do
  if code.isEmpty || exits.isEmpty then return
  -- A local call opens a separate frame. Direct branches must stay in that frame
  -- until its return. Internal routines are laid out contiguously by the CASM builder.
  let mut roots : List Nat := []
  for (pc, op) in code do
    if op.opcode == .call && op.pcUpdate == .jumpRel && op.op1Addr == .imm then
      let dest := (pc : Int) + c.bytecode[pc + 1]!
      if start ≤ dest && dest < stop then
        unless code.any (·.1 == dest.toNat) do throw "OBL-GLUE-BRANCH: invalid internal call"
        roots := dest.toNat :: roots
  let frame (pc : Nat) := if pc < start || stop ≤ pc then start else
    roots.foldl (fun best r => if r ≤ pc then max best r else best) start
  let mut atPc : Array (Option (Option Nat)) := Array.replicate (stop - start) none
  atPc := atPc.set! 0 (some (some 0))
  for (pc, op) in code do
    let imm := if op.op1Addr == .imm then c.bytecode[pc + 1]? else none
    let ap := advanceAp op (atPc[pc - start]!.join) imm
    let mut targets : List Nat := []
    if op.pcUpdate == .regular || op.pcUpdate == .jnz || op.opcode == .call then
      targets := [pc + op.size]
    if op.opcode != .call && (op.pcUpdate == .jumpRel || op.pcUpdate == .jnz) then
      if let some offset := imm then
        let to := (pc : Int) + offset
        if to < 0 then throw s!"OBL-GLUE-BRANCH: jump before program at pc {pc}"
        targets := to.toNat :: targets
    for target in targets do
      unless frame pc == frame target do
        throw s!"OBL-GLUE-BRANCH: branch crosses a local call boundary at pc {pc}"
      if start ≤ target && target < stop then
        unless target == pc + op.size || code.any (·.1 == target) do
          throw s!"OBL-GLUE-BRANCH: pc {pc} jumps into an immediate at {target}"
        if target > pc then
          let seen := atPc[target - start]!
          let value := if seen.isNone || seen == some ap then ap else none
          atPc := atPc.set! (target - start) (some value)
      else
        unless exits.any (fun (t, d) => t == target && (d.isNone || ap.isNone || d == ap)) do
          throw s!"OBL-GLUE-BRANCH: pc {pc} exits to {target} with incompatible target or ap"

/-- Check an uncertified body against its derived inputs and declared exits. Decode instruction
boundaries from the actual words. No reliance on the producer's text, size or PC list. -/
def Casm.checkShape (c : Casm) (g : String) (ins : List RefExpr) (start stop : Nat)
    (exits : List (Nat × Option Nat)) (gas : Option Nat) : Except String Unit := do
  unless start ≤ stop && stop ≤ c.bytecode.size do throw "OBL-GLUE-INSTANCE: invalid body extent"
  let hints := c.hintsIn start stop
  match checkEffects g ins start hints with
  | .error e => throw s!"OBL-GLUE-HINT: {g} at pc {start}: {e}"
  | .ok _ => pure ()
  let mut code : Array (Nat × Instruction) := #[]
  let mut next := start
  for pc in [start:stop] do
    if pc != next then continue
    let w := c.bytecode[pc]!
    let some op := decode w.toNat | throw s!"OBL-GLUE-INSTANCE: invalid instruction at pc {pc}"
    unless 0 ≤ w && possibleOp g op do
      throw s!"OBL-GLUE-INSTANCE: invalid compiler opcode for {g} at pc {pc}"
    code := code.push (pc, op)
    next := pc + op.size
  unless next == stop do throw s!"OBL-GLUE-INSTANCE: truncated instruction before pc {stop}"
  for (pc, _) in hints do
    unless code.any (·.1 == pc) do throw s!"OBL-GLUE-HINT: hint on an immediate at pc {pc}"
  checkCostTable c g start stop code
  checkTemplate c g ins start stop code exits gas
  checkEdges c start stop code exits

end HairyCairoChecker.V1
