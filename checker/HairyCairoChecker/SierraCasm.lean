import Lean.Data.Json
import HairyCairoChecker.Registry
import HairyCairoChecker.Check
import HairyCairoSpec.Refine.Glue

/-! # `hc-cert/sierra-casm/v1`

Checks a Sierra→CASM certificate against the Sierra program (`VersionedProgram` JSON as
`cairo-lang 2.19.6` writes it) and the CASM program (`bytecode` and per-instruction `hints`).
The format and the obligations are in `docs/spec/04-certificates.md` §4.2–§4.4.

The checker re-derives everything it can:

* the implementation of each statement, from the Sierra libfunc declaration (generic id,
  generic arguments, type sizes); the certificate's `impl` must agree;
* the input references, by propagating the variable environment from the function entries
  (parameters at `[fp - k]`) through every statement (OBL-GLUE-REFS): consumed variables leave,
  results enter with the output references of the implementation, `ap`-based references are
  shifted by known `ap` changes and dropped by unknown ones, and join points must agree;
* the code, by running the proved builder of `HairyCairoChecker.Registry` and comparing words
  (OBL-GLUE-INSTANCE); jump targets come from the layout (OBL-GLUE-BRANCH);
* hint coverage: every hint lies in a certified statement and cites that statement's lemma
  (OBL-GLUE-HINT, §4.4).

`function_call` and `return` are checked as glue (`call rel k` to the callee's entry, `ret`,
arguments contiguous ending at `[ap - 1]`; `HairyCairoSpec.Refine.Glue`). Statements whose
libfunc is not in the registry are reported as uncertified; a certificate with
`"scope": "complete"` must have none, one with `"scope": "partial"` claims only the certified
statements.
-/

namespace HairyCairoChecker.V1

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-! ## JSON helpers -/

/-- Parses a signed decimal integer. -/
def parseInt? (s : String) : Option Int :=
  if s.startsWith "-" then (parseNat? (s.drop 1).toString).map fun n => -(n : Int)
  else (parseNat? s).map fun n => (n : Int)

/-- A JSON integer given as a number or as a decimal string. -/
def getIntish (j : Json) : Except String Int :=
  match j.getInt? with
  | .ok i => pure i
  | .error _ => do
    let s ← j.getStr?
    match parseInt? s with
    | some i => pure i
    | none => throw s!"`{s}` is not an integer"

/-- A list field. -/
def getList (j : Json) (k : String) : Except String (List Json) := do
  pure (← j.getObjValAs? (Array Json) k).toList

/-- `num-bigint`'s serde form `[sign, [u32 digits, little endian]]`. -/
def bigIntOfJson (j : Json) : Except String Int := do
  let parts ← j.getArr?
  let some sj := parts[0]? | throw "big integer: missing sign"
  let some dj := parts[1]? | throw "big integer: missing digits"
  let sign ← sj.getInt?
  let digits ← dj.getArr?
  let mut mag : Nat := 0
  for d in digits.toList.reverse do
    mag := mag * 2 ^ 32 + (← d.getNat?)
  pure (if sign < 0 then -(mag : Int) else (mag : Int))

/-! ## Reference expressions -/

/-- `{"reg": "ap"|"fp", "off": n}`. -/
def cellRefOfJson (j : Json) : Except String CellRef := do
  let reg ← j.getObjValAs? String "reg"
  let off ← j.getObjValAs? Int "off"
  match reg with
  | "ap" => pure ⟨.ap, off⟩
  | "fp" => pure ⟨.fp, off⟩
  | r => throw s!"unknown register `{r}`"

/-- `{"deref": cell}` or `{"imm": "n"}`. -/
def derefOrImmOfJson (j : Json) : Except String DerefOrImm :=
  match j.getObjVal? "deref" with
  | .ok c => return .deref (← cellRefOfJson c)
  | .error _ => do return .imm (← getIntish (← j.getObjVal? "imm"))

/-- One cell expression. -/
def cellExprOfJson (j : Json) : Except String CellExpr := do
  if let .ok c := j.getObjVal? "deref" then return .deref (← cellRefOfJson c)
  if let .ok v := j.getObjVal? "imm" then return .imm (← getIntish v)
  if let .ok d := j.getObjVal? "double_deref" then
    let parts ← d.getArr?
    let some c := parts[0]? | throw "double_deref: missing cell"
    let some k := parts[1]? | throw "double_deref: missing offset"
    return .doubleDeref (← cellRefOfJson c) (← getIntish k)
  if let .ok b := j.getObjVal? "binop" then
    let op ← match ← b.getObjValAs? String "op" with
      | "add" => pure CellOp.add
      | "sub" => pure CellOp.sub
      | "mul" => pure CellOp.mul
      | "div" => pure CellOp.div
      | o => throw s!"unknown operator `{o}`"
    return .binOp op (← cellRefOfJson (← b.getObjVal? "a")) (← derefOrImmOfJson (← b.getObjVal? "b"))
  throw s!"not a cell expression: {j.compress}"

/-- A reference: a list of cell expressions. -/
def refExprOfJson (j : Json) : Except String RefExpr := do
  (← j.getArr?).toList.mapM cellExprOfJson

/-- Does the reference mention `ap`? (Such references die at an unknown `ap` change.) -/
def RefExpr.usesAp (r : RefExpr) : Bool :=
  r.any fun
    | .deref c | .doubleDeref c _ => c.register == .ap
    | .imm _ => false
    | .binOp _ a b => a.register == .ap || match b with
      | .deref c => c.register == .ap
      | .imm _ => false

/-! ## The Sierra program -/

/-- A branch of an invocation: target statement (`none` = fallthrough) and result variables. -/
structure SBranch where
  /-- Target statement. -/
  target : Option Nat
  /-- Result variables. -/
  results : List Nat

/-- A Sierra statement. -/
inductive SStmt where
  /-- `libfunc(args) -> branches`. -/
  | invoke (libfunc : Nat) (args : List Nat) (branches : List SBranch)
  /-- `return(args)`. -/
  | ret (args : List Nat)
  deriving Inhabited

/-- A declaration: generic id and generic arguments. -/
structure Decl where
  /-- Generic id, for example `u128_overflowing_add` or `Enum`. -/
  generic : String
  /-- Generic arguments as JSON (`{"Type": …}`, `{"Value": …}`, `{"UserFunc": …}`, …). -/
  args : List Json

/-- A Sierra function. -/
structure SFunc where
  /-- Function id. -/
  id : Nat
  /-- Entry statement. -/
  entry : Nat
  /-- Parameters: variable and type. -/
  params : List (Nat × Nat)
  /-- Return types. -/
  rets : List Nat

/-- A parsed Sierra program. -/
structure Sierra where
  /-- Types by id. -/
  types : List (Nat × Decl)
  /-- Libfuncs by id. -/
  libfuncs : List (Nat × Decl)
  /-- Statements in order. -/
  stmts : Array SStmt
  /-- Functions. -/
  funcs : List SFunc

/-- `{"id": n, …}`. -/
def idOf (j : Json) : Except String Nat := j.getObjValAs? Nat "id"

/-- A declaration entry. -/
def declOfJson (j : Json) : Except String (Nat × Decl) := do
  let id ← idOf (← j.getObjVal? "id")
  let long ← j.getObjVal? "long_id"
  pure (id, ⟨← long.getObjValAs? String "generic_id", ← getList long "generic_args"⟩)

/-- A statement. -/
def stmtOfJson (j : Json) : Except String SStmt := do
  if let .ok r := j.getObjVal? "Return" then
    return .ret (← (← r.getArr?).toList.mapM idOf)
  let inv ← j.getObjVal? "Invocation"
  let lf ← idOf (← inv.getObjVal? "libfunc_id")
  let args ← (← getList inv "args").mapM idOf
  let branches ← (← getList inv "branches").mapM fun b => do
    let t ← b.getObjVal? "target"
    let target ← match t.getStr? with
      | .ok "Fallthrough" => pure none
      | _ => pure (some (← t.getObjValAs? Nat "Statement"))
    pure (⟨target, ← (← getList b "results").mapM idOf⟩ : SBranch)
  return .invoke lf args branches

/-- A function. -/
def funcOfJson (j : Json) : Except String SFunc := do
  let id ← idOf (← j.getObjVal? "id")
  let entry ← j.getObjValAs? Nat "entry_point"
  let params ← (← getList j "params").mapM fun p => do
    pure (← idOf (← p.getObjVal? "id"), ← idOf (← p.getObjVal? "ty"))
  let rets ← (← getList (← j.getObjVal? "signature") "ret_types").mapM idOf
  pure ⟨id, entry, params, rets⟩

/-- Parses a `VersionedProgram` (version 1). -/
def Sierra.parse (j : Json) : Except String Sierra := do
  let j := (j.getObjVal? "sierra_program").toOption.getD j
  pure {
    types := ← (← getList j "type_declarations").mapM declOfJson
    libfuncs := ← (← getList j "libfunc_declarations").mapM declOfJson
    stmts := (← (← getList j "statements").mapM stmtOfJson).toArray
    funcs := ← (← getList j "funcs").mapM funcOfJson }

/-- The type a `{"Type": {"id": …}}` argument names. -/
def typeArg (j : Json) : Option Nat := do
  let t ← (j.getObjVal? "Type").toOption
  (idOf t).toOption

/-- The value a `{"Value": …}` argument holds. -/
def valueArg (j : Json) : Option Int := do
  let v ← (j.getObjVal? "Value").toOption
  (bigIntOfJson v).toOption

/-- Sizes in cells of the types M1 needs (`cairo-lang-sierra-to-casm-2.19.6/src/type_sizes.rs`);
`none` for anything else, which leaves the statement uncertified. -/
def Sierra.typeSize (p : Sierra) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, ty => do
    let d ← p.types.lookup ty
    let members : List Nat := (d.args.drop 1).filterMap typeArg
    match d.generic with
    | "felt252" | "u8" | "u16" | "u32" | "u64" | "u128" | "i8" | "i16" | "i32" | "i64" | "i128"
    | "bytes31" | "RangeCheck" | "Bitwise" | "Pedersen" | "Poseidon" | "GasBuiltin" | "Box"
    | "Nullable" | "BoundedInt" | "EcOp" | "SegmentArena" | "System" | "RangeCheck96"
    | "AddMod" | "MulMod" | "BuiltinCosts" | "ContractAddress" | "ClassHash" | "StorageAddress"
    | "StorageBaseAddress" => pure 1
    | "Array" | "Span" => pure 2
    | "NonZero" | "Snapshot" | "Uninitialized" => do
      let inner ← d.args.head? >>= typeArg
      p.typeSize fuel inner
    | "Struct" => do
      let sizes ← members.mapM (p.typeSize fuel)
      pure sizes.sum
    | "Enum" => do
      let sizes ← members.mapM (p.typeSize fuel)
      pure (1 + sizes.foldl max 0)
    | _ => none

/-- The variant sizes of an enum type. -/
def Sierra.enumVariants (p : Sierra) (ty : Nat) : Option (List Nat) := do
  let d ← p.types.lookup ty
  guard (d.generic == "Enum")
  (d.args.drop 1).filterMap typeArg |>.mapM (p.typeSize 64)

/-- Limits of the unsigned integer types. -/
def uintLimit : String → Option Nat
  | "u8" => some (2 ^ 8)
  | "u16" => some (2 ^ 16)
  | "u32" => some (2 ^ 32)
  | "u64" => some (2 ^ 64)
  | "u128" => some (2 ^ 128)
  | _ => none

/-- The registry implementation for a libfunc, re-derived from its declaration. `align` is the
`branch_align` amount, which only the ap-change metadata knows; any value is sound and byte
equality pins it. -/
def Sierra.implFor (p : Sierra) (d : Decl) (align : Nat) : Option Impl :=
  match d.generic with
  | "felt252_add" => some (.feltBinOp .add)
  | "felt252_sub" => some (.feltBinOp .sub)
  | "felt252_mul" => some (.feltBinOp .mul)
  | "felt252_const" => d.args.head? >>= valueArg |>.map .const
  | "const_as_immediate" => do
    let c ← d.args.head? >>= typeArg
    let cd ← p.types.lookup c
    guard (cd.generic == "Const" && cd.args.length == 2)
    let inner ← cd.args.head? >>= typeArg
    guard ((p.typeSize 64 inner) == some 1)
    let v ← cd.args[1]? >>= valueArg
    pure (.const v)
  | "rename" => some .rename
  | "dup" => some .dup
  | "drop" => some .drop
  | "store_temp" => some .storeTemp
  | "jump" => some .jump
  | "branch_align" => some (.branchAlign align)
  | "felt252_is_zero" => some .feltIsZero
  | "u128_overflowing_add" => some .u128Add
  | "u8_overflowing_add" | "u16_overflowing_add" | "u32_overflowing_add"
  | "u64_overflowing_add" => (uintLimit (d.generic.takeWhile (· != '_')).toString).map .smallAdd
  | "u8_overflowing_sub" | "u16_overflowing_sub" | "u32_overflowing_sub" | "u64_overflowing_sub"
  | "u128_overflowing_sub" => (uintLimit (d.generic.takeWhile (· != '_')).toString).map .sub
  | "u8_eq" | "u16_eq" | "u32_eq" | "u64_eq" | "u128_eq" => some .eq
  | "enum_init" => do
    let ty ← d.args.head? >>= typeArg
    let idx ← d.args[1]? >>= valueArg
    let sizes ← p.enumVariants ty
    guard (sizes.length ≤ 2 && 0 ≤ idx)
    let size ← sizes[idx.toNat]?
    let inner := sizes.foldl max 0
    pure (.enumInit idx (inner - size))
  | "enum_match" => do
    let ty ← d.args.head? >>= typeArg
    let sizes ← p.enumVariants ty
    match sizes with
    | [s₀, s₁] => pure (.enumMatch (max s₀ s₁) s₀ s₁)
    | _ => none
  | _ => none

/-! ## The CASM program -/

/-- A parsed CASM program. -/
structure Casm where
  /-- The words. -/
  bytecode : Array Int
  /-- Instruction start addresses that carry hints. -/
  hintPcs : List Nat

/-- Parses `program.casm.json` (`bytecode` as decimal strings, `instructions` with `hints`). -/
def Casm.parse (j : Json) : Except String Casm := do
  let words ← (← getList j "bytecode").mapM getIntish
  let instrs ← getList j "instructions"
  let hinted ← instrs.filterMapM fun i => do
    let hs ← getList i "hints"
    if hs.isEmpty then pure none else pure (some (← i.getObjValAs? Nat "pc"))
  pure ⟨words.toArray, hinted⟩

/-! ## The certificate -/

/-- One branch of a statement certificate. -/
structure CBranch where
  /-- `known n` or unknown. -/
  apChange : Option Nat
  /-- Output references, one per result. -/
  refsOut : List RefExpr

/-- One statement certificate. -/
structure CStmt where
  /-- First word. -/
  pc : Nat
  /-- Implementation name (`Impl` constructor, `function_call`, `return` or `uncertified`). -/
  impl : String
  /-- `branch_align` amount, when relevant. -/
  align : Nat
  /-- Branches (for uncertified statements, the only source of the output references). -/
  branches : List CBranch
  /-- Hints: address and cited lemma. -/
  hints : List (Nat × String)
  deriving Inhabited

/-- A certificate. -/
structure Cert where
  /-- Whether every statement is claimed. -/
  complete : Bool
  /-- Words of code (constant segments, if any, follow). -/
  codeSize : Nat
  /-- Parameter references per function, in program order. -/
  params : List (List RefExpr)
  /-- Statement certificates in order. -/
  stmts : Array CStmt

/-- The format string this checker accepts. -/
def format : String := "hc-cert/sierra-casm/v1"

/-- Parses a certificate. -/
def Cert.parse (j : Json) : Except String Cert := do
  let f ← j.getObjValAs? String "format"
  unless f == format do throw s!"unsupported format `{f}` (expected `{format}`)"
  let up ← j.getObjValAs? String "upstream"
  unless up == "cairo-lang-2.19.6" do throw s!"unsupported upstream `{up}`"
  let complete ← match ← j.getObjValAs? String "scope" with
    | "complete" => pure true
    | "partial" => pure false
    | s => throw s!"unknown scope `{s}`"
  let codeSize ← j.getObjValAs? Nat "code_size"
  let params ← (← getList j "functions").mapM fun f => do
    (← getList f "params").mapM refExprOfJson
  let stmts ← (← getList j "statements").mapM fun s => do
    let branches ← (← getList s "branches").mapM fun b => do
      let ap ← b.getObjVal? "ap_change"
      let apChange := (ap.getNat?).toOption
      pure (⟨apChange, ← (← getList b "refs_out").mapM refExprOfJson⟩ : CBranch)
    let hints ← (← getList s "hints").mapM fun h => do
      let lemma ← (← h.getObjVal? "constrained_by").getObjValAs? String "lemma"
      pure (← h.getObjValAs? Nat "pc", lemma)
    pure ({ pc := ← s.getObjValAs? Nat "pc", impl := ← s.getObjValAs? String "impl",
            align := (s.getObjValAs? Nat "align").toOption.getD 0, branches, hints } : CStmt)
  pure ⟨complete, codeSize, params, stmts.toArray⟩

/-! ## Checking -/

/-- A variable environment, sorted by variable id. -/
abbrev Env := List (Nat × RefExpr)

/-- Inserts keeping the order; duplicates are an error. -/
def Env.insert (e : Env) (v : Nat) (r : RefExpr) : Except String Env :=
  match e with
  | [] => pure [(v, r)]
  | (w, s) :: rest =>
    if v < w then pure ((v, r) :: (w, s) :: rest)
    else if v == w then throw s!"variable {v} defined twice"
    else return (w, s) :: (← Env.insert rest v r)

/-- The certificate's name for an implementation. -/
def _root_.HairyCairoChecker.Impl.certName : Impl → String
  | .feltBinOp _ => "felt252_binop"
  | .const _ => "const"
  | .rename => "rename"
  | .dup => "dup"
  | .drop => "drop"
  | .storeTemp => "store_temp"
  | .jump => "jump"
  | .branchAlign _ => "branch_align"
  | .feltIsZero => "felt252_is_zero"
  | .u128Add => "u128_overflowing_add"
  | .smallAdd _ => "small_overflowing_add"
  | .sub _ => "overflowing_sub"
  | .eq => "uint_eq"
  | .enumInit _ _ => "enum_init"
  | .enumMatch _ _ _ => "enum_match"

/-- Are the references' cells exactly `[ap - n] .. [ap - 1]` in order? -/
def onStackTop (rs : List RefExpr) : Bool :=
  let cells := rs.flatten
  let n := cells.length
  cells == (List.range n).map fun i => .deref ⟨.ap, (i : Int) - (n : Int)⟩

/-- Are the references' cells exactly `[fp - n - 2] .. [fp - 3]` in order? -/
def paramsOk (rs : List RefExpr) : Bool :=
  let cells := rs.flatten
  let n := cells.length
  cells == (List.range n).map fun i => .deref ⟨.fp, (i : Int) - (n : Int) - 2⟩

/-- How a statement was handled. -/
inductive Verdict where
  /-- Certified by a registry implementation. -/
  | certified (i : Impl)
  /-- `function_call` / `return`, checked as glue. -/
  | glue
  /-- Not in the registry. -/
  | uncertified (libfunc : String)

/-- What the checker found. -/
structure Report where
  /-- Statements certified by a proved implementation. -/
  certified : Nat
  /-- `function_call` and `return` statements checked as glue. -/
  glue : Nat
  /-- Uncertified statements: index and libfunc. -/
  uncertified : List (Nat × String)
  /-- Hints covered by a cited lemma. -/
  hints : Nat

/-- The words of the program at `[pc, pc + n)`. -/
def Casm.slice (c : Casm) (pc n : Nat) : List Int :=
  (c.bytecode.extract pc (pc + n)).toList

/-- Runs every check; the first failure is reported with its obligation id. -/
def check (p : Sierra) (c : Casm) (cert : Cert) : Except String Report := do
  let n := p.stmts.size
  unless cert.stmts.size == n do
    throw s!"OBL-GLUE-INSTANCE: certificate has {cert.stmts.size} statements, program {n}"
  unless cert.codeSize ≤ c.bytecode.size do
    throw "OBL-GLUE-INSTANCE: code_size exceeds the bytecode"
  if cert.complete && cert.codeSize != c.bytecode.size then
    throw "OBL-GLUE-INSTANCE: words after the code are not covered by a complete certificate"
  let pcOf (i : Nat) : Nat := (cert.stmts[i]?.map (·.pc)).getD cert.codeSize
  -- Function entries: parameters at [fp - k].
  let mut envs : Array (Option Env) := Array.replicate n none
  unless cert.params.length == p.funcs.length do
    throw "OBL-GLUE-ENTRY: one parameter list per function expected"
  for (f, refs) in p.funcs.zip cert.params do
    unless paramsOk refs && refs.length == f.params.length do
      throw s!"OBL-GLUE-ENTRY: function {f.id}: parameters are not [fp - n - 2] .. [fp - 3]"
    for ((_, ty), r) in f.params.zip refs do
      if let some sz := p.typeSize 64 ty then
        unless sz == r.length do throw s!"OBL-GLUE-ENTRY: function {f.id}: parameter size"
    let mut e : Env := []
    for ((v, _), r) in f.params.zip refs do e ← e.insert v r
    unless f.entry < n do throw s!"OBL-GLUE-ENTRY: function {f.id}: entry out of range"
    match envs[f.entry]! with
    | none => envs := envs.set! f.entry (some e)
    | some e' => unless e == e' do throw s!"OBL-GLUE-REFS: entry {f.entry} reached twice"
  let mut report : Report := ⟨0, 0, [], 0⟩
  let mut claimed : List (Nat × Nat × Option Lean.Name) := []  -- [start, end) and lemma
  for i in [0:n] do
    let cs := cert.stmts[i]!
    unless cs.pc == pcOf i do throw s!"statement {i}: pc mismatch"
    let some env := envs[i]!
      | throw s!"OBL-GLUE-REFS: statement {i} has no environment (unreachable?)"
    let next := pcOf (i + 1)
    match p.stmts[i]! with
    | .ret args =>
      let ins ← args.mapM fun v => match env.lookup v with
        | some r => pure r
        | none => throw s!"OBL-GLUE-REFS: statement {i}: variable {v} is not live"
      unless args.length == env.length do
        throw s!"OBL-GLUE-REFS: statement {i}: live variables left at return"
      unless onStackTop ins do
        throw s!"OBL-GLUE-STACK: statement {i}: return values not at [ap - n] .. [ap - 1]"
      unless cs.impl == "return" do throw s!"statement {i}: impl must be `return`"
      unless c.slice cs.pc 1 == wordsOf [retInstr] do
        throw s!"OBL-GLUE-INSTANCE: statement {i} at pc {cs.pc}: not `ret`"
      unless next == cs.pc + 1 do throw s!"statement {i}: `ret` is one word"
      claimed := (cs.pc, cs.pc + 1, none) :: claimed
      report := { report with glue := report.glue + 1 }
    | .invoke lfId args sbranches =>
      let some decl := p.libfuncs.lookup lfId | throw s!"statement {i}: unknown libfunc {lfId}"
      let ins ← args.mapM fun v => match env.lookup v with
        | some r => pure r
        | none => throw s!"OBL-GLUE-REFS: statement {i}: variable {v} is not live"
      let rest := env.filter fun (v, _) => !args.contains v
      unless rest.length + args.length == env.length do
        throw s!"OBL-GLUE-REFS: statement {i}: a variable is consumed twice"
      unless sbranches.length == cs.branches.length do
        throw s!"statement {i}: branch count"
      -- What each branch produces: ap change, output references, target.
      let mut outs : List (Option Nat × List RefExpr) := []
      let mut size := 0
      if decl.generic == "function_call" then
        let some fid := (decl.args.head?.bind fun a => ((a.getObjVal? "UserFunc").bind idOf).toOption)
          | throw s!"statement {i}: function_call without a user function"
        let some f := p.funcs.find? (·.id == fid) | throw s!"statement {i}: unknown function {fid}"
        unless onStackTop ins do
          throw s!"OBL-GLUE-STACK: statement {i}: arguments not at [ap - n] .. [ap - 1]"
        let k : Int := (pcOf f.entry : Int) - cs.pc
        unless c.slice cs.pc 2 == wordsOf [callInstr k] do
          throw s!"OBL-GLUE-INSTANCE: statement {i} at pc {cs.pc}: not `call rel {k}`"
        unless cs.impl == "function_call" do throw s!"statement {i}: impl must be `function_call`"
        let some b := cs.branches.head? | throw s!"statement {i}: no branch"
        unless onStackTop b.refsOut do
          throw s!"OBL-GLUE-STACK: statement {i}: results not at [ap - n] .. [ap - 1]"
        let retSizes := f.rets.filterMap (p.typeSize 64)
        if retSizes.length == f.rets.length then
          unless (b.refsOut.map List.length) == retSizes do
            throw s!"OBL-GLUE-ENTRY: statement {i}: result sizes differ from the signature"
        outs := [(b.apChange, b.refsOut)]
        size := 2
        claimed := (cs.pc, cs.pc + 2, none) :: claimed
        report := { report with glue := report.glue + 1 }
      else
        match p.implFor decl cs.align with
        | none =>
          unless cs.impl == "uncertified" do
            throw s!"statement {i}: `{decl.generic}` is not in the registry"
          outs := cs.branches.map fun b => (b.apChange, b.refsOut)
          size := next - cs.pc
          report := { report with uncertified := report.uncertified ++ [(i, decl.generic)] }
        | some impl =>
          unless cs.impl == impl.certName do
            throw s!"statement {i}: impl `{cs.impl}`, expected `{impl.certName}`"
          let jumpTo := sbranches.findSome? (·.target)
          let T : Int := match jumpTo with
            | some t => (pcOf t : Int) - cs.pc
            | none => 0
          let some comp := impl.build T ins
            | throw s!"OBL-GLUE-INSTANCE: statement {i}: `{decl.generic}` does not apply to its references"
          unless comp.branches.length == sbranches.length do
            throw s!"statement {i}: branch count differs from the implementation"
          for (br, sb) in comp.branches.zip sbranches do
            match br.exit, sb.target with
            | .fallthrough, none => pure ()
            | .jump _ _, some _ => pure ()
            | _, _ => throw s!"OBL-GLUE-BRANCH: statement {i}: branch kinds differ"
          let words := wordsOf comp.code
          unless c.slice cs.pc words.length == words do
            throw s!"OBL-GLUE-INSTANCE: statement {i} at pc {cs.pc}: code is not the proved {decl.generic}"
          outs := comp.branches.map fun br => (some br.apChange, br.outs)
          for (o, b) in outs.zip cs.branches do
            unless o.1 == b.apChange && o.2 == b.refsOut do
              throw s!"statement {i}: certificate branch disagrees with the implementation"
          size := words.length
          claimed := (cs.pc, cs.pc + size, some impl.lemmaName) :: claimed
          report := { report with certified := report.certified + 1 }
      -- Layout: fallthrough is adjacent; certified code fills the statement.
      unless next == cs.pc + size do
        throw s!"OBL-GLUE-BRANCH: statement {i}: next statement does not start at {cs.pc + size}"
      -- Environment propagation.
      for ((ap, rs), sb) in outs.zip sbranches do
        let shifted : Env := match ap with
          | some d => rest.map fun (v, r) => (v, RefExpr.shift d r)
          | none => rest.filter fun (_, r) => !(RefExpr.usesAp r)
        unless rs.length == sb.results.length do
          throw s!"OBL-GLUE-REFS: statement {i}: result count"
        let mut e := shifted
        for (v, r) in sb.results.zip rs do e ← e.insert v r
        let t := sb.target.getD (i + 1)
        unless t < n do throw s!"OBL-GLUE-BRANCH: statement {i}: target {t} out of range"
        match envs[t]! with
        | none => envs := envs.set! t (some e)
        | some e' =>
          unless e == e' do
            throw s!"OBL-GLUE-REFS: statement {t}: references differ at a join point"
  if cert.complete && !report.uncertified.isEmpty then
    throw s!"scope is complete but statement {report.uncertified.head!.1} \
      (`{report.uncertified.head!.2}`) is uncertified"
  -- Hints: every hint is in a certified body and cites its lemma; no spurious entries.
  let cited : List (Nat × String) := cert.stmts.toList.flatMap (·.hints)
  for h in c.hintPcs do
    match claimed.find? fun (a, b, _) => a ≤ h && h < b with
    | some (_, _, some lemma) =>
      unless cited.contains (h, lemma.toString) do
        throw s!"OBL-GLUE-HINT: hint at pc {h} does not cite {lemma}"
    | some (_, _, none) => throw s!"OBL-GLUE-HINT: hint at pc {h} inside glue code"
    | none =>
      if cert.complete || h ≥ cert.codeSize then
        throw s!"OBL-GLUE-HINT: hint at pc {h} is not inside a certified statement"
  for (h, lemma) in cited do
    unless c.hintPcs.contains h do throw s!"OBL-GLUE-HINT: no hint at pc {h}"
    match claimed.find? fun (a, b, _) => a ≤ h && h < b with
    | some (_, _, some l) =>
      unless l.toString == lemma do
        throw s!"OBL-GLUE-HINT: hint at pc {h} cites `{lemma}`, not the statement's `{l}`"
    | _ => throw s!"OBL-GLUE-HINT: hint at pc {h} cites `{lemma}` outside a certified statement"
  pure { report with hints := cited.length }

/-- One-line summary. -/
def Report.summary (r : Report) (complete : Bool) : String :=
  s!"accepted: sierra-casm v1 ({if complete then "complete" else "partial"}), \
    {r.certified} certified, {r.glue} glue, {r.uncertified.length} uncertified, \
    {r.hints} hints constrained"

end HairyCairoChecker.V1
