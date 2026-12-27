import HairyCairoSpec.Cairo.Check
import HairyCairoSpec.Cairo.Lexer

/-!
# From syntax trees to the core

The elaborator resolves names, slots, methods and operators. It runs twice over each function.
The first run only collects equations between types. The second run starts from their solution,
decides every equation again, and gives the core program, so a wrong solution is refused. What the
second run accepts is trusted specification: which core expression a tree stands for.

Structs and enums keep their names here, because the core compares only their structure. Every
declared type has to derive `Copy` and `Drop`. So no value of the fragment can be moved out of a
variable, and moves need no rule. See docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo.Elab

/-! ## Types with unknowns -/

/-- A type during elaboration. -/
inductive T where
  /-- `felt252`. -/
  | felt
  /-- An integer. -/
  | int (t : IntTy)
  /-- `u256`, a struct of the corelib. -/
  | u256
  /-- `u512`, a struct of the corelib. -/
  | u512
  /-- `NonZero`. -/
  | nonzero (t : T)
  /-- A tuple. -/
  | tup (ts : List T)
  /-- A declared struct or enum, by its position. -/
  | user (k : Nat)
  /-- `bool`. -/
  | bool
  /-- `Option`. -/
  | option (t : T)
  /-- `Result`. -/
  | result (t e : T)
  /-- The type of an expression that does not end normally. -/
  | never
  /-- An unknown type. -/
  | var (n : Nat)

/-- `()`. -/
abbrev T.unit : T := .tup []

/-- A declared struct or enum. -/
structure TypeDecl where
  /-- The name. -/
  name : String
  /-- An enum. -/
  isEnum : Bool
  /-- Fields or variants, in order. -/
  members : List (String × T)
  /-- It derives `PartialEq`. -/
  eq : Bool

/-- The signature of a declared function. -/
structure FnSig where
  /-- The name. -/
  name : String
  /-- The parameters, in order. -/
  params : List (Passing × String × T)
  /-- The result. -/
  out : T

/-- What the file declares. -/
structure Globals where
  /-- Structs and enums. -/
  types : List TypeDecl
  /-- Functions. -/
  fns : List FnSig := []
  /-- Imported traits, types and functions of the corelib. -/
  imports : List String := []
  /-- Constants with their paths. Only a contract has them; the reader for programs refuses `const`. -/
  consts : List (List String × Expr × T) := []
  /-- Names that no variable can have, because the module of a contract binds them. The reader for programs has none. -/
  bound : List String := []

/-- What the elaborator learns on its way. -/
structure State where
  /-- The solution so far. -/
  sub : List (Nat × T) := []
  /-- The next unknown. -/
  next : Nat := 0
  /-- Numbers with their types. -/
  lits : List T := []
  /-- The two sides of each conversion. -/
  conversions : List T := []
  /-- The loops that have a `break`, each with the type of the value as it was written. -/
  broken : List (Nat × T) := []

/-- A step of the elaborator. -/
abbrev M := StateT State (Except Refusal)

/-- Refuses a construct outside the fragment. -/
def unsupported {α : Type} (what : String) : M α := throw (.unsupported what)
/-- Refuses a program that Cairo refuses. -/
def invalid {α : Type} (what : String) : M α := throw (.invalid what)

/-- A new unknown. -/
def fresh : M T := do
  let s ← get
  set { s with next := s.next + 1 }
  return .var s.next

/-- Follows solved unknowns. -/
def follow (sub : List (Nat × T)) : Nat → T → T
  | n + 1, .var k => match sub.lookup k with
      | some t => follow sub n t
      | none => .var k
  | _, t => t

/-- The type as far as it is known. -/
def head (t : T) : M T := do let s ← get; return follow s.sub (s.sub.length + 1) t

/-- Solves one unknown. -/
def solve (k : Nat) (t : T) : M Unit := modify fun s => { s with sub := (k, t) :: s.sub }

/-- The unknown `k` is the type of a number without a suffix. -/
def number (k : Nat) : M Bool := do
  return (← get).lits.any fun | .var j => j = k | _ => false

/-- Makes two types equal. -/
def unify : Nat → T → T → M Unit
  | 0, _, _ => unsupported "a type that is too deep"
  | n + 1, a, b => do
      match ← head a, ← head b with
      | .never, .never => return ()
      -- Upstream lets a jump stand for a value in more places than this reader.
      | .never, _ | _, .never => unsupported "a jump where a value is needed"
      -- The unknown of a number stays, so that `number` can recognise it.
      | .var i, .var j =>
          if i = j then return () else if ← number i then solve j (.var i) else solve i (.var j)
      | .var i, t | t, .var i => solve i t
      | .felt, .felt | .bool, .bool | .u256, .u256 | .u512, .u512 => return ()
      | .int s, .int t => unless s = t do invalid s!"`{s.name}` where `{t.name}` is needed"
      | .user k, .user l => unless k = l do invalid "a different struct or enum is needed"
      | .nonzero s, .nonzero t | .option s, .option t => unify n s t
      | .result s d, .result t e => unify n s t; unify n d e
      | .tup ss, .tup ts =>
          unless ss.length = ts.length do invalid "a tuple of another length is needed"
          for (s, t) in ss.zip ts do unify n s t
      | _, _ => invalid "mismatched types"

/-- `unify` with enough fuel for the types of real programs. -/
def same (a b : T) : M Unit := unify 60 a b

/-- An expression of type `a` stands where `b` is needed. One that never ends normally may. -/
def conform (a b : T) : M Unit := do
  match ← head a with
  | .never => return ()
  | a => same a b

/-- The type of a choice between two branches. -/
def join (a b : T) : M T := do
  match ← head a, ← head b with
  | .never, _ => return b
  | _, .never => return a
  | _, _ => same a b; return a

/-! ## Open types

Upstream infers types with a solver that looks for impls, and it looks at some types before their
unknowns are solved. `unify` cannot copy that. So an unknown type has to be solved inside the
expression that made it. Only the type of a number may stay unknown for longer, and then the reader
looks at no method and no conversion of that number. -/

/-- The type has an unknown part that is not the type of a number. -/
def isOpen : Nat → T → M Bool
  | 0, _ => return true
  | n + 1, t => do
      match ← head t with
      | .var k => return !(← number k)
      | .nonzero t | .option t => isOpen n t
      | .result t e => return (← isOpen n t) || (← isOpen n e)
      | .tup ts => return (← ts.mapM (isOpen n)).any id
      | _ => return false

/-- Refuses a type that is still open. `what` needs it. -/
def closed (what : String) (t : T) : M Unit := do
  if ← isOpen 60 t then unsupported s!"{what} with a type that is not known yet"

/-- The way from a type to its solution passes the type of a number without a suffix. -/
def viaNumber (sub : List (Nat × T)) (lits : List Nat) : Nat → T → Bool
  | n + 1, .var k => lits.contains k || match sub.lookup k with
      | some t => viaNumber sub lits n t
      | none => false
  | _, _ => false

/-- The type of a value whose methods or conversions matter. It was not inferred for a number. -/
def receiver (what : String) (t : T) : M T := do
  let s ← get
  let lits := s.lits.filterMap fun | .var k => some k | _ => none
  if viaNumber s.sub lits (s.sub.length + 1) t then
    unsupported s!"{what} of a number without a suffix"
  head t

/-- The end of a loop body gives no value. Upstream compares its type as written and solves
nothing for it (`expr/compute.rs:2392`), so a type that only turns out to be `()` is not enough. -/
def discarded : T → M Unit
  | .tup [] | .never => return ()
  | .var _ => unsupported "the end of a loop body with an inferred type"
  | _ => invalid "a loop body that ends with a value"

/-! ## Scope -/

/-- A variable. -/
structure Var where
  /-- The name. -/
  name : String
  /-- The type. -/
  ty : T
  /-- Where it lives. -/
  place : Place
  /-- It can be assigned. -/
  mutable : Bool

/-- An enclosing loop. -/
structure LoopInfo where
  /-- Its number. -/
  id : Nat
  /-- The type of its `break` values. -/
  out : T
  /-- `while` loops give no value. -/
  isWhile : Bool

/-- The surroundings of an expression. -/
structure Ctx where
  /-- The declarations. -/
  globals : Globals
  /-- The second run, where every type is known. -/
  final : Bool
  /-- The result type of the function. -/
  out : T
  /-- The variables, innermost first. -/
  vars : List Var
  /-- The number of slots in the frame. -/
  depth : Nat
  /-- The innermost loop. -/
  loop : Option LoopInfo := none
  /-- Inside the head of a `while`. The head does not belong to this loop: upstream types a jump
  there with the loop around it (`expr/compute.rs:2217`, `2234`), but compiles it as a jump of this
  one. The reader refuses such jumps. -/
  inHead : Bool := false

/-- The scope inside a `match` arm or after a `let`: one more slot and its variables. -/
def Ctx.enter (c : Ctx) (vs : List Var) : Ctx :=
  { c with vars := vs.reverse ++ c.vars, depth := c.depth + 1 }

/-- The core type. In the first run an unknown type has no meaning yet, and the result is
dropped. -/
def core (c : Ctx) : Nat → T → M Ty
  | 0, _ => unsupported "a type that contains itself"
  | n + 1, t => do
      match ← head t with
      | .felt => return .felt
      | .bool => return .bool
      | .never => return .never
      | .int t => return .int t
      | .u256 => return .u256
      | .u512 => return .u512
      | .nonzero t => match ← head t with
          | .int t => return .nonzero (.int t)
          | .felt => return .nonzero .felt
          | .u256 => return .nonzero .u256
          | .var _ => if c.final then unsupported "a type annotation is needed" else return .felt
          | _ => unsupported "`NonZero` of another type than a number"
      | .tup ts => return .tup (← ts.mapM (core c n))
      | .option t => return .option (← core c n t)
      | .result t e => return .result (← core c n t) (← core c n e)
      | .user k => match c.globals.types[k]? with
          | some d =>
              let ts ← d.members.mapM fun m => core c n m.2
              return if d.isEnum then .enm ts else .tup ts
          | none => invalid "unknown type"
      | .var _ => if c.final then unsupported "a type annotation is needed" else return .felt

/-- `core` with enough fuel for the types of real programs. -/
def ty (c : Ctx) (t : T) : M Ty := core c 60 t

/-- `==` exists: every declared type inside derives `PartialEq`. -/
def comparable (g : Globals) : Nat → T → M Bool
  | 0, _ => return false
  | n + 1, t => do
      match ← head t with
      | .felt | .int _ | .u256 | .u512 | .bool | .var _ => return true
      | .never => return false
      | .nonzero t | .option t => comparable g n t
      | .result t e => return (← comparable g n t) && (← comparable g n e)
      | .tup ts => return (← ts.mapM (comparable g n)).all id
      | .user k => return (g.types[k]?.map (·.eq)).getD false

/-- An operation that depends on a type. In the first run the type may be unknown. -/
def pick (c : Ctx) (what : String) (t : T) (f : T → Option Prim) : M Prim := do
  match ← head t with
  | .var _ => if c.final then unsupported "a type annotation is needed" else return .not
  | t => match f t with
      | some p => return p
      | none => invalid s!"{what} does not exist for this type"

/-! ## Literals, operators and conversions -/

/-- The type of a literal suffix. -/
def suffixType (s : String) : Option T :=
  if s = "felt252" then some .felt else if s = "usize" then some (.int u32)
  else if s = "u256" then some .u256
  else (IntTy.all.find? (·.name = s)).map .int

/-- A literal with its value and suffix. -/
def literal (c : Ctx) (z : Int) (suffix : Option String) : M (Expr × T) := do
  let t ← match suffix with
    | none => fresh
    | some s => match suffixType s with
        | some t => pure t
        | none => invalid s!"literal suffix `{s}`"
  modify fun s => { s with lits := t :: s.lits }
  let fits (t : IntTy) (ok : Bool) : M (Expr × T) → M (Expr × T) := fun k =>
    if t.has z && ok then k else invalid s!"{z} is not a value of its type"
  match ← head t with
  | .felt =>
      if z.natAbs < PRIME then return (.lit (.felt (Felt.ofInt z)), t)
      else invalid "a number outside `felt252`"
  | .int i => fits i true (return (.lit (.int i z), t))
  | .u256 =>
      if 0 ≤ z ∧ z < limbSize ^ 2 then return (.lit (.wide 2 z), t)
      else invalid s!"{z} is not a value of its type"
  | .nonzero u => match ← head u with
      | .int i => fits i (z != 0) (return (.lit (.int i z), t))
      | _ => unsupported "`NonZero` literal of another type than an integer"
  | .var _ => if c.final then unsupported "a type annotation is needed" else return (.lit .unit, t)
  | _ => invalid "a number where another type is needed"

/-- The operation of an infix operator on two operands of one type. -/
def operator (op : String) : T → Option Prim
  | .int t => match op with
      | "+" => some (.ar .add t) | "-" => some (.ar .sub t) | "*" => some (.ar .mul t)
      | "/" => some (.div t) | "%" => some (.rem t)
      | "<" => some (.cmp .lt t) | "<=" => some (.cmp .le t)
      | ">" => some (.cmp .gt t) | ">=" => some (.cmp .ge t)
      | "&" => bit .and t | "|" => bit .or t | "^" => bit .xor t
      | _ => none
  | .u256 => Prim.wide <$> match op with
      | "+" => some (.ar .add) | "-" => some (.ar .sub) | "*" => some (.ar .mul)
      | "/" => some .div | "%" => some .rem
      | "<" => some (.cmp .lt) | "<=" => some (.cmp .le)
      | ">" => some (.cmp .gt) | ">=" => some (.cmp .ge)
      | "&" => some (.bit .and) | "|" => some (.bit .or) | "^" => some (.bit .xor)
      | _ => none
  | .felt => match op with
      | "+" => some (.feltAr .add) | "-" => some (.feltAr .sub) | "*" => some (.feltAr .mul)
      | _ => none
  | .bool => match op with
      | "&" => some (.boolOp .and) | "|" => some (.boolOp .or) | "^" => some (.boolOp .xor)
      | _ => none
  | _ => none
where
  /-- Signed integers have no bitwise operators. -/
  bit (o : BoolOp) (t : IntTy) : Option Prim := if t.signed then none else some (.bit o t)

/-- `e.into()` from `s` to `t`. A type converts into itself, as in `TIntoT`. -/
def into (c : Ctx) (e : Expr) (s t : T) : M Expr := do
  let _ ← receiver "`into`" s
  modify fun st => { st with conversions := s :: t :: st.conversions }
  match ← head s, ← head t with
  | .int a, .int b =>
      if a = b then return .prim (.desnap (.int a)) [e]
      else if a.fits b then return .prim (.into a b) [e]
      else invalid s!"`into` from `{a.name}` to `{b.name}`"
  | .int a, .felt => return .prim (.toFelt a) [e]
  | .bool, .felt => return .prim .boolToFelt [e]
  | .felt, .felt => return .prim (.desnap .felt) [e]
  | .int a, .u256 =>
      if a.signed then invalid s!"`into` from `{a.name}` to `u256`"
      else return .prim (.wide (.into a)) [e]
  | .felt, .u256 => return .prim (.wide .ofFelt) [e]
  | .u256, .u256 => return .prim (.desnap .u256) [e]
  | .u512, .u512 => return .prim (.desnap .u512) [e]
  | .u256, .int _ | .u256, .felt | .bool, .u256 | .u512, .u256 =>
      invalid "`into` where a conversion can fail"
  | .nonzero n, .u256 => match ← head n with
      | .u256 => return .prim (.ofNonZero .u256) [e]
      | _ => invalid "`into` from `NonZero`"
  | .nonzero n, .int b => match ← head n with
      | .int a =>
          if a = b then return .prim (.ofNonZero (.int a)) [e] else invalid "`into` from `NonZero`"
      | _ => invalid "`into` from `NonZero`"
  | .nonzero n, .felt => match ← head n with
      | .felt => return .prim (.ofNonZero .felt) [e]
      | _ => invalid "`into` from `NonZero`"
  | .felt, .int _ | .bool, .int _ => invalid "`into` where a conversion can fail"
  | .var _, _ | _, .var _ =>
      if c.final then unsupported "a type annotation is needed" else return e
  | _, _ => unsupported "`into` between these types"

/-- `e.try_into()` from `s` to `Option<t>`. A conversion that cannot fail gives `Some`. -/
def tryInto (c : Ctx) (e : Expr) (s t : T) : M Expr := do
  let _ ← receiver "`try_into`" s
  modify fun st => { st with conversions := s :: t :: st.conversions }
  match ← head s, ← head t with
  | .int a, .int b =>
      let some' (e : Expr) : Expr := .prim (.variant [.int b, .unit] 0) [e]
      if a = b then return some' (.prim (.desnap (.int a)) [e])
      else if a.fits b then return some' (.prim (.into a b) [e])
      else return .prim (.tryInto a b) [e]
  | .felt, .int b => return .prim (.ofFelt b) [e]
  | .int a, .u256 =>
      if a.signed then invalid s!"`try_into` from `{a.name}` to `u256`"
      else return .prim (.variant [.u256, .unit] 0) [.prim (.wide (.into a)) [e]]
  | .felt, .u256 => return .prim (.variant [.u256, .unit] 0) [.prim (.wide .ofFelt) [e]]
  | .u256, .int b =>
      if b.signed then invalid s!"`try_into` from `u256` to `{b.name}`"
      else return .prim (.wide (.tryInto b)) [e]
  | .u256, .felt => return .prim (.wide .toFelt) [e]
  | .u512, .u256 => return .prim (.wide .narrow) [e]
  | .u256, .nonzero n => match ← head n with
      | .u256 => return .prim (.toNonZero .u256) [e]
      | .var _ => if c.final then unsupported "a type annotation is needed" else return e
      | _ => invalid "`try_into` to `NonZero` of another type"
  | .int a, .nonzero n => match ← head n with
      | .int b =>
          if a = b then return .prim (.toNonZero (.int a)) [e]
          else invalid "`try_into` to `NonZero` of another integer"
      | .var _ => if c.final then unsupported "a type annotation is needed" else return e
      | _ => invalid "`try_into` to `NonZero` of another type"
  | .felt, .nonzero n => match ← head n with
      | .felt => return .prim (.toNonZero .felt) [e]
      | .var _ => if c.final then unsupported "a type annotation is needed" else return e
      | _ => invalid "`try_into` to `NonZero` of another type"
  | .var _, _ | _, .var _ =>
      if c.final then unsupported "a type annotation is needed" else return e
  | _, _ => unsupported "`try_into` between these types"

/-! ## Structs, enums and patterns -/

/-- The corelib gives longer tuples no `Copy`, `Drop` or `PartialEq` (`tuple.cairo:32`, `280`). -/
def narrow (members : Nat) : M Unit := do
  if 16 < members then unsupported "a tuple with more than 16 members"

/-- The struct type with a name. `u512` needs an import. -/
def structNamed (g : Globals) (x : String) : Option T :=
  if x = "u256" then some .u256
  else if x = "u512" then if x ∈ g.imports then some .u512 else none
  else (g.types.findIdx? (·.name = x)).map .user

mutual
/-- The type that an annotation names. -/
def annotation (g : Globals) : TyS → M T
  | .tuple ts _ => do narrow ts.length; return .tup (← annotations g ts)
  | .name x ts _ => do
      match x, ← annotations g ts with
      | "felt252", [] => return .felt
      | "bool", [] => return .bool
      | "usize", [] => return .int u32
      | "Option", [t] => return .option t
      | "Result", [t, e] => return .result t e
      | "NonZero", [t] => return .nonzero t
      | _, [] => match IntTy.all.find? (·.name = x), structNamed g x with
          | some i, _ => return .int i
          | _, some t => return t
          | _, _ => unsupported s!"type `{x}`"
      | _, _ => unsupported s!"type `{x}` with arguments"
/-- The types that several annotations name. -/
def annotations (g : Globals) : List TyS → M (List T)
  | [] => return []
  | t :: ts => return (← annotation g t) :: (← annotations g ts)
end

/-- The variants of an enum type: its name, the variants, and whether they need no path. -/
def variants (g : Globals) : T → Option (String × List (String × T) × Bool)
  | .option t => some ("Option", [("Some", t), ("None", .unit)], true)
  | .result t e => some ("Result", [("Ok", t), ("Err", e)], true)
  | .user k => match g.types[k]? with
      | some d => if d.isEnum then some (d.name, d.members, false) else none
      | none => none
  | _ => none

/-- The enum type that a path to a variant names, with new unknowns. -/
def enumOf (g : Globals) : List String → M (Option T)
  | ["Some"] | ["None"] | ["Option", _] => return some (.option (← fresh))
  | ["Ok"] | ["Err"] | ["Result", _] => return some (.result (← fresh) (← fresh))
  | [e, _] => return (g.types.findIdx? fun d => d.isEnum && d.name = e).map .user
  | _ => return none

/-- The number of a variant and its payload type. -/
def variant (g : Globals) (t : T) (path : List String) : M (Nat × T) := do
  let some (enum, vs, bare) := variants g (← head t) | invalid "a variant of another type"
  let x ← match path with
    | [x] => if bare then pure x else invalid s!"`{x}` without its enum"
    | [e, x] => if e = enum then pure x else invalid s!"a variant of `{e}` for `{enum}`"
    | _ => unsupported "a path with more than two names"
  match vs.findIdx? (·.1 = x), vs.lookup x with
  | some k, some p => return (k, p)
  | _, _ => invalid s!"`{enum}` has no variant `{x}`"

/-- The loop that a `break` or `continue` belongs to. -/
def jumped (c : Ctx) (what : String) : M LoopInfo := do
  let some l := c.loop | invalid s!"`{what}` outside a loop"
  if c.inHead then unsupported s!"`{what}` in the head of a `while`"
  return l

/-- Records a `break` whose value has the type `t`. -/
def leave (c : Ctx) (t : T) (valued : Bool) : M Unit := do
  let l ← jumped c "break"
  if valued && l.isWhile then invalid "`break` with a value in `while`"
  -- Upstream does not merge the type of a jump with those of other `break`s.
  same t l.out
  modify fun s => { s with broken := (l.id, t) :: s.broken }

/-- Payload types of all variants. -/
def payloads (c : Ctx) (t : T) : M (List Ty) := do
  match ← ty c t with
  | .enm ts => return ts
  | _ => invalid "`match` on a type that is not an enum"

/-- The fields of a struct type. -/
def fields (g : Globals) (t : T) : M (List (String × T)) := do
  match ← head t with
  | .user k => match g.types[k]? with
      | some d => if d.isEnum then invalid "a field of an enum" else return d.members
      | none => invalid "unknown type"
  | .u256 => return [("low", .int u128), ("high", .int u128)]
  | .u512 => return [("limb0", .int u128), ("limb1", .int u128), ("limb2", .int u128),
      ("limb3", .int u128)]
  | .var _ => unsupported "a type annotation is needed before this field"
  | _ => invalid "a field of a type that is not a struct"

/-- A name that a program may give to something. -/
def nameable (x : String) : M Unit := do
  if x ∈ keywords then invalid s!"`{x}` as a name"
  if x ∈ ["Some", "None", "Ok", "Err"] then unsupported s!"`{x}` as a name"
  if x.toList.take 5 = ['e', 'x', 't', 'e', 'r'] then
    unsupported "a name that starts with `exter`, like a Cairo keyword"
  -- `array!` declares `__array_builder_macro_result__` around its elements.
  if x.toList.take 2 = ['_', '_'] then unsupported "a name that starts with `__`, like in macros"

/-- The variables of a pattern for a value of type `t` at `p`. The pattern must always match. Cairo
allows others only inside `match`, `if let` and `while let`, which is what `nested` says. -/
def bindings (g : Globals) (nested : Bool) : Nat → Pat → T → Place → M (List Var)
  | 0, _, _, _ => unsupported "a pattern that is too deep"
  | n + 1, pat, t, p => do
      match pat with
      | .wild => return []
      | .bind m x =>
          nameable x
          if x ∈ g.bound then unsupported s!"the variable `{x}` with the name of a declaration"
          return [⟨x, t, p, m⟩]
      | .tuple ps _ =>
          let ts ← ps.mapM fun _ => fresh
          same t (.tup ts)
          let parts ← ((ps.zip ts).zipIdx).mapM fun ((q, s), k) =>
            bindings g nested n q s { p with path := p.path ++ [k] }
          return parts.flatten
      | .struct x fs _ =>
          let some s := structNamed g x | unsupported s!"struct `{x}`"
          same t s
          let members ← fields g s
          unless fs.length = members.length do invalid s!"a pattern with other fields than `{x}`"
          let parts ← fs.mapM fun f => do
            let (y, q) := match f with | .short y => (y, Pat.bind false y) | .full y q => (y, q)
            match members.findIdx? (·.1 = y), members.lookup y with
            | some k, some s => bindings g nested n q s { p with path := p.path ++ [k] }
            | _, _ => invalid s!"`{x}` has no field `{y}`"
          let names := fs.map fun | .short y | .full y _ => y
          unless decide names.Nodup do invalid "a field twice in a pattern"
          return parts.flatten
      | .variant _ | .payload .. =>
          if nested then unsupported "an enum variant inside another pattern"
          invalid "a pattern that may not match"

/-- `bindings` with distinct names. Every variable gets a type without open parts. -/
def binders (c : Ctx) (nested : Bool) (p : Pat) (t : T) (place : Place) : M (List Var) := do
  let vs ← bindings c.globals nested 60 p t place
  unless decide ((vs.map (·.name)).Nodup) do invalid "a name twice in a pattern"
  for v in vs do closed s!"the variable `{v.name}`" v.ty
  return vs

/-- The enum part of a refutable pattern: variant, payload type and payload pattern. -/
def refutable (g : Globals) (t : T) : Pat → M (Nat × T × Pat)
  | .payload path p => do let (k, s) ← variant g t path; return (k, s, p)
  | .variant path => do let (k, s) ← variant g t path; return (k, s, .wild)
  | .bind false "None" => do let (k, s) ← variant g t ["None"]; return (k, s, .wild)
  | _ => unsupported "a pattern other than an enum variant"

/-- A variable or a field reached from it. -/
def place? (c : Ctx) : Ex → M (Option (Place × T × Bool))
  | .path [x] => return (c.vars.find? (·.name = x)).map fun v => (v.place, v.ty, v.mutable)
  | .paren e => place? c e
  | .field e x => do
      match ← place? c e with
      | none => return none
      | some (p, t, m) =>
          let fs ← fields c.globals t
          match fs.findIdx? (·.1 = x), fs.lookup x with
          | some k, some s => return some ({ p with path := p.path ++ [k] }, s, m)
          | _, _ => invalid s!"no field `{x}`"
  | _ => return none

/-- A place that can be assigned. -/
def target (c : Ctx) (e : Ex) : M (Place × T) := do
  match ← place? c e with
  | some (p, t, true) => return (p, t)
  | some _ => invalid "a change of a variable that is not `mut`"
  | none => invalid "a change of something that is not a variable"

/-- The trait that a method of the numeric traits needs, the number of its arguments, and the
operation with its result for a number type that has the method. -/
def numeric (m : String) (t : T) : Option (String × Nat × Option (Prim × T)) :=
  let flagged (o : Ar) : Option (Prim × T) := match t with
    | .int i => some (.overflowing o i, .tup [t, .bool])
    | .u256 => some (.wide (.overflowing o), .tup [t, .bool])
    | _ => none
  let plain (o : Ar) : Option (Prim × T) := match t with
    | .int i => some (.wrapping o i, t)
    | .u256 => some (.wide (.wrapping o), t)
    | _ => none
  match m with
  | "overflowing_add" => some ("OverflowingAdd", 1, flagged .add)
  | "overflowing_sub" => some ("OverflowingSub", 1, flagged .sub)
  | "overflowing_mul" => some ("OverflowingMul", 1, flagged .mul)
  | "wrapping_add" => some ("WrappingAdd", 1, plain .add)
  | "wrapping_sub" => some ("WrappingSub", 1, plain .sub)
  | "wrapping_mul" => some ("WrappingMul", 1, plain .mul)
  | "wide_mul" => some ("WideMul", 1, match t with
      | .int i => if i = u128 then some (.wide .mul, .u256)
          else i.double.map fun d => (.wideMul i, .int d)
      | .u256 => some (.wide .mulLong, .u512)
      | _ => none)
  | "sqrt" => some ("Sqrt", 0, match t with
      | .int i => i.rootType.map fun r => (.wide (.sqrt i), .int r)
      | .u256 => some (.wide .sqrtWide, .int u128)
      | _ => none)
  | _ => none

/-- Functions of the corelib: path, parameters, result and operation. -/
def corelib : List (List String × List T × T × Prim) :=
  let n : T := .nonzero .u256
  [(["core", "felt252_div"], [.felt, .nonzero .felt], .felt, .feltDiv),
    (["core", "integer", "u512_safe_div_rem_by_u256"], [.u512, n], .tup [.u512, .u256],
      .wide .divRemLong),
    (["core", "math", "u256_mul_mod_n"], [.u256, .u256, n], .u256, .wide .mulMod),
    (["core", "math", "u256_inv_mod"], [.u256, n], .option n, .wide .inverse),
    (["core", "math", "u256_div_mod_n"], [.u256, .u256, n], .option .u256, .wide .divMod)]

/-- The function that a path names. An old edition has `felt252_div` in its prelude. -/
def coreFn (g : Globals) (f : List String) : Option (List T × T × Prim) :=
  match f with
  | [x] => if x ∈ g.imports ∨ x = "felt252_div" then
      (corelib.find? (·.1.getLast? = some x)).map (·.2) else none
  | _ => corelib.lookup f

/-- The value that `Zero` gives for a type. Only a contract can import `core::num::traits::Zero` here: `traits` does
not have it, so a program that imports it is refused. The struct with this field is `ContractAddress`. -/
def zero (c : Ctx) (t : T) : M Expr := do
  match ← head t with
  | .felt => return .lit (.felt 0)
  | .int i => return .lit (.int i 0)
  | .u256 => return .lit (.wide 2 0)
  | .user k => match c.globals.types[k]? with
      | some ⟨_, false, [("felt$", .felt)], _⟩ => return .struct [(0, .lit (.felt 0))]
      | _ => unsupported "`Zero` for a declared type"
  | .var _ => if c.final then unsupported "a type annotation is needed" else return .lit .unit
  | _ => unsupported "`Zero` for this type"

/-- `Bounded::MAX` for an unsigned type. As with `Zero`, only a contract can import `core::num::traits::Bounded`. -/
def largest (c : Ctx) (t : T) : M Expr := do
  match ← head t with
  | .int i => if i.signed then unsupported "`Bounded` for a signed integer" else return .lit (.int i (2 ^ i.width.bits - 1))
  | .u256 => return .lit (.wide 2 (2 ^ 256 - 1))
  | .var _ => if c.final then unsupported "a type annotation is needed" else return .lit .unit
  | _ => unsupported "`Bounded` for this type"

/-! ## Expressions -/

/-- An expression that does not end normally, where a type is needed. -/
abbrev absurd (e : Expr) : Expr := .mat [] e []

mutual
/-- No path through the expression gives a value: each one leaves by a jump, a panic or a `loop`
without `break`. This follows the text and evaluates no condition. A loop with a `break` counts as
one that ends. -/
def ends : Expr → Bool
  | .lit _ | .place _ | .loop .. => false
  | .tuple es | .prim _ es | .call _ es _ => anyEnds es
  | .struct fs => anyField fs
  | .mat _ e arms => ends e || allEnd arms
  | .letE _ a b | .seq _ a b => ends a || ends b
  | .assign _ e => ends e
  | .brk _ | .cont | .ret _ => true
/-- One of them never gives a value. -/
def anyEnds : List Expr → Bool
  | [] => false
  | e :: es => ends e || anyEnds es
/-- One field never gets a value. -/
def anyField : List (Nat × Expr) → Bool
  | [] => false
  | (_, e) :: fs => ends e || anyField fs
/-- None of the arms gives a value. No arms are the end of an `absurd` expression. -/
def allEnd : List Expr → Bool
  | [] => true
  | e :: es => ends e && allEnd es
end

mutual
/-- The core of an expression, with its type. -/
def expr (n : Nat) (c : Ctx) (e : Ex) : M (Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      match e with
      | .num s => match numeral s with
          | some (v, suffix) => literal c v suffix
          | none => unsupported s!"number `{s}`"
      | .chars s => match shortString s with
          | some (v, suffix) => literal c v suffix
          | none => invalid s!"short string {s}"
      | .flag b => return (.lit (.bool b), .bool)
      | .paren e => expr n c e
      | .path xs =>
          if let some (p, t, _) ← place? c e then return (.place p, t)
          if let some r := c.globals.consts.lookup xs then return r
          if xs = ["Bounded", "MAX"] ∧ "Bounded" ∈ c.globals.imports then
            let t ← fresh
            return (← largest c t, t)
          match ← enumOf c.globals xs with
          | some t =>
              let (k, s) ← variant c.globals t xs
              -- Upstream compares the payload as it is declared (`expr/compute.rs:4335`).
              unless s matches .tup [] do invalid s!"`{"::".intercalate xs}` without its value"
              return (.lit (.enm k .unit), t)
          | none => unsupported s!"name `{"::".intercalate xs}`"
      | .field e' x =>
          if let some (p, t, _) ← place? c e then return (.place p, t)
          let (e, t) ← expr n c e'
          let fs ← fields c.globals t
          match fs.findIdx? (·.1 = x), fs.lookup x with
          | some k, some s =>
              return (.prim (.proj (← fs.mapM fun f => ty c f.2) k) [e], s)
          | _, _ => invalid s!"no field `{x}`"
      | .tuple es _ =>
          narrow es.length
          let parts ← es.mapM (expr n c)
          for (_, t) in parts do
            if let .never ← head t then unsupported "a jump inside a tuple"
          return (.tuple (parts.map (·.1)), .tup (parts.map (·.2)))
      | .struct x fs _ => structure' n c x fs
      | .array .. => unsupported "`array!` outside `panic`"
      | .un op e => match op, e with
          | "-", .num s => match numeral s with
              | some (v, suffix) => literal c (-v) suffix
              | none => unsupported s!"number `{s}`"
          | "-", _ =>
              let (e, t) ← expr n c e
              let p ← pick c "prefix `-`" t fun
                | .felt => some .feltNeg | .int i => if i.signed then some (.neg i) else none
                | _ => none
              return (.prim p [e], t)
          | "!", _ =>
              let (e, t) ← expr n c e
              closed "`!`" t
              same t .bool
              return (.prim .not [e], .bool)
          | _, _ => unsupported s!"prefix `{op}`"
      | .bin op a b => infix' n c op a b
      | .call f args _ => call n c f args
      | .method e m args _ => method n c e m args
      | .try e =>
          let (e, t) ← expr n c e
          match ← head t, ← head c.out with
          | .option a, .option _ =>
              return (.mat [← ty c a, .unit] e
                [.place ⟨c.depth, []⟩, .ret (.lit (.option none))], a)
          | .result a d, .result o d' =>
              same d d'
              let (o, d) := (← ty c o, ← ty c d)
              return (.mat [← ty c a, d] e [.place ⟨c.depth, []⟩,
                .ret (.prim (.variant [o, d] 1) [.place ⟨c.depth, []⟩])], a)
          | _, _ => invalid "`?` on a type that differs from the result of the function"
      | .block b => block n c b
      | .when q a =>
          let (e, _) ← branch n c q
            (fun c => do let (e, t) ← block n c a; conform t .unit; return (e, .unit))
            (fun _ => return (.lit .unit, .unit))
          return (e, .unit)
      | .ite q a b => branch n c q (block n · a) (expr n · b)
      | .mat e arms _ => matching n c e arms
      | .loop b =>
          let id := (← get).next
          let t ← fresh
          let (e, s) ← block n { c with loop := some ⟨id, t, false⟩, inHead := false } b
          discarded s
          -- The first `break` gives the type, as in upstream.
          match (← get).broken.reverse.lookup id with
          | some t => return (.loop (← ty c t) e, t)
          | none => return (absurd (.loop .never e), .never)
      | .while q b =>
          let id := (← get).next
          let _ ← fresh
          let (e, _) ← branch n { c with inHead := true } q
            (fun c => do
              let (e, t) ← block n { c with loop := some ⟨id, .unit, true⟩, inHead := false } b
              discarded t
              return (e, .unit))
            (fun _ => return (.brk (.lit .unit), .never))
          return (.loop .unit e, .unit)
/-- A struct expression. Fields from `..base` are read after the others. -/
def structure' (n : Nat) (c : Ctx) (x : String) (fs : List Init) : M (Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let some own := structNamed c.globals x | unsupported s!"struct `{x}`"
      let members ← fields c.globals own
      let one (y : String) (e : Ex) : M (String × Nat × Expr) := do
        match members.findIdx? (·.1 = y), members.lookup y with
        | some i, some s =>
            let (e, t) ← expr n c e
            conform t s
            return (y, i, e)
        | _, _ => invalid s!"`{x}` has no field `{y}`"
      let (written, base) := match fs.getLast? with
        | some (.rest e) => (fs.dropLast, some e)
        | _ => (fs, none)
      let parts ← written.mapM fun
        | .short y => one y (.path [y])
        | .full y e => one y e
        | .rest _ => invalid "`..` before other fields"
      unless decide ((parts.map (·.1)).Nodup) do invalid "a field twice"
      let missing := members.zipIdx.filter fun m => !(parts.map (·.1)).contains m.1.1
      let others ← match base with
        | none => if missing.isEmpty then pure [] else invalid s!"a field of `{x}` is missing"
        | some e => match ← place? c e with
            | some (p, t, _) =>
                same t own
                if missing.isEmpty then unsupported "`..` without fields to take"
                pure (missing.map fun m => (m.2, Expr.place { p with path := p.path ++ [m.2] }))
            | none => unsupported "`..` with something that is not a variable"
      return (.struct (parts.map (·.2) ++ others), own)
/-- An infix operator. -/
def infix' (n : Nat) (c : Ctx) (op : String) (a b : Ex) : M (Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      if op = "=" then
        let (p, t) ← target c a
        let (e, s) ← expr n c b
        same s t
        return (.assign p e, .unit)
      if op ∈ ["+=", "-=", "*=", "/=", "%="] then
        let (p, t) ← target c a
        let (e, s) ← expr n c b
        -- `AddAssign` and the others have a type for each side. `T` is known on the left, because
        -- only a number may have an open type there. Then one impl fits.
        closed s!"`{op}`" t
        same s t
        let op := (op.toList.take 1).foldl String.push ""
        let q ← pick c s!"`{op}`" t (operator op)
        -- The right side runs before the variable is read.
        return (.letE (← ty c t) e (.assign p (.prim q [.place p, .place ⟨c.depth, []⟩])), .unit)
      let (x, s) ← expr n c a
      if op = "&&" ∨ op = "||" then
        same s .bool
        let (y, t) ← expr n { c with depth := c.depth + 1 } b
        same t .bool
        -- The compiler of 2.22.0 stops with a panic of its own on these texts.
        if ends y then unsupported s!"a right side of `{op}` that never gives a value"
        return (if op = "&&" then .ite x y (.lit (.bool false)) else .ite x (.lit (.bool true)) y,
          .bool)
      let (y, t) ← expr n c b
      same s t
      if op = "==" ∨ op = "!=" then
        unless ← comparable c.globals 60 s do invalid "`==` on a type without `PartialEq`"
        if let .never ← head s then unsupported "`==` on a jump"
        let e := Expr.prim (.eq (← ty c s)) [x, y]
        return (if op = "==" then e else .prim .not [e], .bool)
      let q ← pick c s!"`{op}`" s (operator op)
      return (.prim q [x, y], if op ∈ ["<", "<=", ">", ">="] then .bool else s)
/-- A call of a declared function, a corelib function or a variant. -/
def call (n : Nat) (c : Ctx) (f : List String) (args : List Arg) : M (Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      if let [x] := f then
        if c.vars.any (·.name = x) then invalid s!"a call of the variable `{x}`"
        if let some k := c.globals.fns.findIdx? (·.name = x) then
          let some d := c.globals.fns[k]? | invalid "unknown function"
          unless args.length = d.params.length do invalid s!"another number of arguments for `{x}`"
          let parts ← (args.zip d.params).mapM fun
            | (.ref e, (.ref, _, t)) => do
                let (p, s) ← target c e
                same s t
                return (Sum.inr p : Expr ⊕ Place)
            | (.val e, (.val, _, t)) | (.val e, (.mut, _, t)) => do
                let (e, s) ← expr n c e
                conform s t
                return .inl e
            | _ => invalid "`ref` must stand at the parameter and at the argument"
          return (.call k (parts.filterMap (·.getLeft?)) (parts.filterMap (·.getRight?)), d.out)
      let values ← args.mapM fun
        | .val e => pure e
        | .ref _ => invalid "`ref` for a parameter by value"
      match f, values with
      | ["Zero", "zero"], [] =>
          unless "Zero" ∈ c.globals.imports do unsupported "`Zero` without `use`"
          let t ← fresh
          return (← zero c t, t)
      | ["assert"], [a, m] =>
          let (a, s) ← expr n c a
          same s .bool
          let (m, t) ← expr n c m
          same t .felt
          return (.prim .assert [a, m], .unit)
      | ["assert"], _ => invalid "`assert` needs a condition and a message"
      | ["panic"], [.array es _] =>
          let parts ← es.mapM (expr n c)
          for (_, t) in parts do same t .felt
          return (absurd (.prim .panic [.prim (.array .felt es.length) (parts.map (·.1))]), .never)
      | ["DivRem", "div_rem"], [a, b] =>
          let (a, s) ← expr n c a
          let (b, t) ← expr n c b
          same t (.nonzero s)
          let p ← pick c "`div_rem`" s fun
            | .int i => some (.divRem i) | .u256 => some (.wide .divRem) | _ => none
          return (.prim p [a, b], .tup [s, s])
      | _, _ =>
        if let some (ts, out, p) := coreFn c.globals f then
          unless values.length = ts.length do
            invalid s!"another number of arguments for `{"::".intercalate f}`"
          let parts ← (values.zip ts).mapM fun (e, t) => do
            let (e, s) ← expr n c e
            same s t
            return e
          return (.prim p parts, out)
        match ← enumOf c.globals f with
          | none => unsupported s!"function `{"::".intercalate f}`"
          | some t =>
              let (k, s) ← variant c.globals t f
              let [e] := values | invalid "a variant with another number of values"
              let (e, r) ← expr n c e
              conform r s
              return (.prim (.variant (← payloads c t) k) [e], t)
/-- A method call. -/
def method (n : Nat) (c : Ctx) (e : Ex) (m : String) (args : List Ex) : M (Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let (e, s) ← expr n c e
      match m, args with
      | "into", [] => let t ← fresh; return (← into c e s t, t)
      | "try_into", [] => let t ← fresh; return (← tryInto c e s t, .option t)
      | _, _ => pure ()
      if (m = "is_zero" ∨ m = "is_non_zero") ∧ args.isEmpty ∧ "Zero" ∈ c.globals.imports then
        let t ← receiver s!"`{m}`" s
        let e := Expr.prim (.eq (← ty c t)) [e, ← zero c t]
        return (if m = "is_zero" then e else .prim .not [e], .bool)
      match ← receiver s!"`{m}`" s with
      | .var _ => unsupported s!"a type annotation is needed before `{m}`"
      | .option t => match m, args with
          | "unwrap", [] =>
              let message := Expr.lit (.felt (short "Option::unwrap failed."))
              return (.prim (.expect (← ty c t)) [e, message], t)
          | "expect", [a] =>
              let (a, r) ← expr n c a
              same r .felt
              return (.prim (.expect (← ty c t)) [e, a], t)
          | "unwrap_or", [a] =>
              let (a, r) ← expr n c a
              conform r t
              return (.prim (.unwrapOr (← ty c t)) [e, a], t)
          | "is_some", [] =>
              return (.mat [← ty c t, .unit] e [.lit (.bool true), .lit (.bool false)], .bool)
          | "is_none", [] =>
              return (.mat [← ty c t, .unit] e [.lit (.bool false), .lit (.bool true)], .bool)
          | _, _ => unsupported s!"method `{m}` of `Option`"
      | t@(.int _) | t@.u256 => match numeric m t with
          | some (trait, k, op) =>
              unless args.length = k do unsupported s!"method `{m}` with other arguments"
              unless trait ∈ c.globals.imports do invalid s!"`{m}` without `use` of `{trait}`"
              let parts ← args.mapM fun a => do
                let (a, r) ← expr n c a
                same r s
                return a
              match op with
              | some (p, out) => if p.sig.isSome then return (.prim p (e :: parts), out)
              | none => pure ()
              unsupported s!"`{m}` on this integer"
          | none => unsupported s!"method `{m}` of an integer"
      | _ => unsupported s!"method `{m}`"
/-- A two-way choice. The branches see one more slot, and the variables of `let`. -/
def branch (n : Nat) (c : Ctx) (q : Cond) (yes no : Ctx → M (Expr × T)) : M (Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      match q with
      | .test e =>
          let (e, t) ← expr n c e
          same t .bool
          let (a, s) ← yes (c.enter [])
          let (b, t) ← no (c.enter [])
          return (.ite e a b, ← join s t)
      | .bind p e =>
          let (e, t) ← expr n c e
          let (k, s, p) ← refutable c.globals t p
          let vs ← binders c true p s ⟨c.depth, []⟩
          let (a, s) ← yes (c.enter vs)
          let (b, r) ← no (c.enter [])
          let ts ← payloads c t
          return (.mat ts e ((List.range ts.length).map fun j => if j = k then a else b),
            ← join s r)
/-- `match` on an enum. The arms are put into the order of the variants. -/
def matching (n : Nat) (c : Ctx) (e : Ex) (arms : List Arm) : M (Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let (e, t) ← expr n c e
      let some (_, vs, _) := variants c.globals (← head t)
        | unsupported "`match` on a type that is not a declared enum, `Option` or `Result`"
      let mut done : List (Nat × Expr) := []
      let mut other : Option Expr := none
      let mut out := T.never
      for .mk p a in arms do
        if other.isSome then unsupported "an arm after `_`"
        match p with
        | .wild =>
            let (a, r) ← expr n (c.enter []) a
            if done.length = vs.length then unsupported "`_` after all variants"
            other := some a
            out ← join out r
        | _ =>
            let (k, s, p) ← refutable c.globals t p
            if (done.lookup k).isSome then unsupported "two arms for one variant"
            let xs ← binders c true p s ⟨c.depth, []⟩
            let (a, r) ← expr n (c.enter xs) a
            done := (k, a) :: done
            out ← join out r
      let mut parts : List Expr := []
      for k in List.range vs.length do
        match done.lookup k, other with
        | some a, _ | none, some a => parts := parts ++ [a]
        | none, none => invalid "`match` without an arm for each variant"
      return (.mat (← payloads c t) e parts, out)
/-- A block. A statement that does not end normally must be the last one. -/
def block (n : Nat) (c : Ctx) (b : List Stmt) : M (Expr × T) :=
  match n with
  | 0 => unsupported "a block that is too long"
  | n + 1 => do
      let last (e : Expr) (rest : List Stmt) : M (Expr × T) :=
        if rest.isEmpty then return (e, .never) else unsupported "code that is never reached"
      let binding (p : Pat) (t : Option T) (e : Ex) (rest : List Stmt) : M (Expr × T) := do
        let (e, s) ← expr n c e
        if let .never ← head s then unsupported "`let` with a value that never exists"
        if let some t := t then same s t
        let vs ← binders c false p (t.getD s) ⟨c.depth, []⟩
        let (r, u) ← block n (c.enter vs) rest
        return (.letE (← ty c s) e r, u)
      match b with
      | [] => return (.lit .unit, .unit)
      | [.expr e false] => expr n c e
      | .expr e semi :: rest =>
          let (a, t) ← expr n c e
          if !semi && !e.blockLike then invalid "a statement without a semicolon"
          if let .never ← head t then return ← last a rest
          unless semi do
            -- Cairo drops a value here. The reader wants a semicolon after it.
            unless (← head t) matches .tup [] do unsupported "a block whose value is not used"
          let (r, u) ← block n c rest
          return (.seq (← ty c t) a r, u)
      | .bind p e :: rest => binding p none e rest
      | .typed p t e :: rest => binding p (some (← annotation c.globals t)) e rest
      | .ret :: rest => same c.out .unit; last (.ret (.lit .unit)) rest
      | .retVal e :: rest =>
          let (e, t) ← expr n c e
          conform t c.out
          last (.ret e) rest
      | .brk :: rest => leave c .unit false; last (.brk (.lit .unit)) rest
      | .brkVal e :: rest =>
          let (e, t) ← expr n c e
          leave c t true
          last (.brk e) rest
      | .cont :: rest =>
          let _ ← jumped c "continue"
          last .cont rest
end

/-! ## Files -/

/-- One run over a function, from a given solution. -/
def body (g : Globals) (final : Bool) (d : FnSig) (b : List Stmt) (fuel : Nat) : M Decl := do
  let isRef (p : Passing × String × T) : Bool := p.1 == .ref
  let (refs, vals) := (d.params.filter isRef, d.params.filter (!isRef ·))
  let vars := (vals ++ refs).zipIdx.map fun ((how, x, t), k) =>
    (⟨x, t, ⟨k, []⟩, how != .val⟩ : Var)
  let c : Ctx := { globals := g, final, out := d.out, vars := vars.reverse, depth := vars.length }
  let (e, t) ← block fuel c b
  conform t d.out
  let types (ps : List (Passing × String × T)) : M (List Ty) := ps.mapM fun p => ty c p.2.2
  return { args := ← types vals, refs := ← types refs, out := ← ty c d.out, body := e }

/-- Solves the types of a function, and then elaborates it with the solution. Upstream gives
`felt252` to a number that nothing else decides. A conversion between types that are still
unknown at that point is refused, because upstream may look for it earlier. -/
def function (g : Globals) (d : FnSig) (b : List Stmt) (fuel : Nat) : Except Refusal Decl := do
  let solution : M Unit := do
    let _ ← body g false d b fuel
    for t in (← get).conversions do
      let t ← match ← head t with | .nonzero t => head t | t => pure t
      if let .var _ := t then unsupported "a conversion between types that are not known"
    for t in (← get).lits do
      if let .var k ← head t then solve k .felt
  let (_, s) ← solution.run {}
  let (d, _) ← (body g true d b fuel).run { sub := s.sub }
  return d

/-- The declared type behind an item. -/
def typeDecl (g : Globals) (name : String) (attrs : List Attr) (isEnum : Bool)
    (members : List (String × Option TyS)) : M TypeDecl := do
  nameable name
  let derived := attrs.flatMap (·.args)
  for a in attrs do
    unless a.name = "derive" do unsupported s!"attribute `{a.name}`"
    if a.args.isEmpty then invalid "`derive` without a trait"
  for x in derived do
    unless x ∈ ["Copy", "Drop", "PartialEq"] do unsupported s!"`derive({x})`"
  unless derived.contains "Copy" && derived.contains "Drop" do
    unsupported "a type that does not derive both `Copy` and `Drop`"
  unless decide derived.Nodup do invalid "a trait derived twice"
  for m in members do nameable m.1
  unless decide ((members.map (·.1)).Nodup) do invalid s!"a member of `{name}` twice"
  let members ← members.mapM fun (x, t) => do
    return (x, ← match t with | none => pure T.unit | some t => annotation g t)
  return ⟨name, isEnum, members, derived.contains "PartialEq"⟩

/-- The traits of `core::num::traits` that a file can import. -/
def traits : List String := ["OverflowingAdd", "OverflowingSub", "OverflowingMul", "WrappingAdd",
  "WrappingSub", "WrappingMul", "WideMul", "Sqrt"]

/-- Names that the elaborator or the text of a macro resolves itself. A file cannot declare them
again. Cairo allows some of these declarations, and then the name means something else. -/
def taken : List String :=
  ["core", "assert", "panic", "Option", "Result", "NonZero", "DivRem", "felt252", "bool", "usize",
    "u256", "u512"] ++ traits ++ IntTy.all.map IntTy.name ++
    corelib.filterMap (·.1.getLast?)

/-- The traits, types and functions that a file imports. Every other import is refused. -/
def imports (u : SourceUnit) : M (List String) := do
  let one (path : List String) : M String := do
    match path with
    | ["core", "num", "traits", x] =>
        if x ∈ traits then return x else unsupported s!"`use core::num::traits::{x}`"
    | ["core", "integer", "u512"] => return "u512"
    | _ => match corelib.lookup path, path.getLast? with
      | some _, some x => return x
      | _, _ => unsupported s!"`use {"::".intercalate path}`"
  let found ← u.mapM fun
    | .use path => return [← one path]
    | .useMany path names _ => names.mapM fun x => one (path ++ [x])
    | _ => return []
  return found.flatten

/-- The names that a declaration adds to the file. `derive` adds an `impl` for each trait, with the
name of the type before that of the trait. -/
def declared : ItemS → List String
  | .struct as x _ _ | .enum as x _ _ => x :: (as.flatMap (·.args)).map (x ++ ·)
  | .fn _ _ x _ _ _ _ => [x]
  | .use .. | .useMany .. => []

/-- The declarations of a file. -/
def globals (u : SourceUnit) : M Globals := do
  let names := u.flatMap declared
  let imports ← imports u
  unless decide ((names ++ imports).Nodup) do invalid "a name declared twice"
  for x in names do if x ∈ taken then unsupported s!"a declaration of `{x}`"
  let shells := u.filterMap fun
    | .struct _ x _ _ => some (⟨x, false, [], false⟩ : TypeDecl)
    | .enum _ x _ _ => some ⟨x, true, [], false⟩
    | _ => none
  let types ← u.filterMapM fun
    | .struct as x fs _ => some <$> typeDecl { types := shells, imports } x as false (fs.map fun f => (f.1, some f.2))
    | .enum as x vs _ => some <$> typeDecl { types := shells, imports } x as true vs
    | _ => return none
  let g : Globals := { types, imports }
  -- A type that contains itself has no core type.
  let c : Ctx := { globals := g, final := true, out := .unit, vars := [], depth := 0 }
  for k in List.range types.length do let _ ← ty c (.user k)
  for d in types do
    if d.eq then for m in d.members do
      unless ← comparable g 60 m.2 do invalid s!"`derive(PartialEq)` on `{d.name}`"
  -- All bodies are in this one module. Visibility only affects callers outside it.
  let fns ← u.filterMapM fun
    | .fn _ as x ps _ out _ => do
        nameable x
        for a in as do
          unless a.name = "inline" do unsupported s!"attribute `{a.name}`"
          unless a.args ∈ [[], ["never"], ["always"]] do invalid "arguments of `inline`"
        if 1 < as.length then unsupported "two attributes on a function"
        for p in ps do nameable p.name
        unless decide ((ps.map (·.name)).Nodup) do invalid "a parameter name twice"
        let params ← ps.mapM fun p => return (p.how, p.name, ← annotation g p.ty)
        let out ← match out with | none => pure T.unit | some t => annotation g t
        return some (⟨x, params, out⟩ : FnSig)
    | _ => return none
  return { g with fns }

/-- The core program of a file. Functions keep their order. Upstream cannot inline a function on a
call cycle (`cairo-lang-lowering/src/inline/mod.rs:43`). -/
def program (u : SourceUnit) (fuel : Nat) : Except Refusal Program := do
  let (g, _) ← (globals u).run {}
  let bodies := u.filterMap fun | .fn _ as _ _ _ _ b => some (as, b) | _ => none
  let ds ← (g.fns.zip bodies).mapM fun (d, _, b) => function g d b fuel
  let P := ds.zipIdx.map fun (d, k) => { d with site := Program.cyclic ds k }
  for (d, as, _) in P.zip bodies do
    if d.site && as.any (·.args = ["always"]) then
      -- Upstream does not count calls that it never reaches, so some of these files are legal.
      throw (.unsupported "`inline(always)` on a function that may call itself")
  return P

end HairyCairoSpec.Cairo.Elab
