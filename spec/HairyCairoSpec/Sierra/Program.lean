/-! # Sierra programs

The abstract syntax of a Sierra program, following upstream
`cairo-lang-sierra-2.22.0/src/program.rs`. Identifiers are kept as strings (debug names); the
numeric ids upstream also carries are a serialisation detail.
-/

namespace HairyCairoSpec.Sierra

/-- A concrete type identifier. -/
abbrev TypeId := String
/-- A concrete libfunc identifier. -/
abbrev LibfuncId := String
/-- A generic libfunc identifier, e.g. `felt252_add`; the key into `libfuncs/`. -/
abbrev GenericLibfuncId := String
/-- A function identifier. -/
abbrev FunctionId := String
/-- A variable identifier. -/
abbrev VarId := Nat
/-- A statement index. -/
abbrev StatementIdx := Nat

/-- A generic argument to a type or libfunc. -/
inductive GenericArg where
  /-- A concrete type. -/
  | type (id : TypeId)
  /-- An integer value. -/
  | value (v : Int)
  /-- A user type (struct or enum) name. -/
  | userType (name : String)
  /-- A libfunc. -/
  | libfunc (id : LibfuncId)
  /-- A user function. -/
  | userFunc (id : FunctionId)
  deriving Repr, DecidableEq

/-- `type <id> = <generic>; <args>`. -/
structure TypeDeclaration where
  /-- Concrete id. -/
  id : TypeId
  /-- Generic type id, e.g. `felt252`, `u32`, `BoundedInt`. -/
  genericId : String
  /-- Generic arguments. -/
  args : List GenericArg
  deriving Repr

/-- `libfunc <id> = <generic><args>`. -/
structure LibfuncDeclaration where
  /-- Concrete id. -/
  id : LibfuncId
  /-- Generic id. -/
  genericId : GenericLibfuncId
  /-- Generic arguments. -/
  args : List GenericArg
  deriving Repr

/-- Where a branch continues. -/
inductive BranchTarget where
  /-- The next statement. -/
  | fallthrough
  /-- A given statement. -/
  | statement (idx : StatementIdx)
  deriving Repr, DecidableEq

/-- One branch of an invocation. -/
structure BranchInfo where
  /-- Continuation. -/
  target : BranchTarget
  /-- Variables bound on this branch. -/
  results : List VarId
  deriving Repr

/-- A statement. -/
inductive Statement where
  /-- `libfunc(args) { branch ... }`. -/
  | invocation (libfunc : LibfuncId) (args : List VarId) (branches : List BranchInfo)
  /-- `return(vars)`. -/
  | ret (vars : List VarId)
  deriving Repr

/-- A user function: signature and entry point. -/
structure Function where
  /-- Function id. -/
  id : FunctionId
  /-- Parameter variables and their types. -/
  params : List (VarId × TypeId)
  /-- Return types. -/
  retTypes : List TypeId
  /-- Entry statement. -/
  entry : StatementIdx
  deriving Repr

/-- A Sierra program. -/
structure Program where
  /-- Type declarations. -/
  types : List TypeDeclaration
  /-- Libfunc declarations. -/
  libfuncs : List LibfuncDeclaration
  /-- Statements; index is the statement id. -/
  statements : Array Statement
  /-- Functions. -/
  funcs : List Function
  deriving Repr

end HairyCairoSpec.Sierra
