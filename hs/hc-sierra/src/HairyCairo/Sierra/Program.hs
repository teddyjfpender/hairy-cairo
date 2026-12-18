-- | A Sierra program, as upstream's versioned JSON describes it
-- (@cairo-lang-sierra-2.19.6/src/program.rs@, cited, not copied). Identifiers compare by number
-- only; debug names are kept separately, for messages.
module HairyCairo.Sierra.Program
  ( TypeId (..)
  , LibfuncId (..)
  , FunctionId (..)
  , VarId (..)
  , UserTypeId (..)
  , GenericArg (..)
  , LongId (..)
  , TypeInfo (..)
  , TypeDecl (..)
  , LibfuncDecl (..)
  , BranchTarget (..)
  , BranchInfo (..)
  , Invocation (..)
  , Statement (..)
  , Function (..)
  , Names (..)
  , Program (..)
  , statementAt
  , nextStatement
  , typeName
  , libfuncName
  , functionName
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Sequence (Seq)
import qualified Data.Sequence as Seq

-- | A concrete type.
newtype TypeId = TypeId Integer
  deriving stock (Eq, Ord, Show)

-- | A concrete libfunc.
newtype LibfuncId = LibfuncId Integer
  deriving stock (Eq, Ord, Show)

-- | A user function.
newtype FunctionId = FunctionId Integer
  deriving stock (Eq, Ord, Show)

-- | A Sierra variable.
newtype VarId = VarId Integer
  deriving stock (Eq, Ord, Show)

-- | A user type (a struct or enum name hash).
newtype UserTypeId = UserTypeId Integer
  deriving stock (Eq, Ord, Show)

-- | A generic argument of a type or libfunc.
data GenericArg
  = ArgType !TypeId
  | ArgValue !Integer
  | ArgUserType !UserTypeId
  | ArgUserFunc !FunctionId
  | ArgLibfunc !LibfuncId
  deriving stock (Eq, Ord, Show)

-- | A generic id with its arguments, e.g. @Array<felt252>@.
data LongId = LongId
  { longGeneric :: !String
  , longArgs :: ![GenericArg]
  }
  deriving stock (Eq, Ord, Show)

-- | The properties a type declaration declares.
data TypeInfo = TypeInfo
  { infoStorable :: !Bool
  , infoDroppable :: !Bool
  , infoDuplicatable :: !Bool
  , infoZeroSized :: !Bool
  }
  deriving stock (Eq, Show)

-- | @type id = long_id;@
data TypeDecl = TypeDecl
  { tdId :: !TypeId
  , tdLong :: !LongId
  , tdInfo :: !(Maybe TypeInfo)
  }
  deriving stock (Eq, Show)

-- | @libfunc id = long_id;@
data LibfuncDecl = LibfuncDecl
  { ldId :: !LibfuncId
  , ldLong :: !LongId
  }
  deriving stock (Eq, Show)

-- | Where a branch continues.
data BranchTarget = Fallthrough | ToStatement !Int
  deriving stock (Eq, Show)

-- | One branch of an invocation.
data BranchInfo = BranchInfo
  { biTarget :: !BranchTarget
  , biResults :: ![VarId]
  }
  deriving stock (Eq, Show)

-- | @libfunc(args) { branches }@
data Invocation = Invocation
  { invLibfunc :: !LibfuncId
  , invArgs :: ![VarId]
  , invBranches :: ![BranchInfo]
  }
  deriving stock (Eq, Show)

-- | A statement.
data Statement
  = Invoke !Invocation
  | Return ![VarId]
  deriving stock (Eq, Show)

-- | A user function.
data Function = Function
  { fnId :: !FunctionId
  , fnParamTypes :: ![TypeId]
  , fnRetTypes :: ![TypeId]
  , fnParams :: ![(VarId, TypeId)]
  , fnEntry :: !Int
  }
  deriving stock (Eq, Show)

-- | Debug names, for messages only.
data Names = Names
  { namesTypes :: !(Map TypeId String)
  , namesLibfuncs :: !(Map LibfuncId String)
  , namesFunctions :: !(Map FunctionId String)
  , namesUserTypes :: !(Map UserTypeId String)
  , namesVars :: !(Map VarId String)
  }
  deriving stock (Eq, Show)

-- | A whole program.
data Program = Program
  { progTypes :: ![TypeDecl]
  , progLibfuncs :: ![LibfuncDecl]
  , progStatements :: !(Seq Statement)
  , progFunctions :: ![Function]
  , progNames :: !Names
  }
  deriving stock (Eq, Show)

-- | The statement at an index.
statementAt :: Program -> Int -> Maybe Statement
statementAt p i = Seq.lookup i (progStatements p)

-- | Where a branch of the statement at @idx@ goes.
nextStatement :: Int -> BranchTarget -> Int
nextStatement idx = \case
  Fallthrough -> idx + 1
  ToStatement n -> n

nameOr :: Ord k => (k -> String) -> Map k String -> k -> String
nameOr fallback m k = Map.findWithDefault (fallback k) k m

-- | A type's debug name, or its number.
typeName :: Program -> TypeId -> String
typeName p = nameOr (\(TypeId n) -> "#" <> show n) (namesTypes (progNames p))

-- | A libfunc's debug name, or its number.
libfuncName :: Program -> LibfuncId -> String
libfuncName p = nameOr (\(LibfuncId n) -> "#" <> show n) (namesLibfuncs (progNames p))

-- | A function's debug name, or its number.
functionName :: Program -> FunctionId -> String
functionName p = nameOr (\(FunctionId n) -> "#" <> show n) (namesFunctions (progNames p))
