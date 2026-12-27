-- | Core: the resolved, typed, trait-resolved and monomorphisable IR the semantic stage produces
-- (docs/spec/15-front-end.md §15.3). Seeded by fe-syntax as a skeleton; owned and extended by
-- fe-sem. Names are fully qualified, every expression carries its type, every method call and
-- operator is a call to a concrete impl function or an impl parameter, loops and panics are
-- still structured (Lower removes them).
module HairyCairo.Front.Core
  ( QualName (..)
  , VarId (..)
  , TyVarId (..)
  , ImplVarId (..)
  , Ty (..)
  , ConstValue (..)
  , GenericArgC (..)
  , Callee (..)
  , Expr (..)
  , ExprKind (..)
  , Pattern (..)
  , MatchArmC (..)
  , Param (..)
  , InlinePolicy (..)
  , FnDecl (..)
  , TypeDecl (..)
  , Marker (..)
  , Program (..)
  , snapshotOf
  ) where

import Data.Map.Strict (Map)
import Data.Set (Set)
import Data.Text (Text)
import HairyCairo.Front.Syntax (Span)

-- | A fully qualified item name, e.g. @["core","array","ArrayImpl","append"]@.
newtype QualName = QualName [Text]
  deriving stock (Eq, Ord, Show)

-- | A local variable.
newtype VarId = VarId Int
  deriving stock (Eq, Ord, Show)

-- | A generic type parameter of the enclosing item.
newtype TyVarId = TyVarId Int
  deriving stock (Eq, Ord, Show)

-- | A generic impl parameter of the enclosing item.
newtype ImplVarId = ImplVarId Int
  deriving stock (Eq, Ord, Show)

-- | Types.
data Ty
  = -- | A struct, enum or extern type applied to generic arguments.
    TyCon QualName [GenericArgC]
  | TyTuple [Ty]
  | TySnapshot Ty
  | TyFixedArray Ty Integer
  | TyClosure QualName [Ty]
  | TyVar TyVarId
  deriving stock (Eq, Ord, Show)

-- | A constant generic argument or literal value.
data ConstValue = ConstInt Integer | ConstBool Bool
  deriving stock (Eq, Ord, Show)

-- | A generic argument after resolution.
data GenericArgC = GType Ty | GConst ConstValue | GImpl QualName [GenericArgC] | GImplVar ImplVarId
  deriving stock (Eq, Ord, Show)

-- | What a call invokes.
data Callee
  = -- | A user or corelib function (free, or an impl's function).
    CallFn QualName [GenericArgC]
  | -- | A user function paid with the final, linear coupon argument.
    -- Its regular parameters and return signature are unchanged.
    CallCoupon QualName [GenericArgC]
  | -- | An extern function (a libfunc).
    CallExtern QualName [GenericArgC]
  | -- | A trait function through a generic impl parameter.
    CallImplVar ImplVarId Text [GenericArgC]
  deriving stock (Eq, Show)

-- | A typed expression.
data Expr = Expr {exprTy :: Ty, exprSpan :: Span, exprKind :: ExprKind}
  deriving stock (Eq, Show)

-- | Expression forms.
data ExprKind
  = EVar VarId
  | ERef VarId
  | ELit Integer
  | ELet Pattern Expr Expr
  | ESeq Expr Expr
  | ECall Callee [Expr]
  | EConstruct QualName [Expr]
  | EIntrinsic Text [GenericArgC] [Expr]
  | EEnumVariant QualName Int Expr
  | ETuple [Expr]
  | EMember Expr Int
  | EMatch Expr [MatchArmC]
  | EIf Expr Expr Expr
  | ELoop Expr
  | EBreak (Maybe Expr)
  | EContinue
  | EReturn Expr
  | EAssign VarId Expr
  | ESnapshot Expr
  | EDesnap Expr
  | EPanic Expr
  deriving stock (Eq, Show)

-- | A snapshot of a value. A snapshot of what is behind a snapshot is that snapshot, and
-- nothing is copied.
snapshotOf :: Expr -> Expr
snapshotOf e = case exprKind e of
  EDesnap x | exprTy x == ty -> x
  _ -> Expr ty (exprSpan e) (ESnapshot e)
  where ty = TySnapshot (exprTy e)

-- | Resolved patterns.
data Pattern
  = PBind VarId
  | PWild
  | PTuple [Pattern]
  | PStruct QualName [Pattern]
  | PVariant QualName Int Pattern
  | PLit Integer
  deriving stock (Eq, Show)

-- | A match arm.
data MatchArmC = MatchArmC Pattern Expr
  deriving stock (Eq, Show)

-- | A function parameter (@ref@ parameters are returned implicitly; Lower makes that explicit).
data Param = Param {paramVar :: VarId, paramTy :: Ty, paramRef :: Bool}
  deriving stock (Eq, Show)

-- | User policy survives monomorphisation, including generic methods.
data InlinePolicy = InlineDefault | InlineHint | InlineAlways | InlineNever
  deriving stock (Eq, Show)

-- | A function definition.
data FnDecl = FnDecl
  { fnName :: QualName
  , fnTyParams :: [TyVarId]
  , fnImplParams :: [(ImplVarId, QualName, [GenericArgC])]
  , fnParams :: [Param]
  -- | A loop returns changed captures in order of first write. An empty
  -- list keeps the declaration order of ordinary reference parameters.
  , fnRefOrder :: [VarId]
  -- | Fully qualified debug names of source loops, by their original spans.
  , fnLoopLabels :: Map Span Text
  , fnReturn :: Ty
  , fnImplicits :: [Ty]
  , fnNoPanic :: Bool
  , fnInline :: InlinePolicy
  , fnBody :: Expr
  }
  deriving stock (Eq, Show)

-- | Type definitions.
data TypeDecl
  = StructDecl QualName [TyVarId] [(Text, Ty)]
  | EnumDecl QualName [TyVarId] [(Text, Ty)]
  | ExternTypeDecl QualName [TyVarId]
  deriving stock (Eq, Show)

-- | A checked Copy or Drop impl. Variables in the target and constraints
-- are bound independently in each rule, as in a generic type declaration.
data Marker = Marker Text Ty [(Text,Ty)]
  deriving stock (Eq, Show)

-- | A whole program.
data Program = Program
  { progTypes :: Map QualName TypeDecl
  , progDerives :: Map QualName (Set Text)
  , progFns :: [FnDecl]
  , progRoots :: [QualName] -- ^ Non-generic free functions in source order.
  , progMarkers :: [Marker]
  }
  deriving stock (Eq, Show)
