-- | Typed Core building blocks for Cairo's Iterator protocol. Each driver
-- implements a single mutable next step. Building a consumer does not
-- materialize the sequence or inspect items beyond its stopping point.
module HairyCairo.Front.Typecheck.Iterator.Core
  ( Driver (..), value, ref, bind, store, after, pack, tuple, empty, truth
  , some, none, choice, matchSome, breakWith, stored, consume, seek, guardStep
  ) where

import HairyCairo.Front.Core
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Types

data Driver = Driver
  { element :: Ty
  , step :: VarId -> TC Expr
  }

value, ref :: Span -> Ty -> VarId -> Expr
value sp t = Expr t sp . EVar
ref sp t = Expr t sp . ERef

bind :: Span -> VarId -> Expr -> Expr -> Expr
bind sp v rhs body = Expr (exprTy body) sp (ELet (PBind v) rhs body)

store :: Span -> VarId -> Expr -> Expr
store sp v = Expr unit sp . EAssign v

after :: Span -> Expr -> Expr -> Expr
after sp action body = Expr (exprTy body) sp (ESeq action body)

pack :: Span -> Ty -> [Expr] -> Expr
pack sp t = Expr t sp . EConstruct (QualName [tyName t])

tuple :: Span -> [Expr] -> Expr
tuple sp xs = Expr (TyTuple (map exprTy xs)) sp (ETuple xs)

empty :: Span -> Expr
empty sp = tuple sp []

truth :: Span -> Bool -> Expr
truth sp yes = Expr bool sp (EEnumVariant (QualName ["bool"]) (if yes then 1 else 0) (empty sp))

some :: Span -> Expr -> Expr
some sp x = Expr (option (exprTy x)) sp (EEnumVariant (QualName ["Option"]) 0 x)

none :: Span -> Ty -> Expr
none sp item = Expr (option item) sp (EEnumVariant (QualName ["Option"]) 1 (empty sp))

choice :: Span -> Expr -> Expr -> Expr -> Expr
choice sp cond yes no = Expr (if exprTy yes == never then exprTy no else exprTy yes) sp (EIf cond yes no)

matchSome :: Span -> Expr -> VarId -> Expr -> Expr -> Expr
matchSome sp input v yes no =
  let tag = QualName ["Option"]
      arms = [ MatchArmC (PVariant tag 0 (PBind v)) yes, MatchArmC (PVariant tag 1 PWild) no ]
  in Expr (if exprTy yes == never then exprTy no else exprTy yes) sp (EMatch input arms)

breakWith :: Span -> Expr -> Expr
breakWith sp x = Expr never sp (EBreak (Just x))

-- Unpack a wrapper, compute exactly one result, then restore all fields
-- before returning. The inner iterator can be linear or updated by ref.
stored :: Span -> Ty -> VarId -> [Ty] -> ([VarId] -> TC Expr) -> TC Expr
stored sp t owner fields build = do
  vars <- traverse (const newVar) fields
  action <- build vars
  out <- newVar
  let pat = PStruct (QualName [tyName t]) (map PBind vars)
      putBack = store sp owner (pack sp t (zipWith (value sp) fields vars))
      ret = after sp putBack (value sp (exprTy action) out)
  pure (Expr (exprTy action) sp (ELet pat (value sp t owner) (bind sp out action ret)))

-- A loop can stop with a result on Some (short circuit) or on exhaustion.
consume :: Span -> Driver -> VarId -> Expr -> (Expr -> TC Expr) -> TC Expr
consume sp driver owner exhausted body = do
  item <- newVar
  input <- step driver owner
  action <- body (value sp (element driver) item)
  let stop = breakWith sp exhausted
      match = matchSome sp input item action stop
  pure (Expr (exprTy exhausted) sp (ELoop match))

-- find and the filter adapter share the same stopping behavior. The item
-- remains owned until after evaluating the borrowed predicate.
seek :: Span -> Driver -> VarId -> (Expr -> TC Expr) -> TC Expr
seek sp driver owner test = consume sp driver owner (none sp (element driver)) $ \x -> do
  ok <- test x
  pure (choice sp ok (breakWith sp (some sp x)) (empty sp))

guardStep :: Span -> Driver -> VarId -> Ty -> (Expr -> TC Expr) -> TC Expr
guardStep sp driver owner output body = do
  v <- newVar
  input <- step driver owner
  action <- body (value sp (element driver) v)
  pure (matchSome sp input v action (none sp output))
