-- | Operator syntax and explicit calls to the corresponding standard
-- traits share witness selection. An implementation is chosen from source
-- types before erasing scopes and introducing Sierra primitives.
module HairyCairo.Front.Typecheck.Operator
  ( unary, binary, indexValue, explicit, checkConstantEquality
  ) where

import Control.Monad (forM_, unless, when)
import Data.List (find)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, maybeToList)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Resolve.Operator (Kind (..), Op)
import HairyCairo.Front.Resolve.Operator qualified as O
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Builtin (borrow, builtin, intrinsic)
import HairyCairo.Front.Typecheck.Builtin.Signature (checkArgs)
import HairyCairo.Front.Typecheck.DerivedEq qualified as DerivedEq
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Projection qualified as Projection
import HairyCairo.Front.Typecheck.Traits qualified as Traits
import HairyCairo.Front.Types

data Style = Syntax | Explicit [Ty]

unary :: Env -> Span -> S.UnaryOp -> Expr -> TC Expr
unary env sp op x = case O.unary op of
  Just descriptor -> invoke env sp Syntax descriptor [x]
  Nothing -> semError sp "invalid unary trait operator"

binary :: Env -> Span -> S.BinaryOp -> Expr -> Expr -> TC Expr
binary env sp op x y = case O.binary op of
  Just descriptor -> invoke env sp Syntax descriptor [x,y]
  Nothing -> case O.assignment op of
    Just descriptor -> invoke env sp Syntax descriptor [x,y]
    Nothing -> outside sp ("binary operator " <> decimal op)

-- An explicit trait call names its generic type arguments on the trait
-- segment. Named arguments and reference markers remain mandatory here.
explicit :: Env -> Span -> QualName -> S.Path Span -> [S.Arg Span] -> [Expr] -> Maybe (TC Expr)
explicit env sp q path raw values
  | QualName ["core","cmp",name] <- q, name `elem` ["min","max","minmax"] = Just $ do
      checkArgs sp [("a",False),("b",False)] raw
      case values of
        [a,b] -> do
          let t = exprTy a
          unify sp t (exprTy b)
          case genericArgs path of
            [] -> pure ()
            [arg] -> parseType env arg >>= unify sp t
            _ -> semError sp "E2163: too many comparison type arguments"
          require sp "Drop" [t]
          require sp "Copy" [t]
          -- Bind both operands before comparing. User functions may
          -- update state and must each run once, in argument order.
          i <- newVar
          j <- newVar
          let x = Expr t sp (EVar i)
              y = Expr t sp (EVar j)
              ordered lo hi = case name of
                "min" -> lo
                "max" -> hi
                _ -> Expr (TyTuple [t,t]) sp (ETuple [lo,hi])
          cond <- binary env sp S.BGT x y
          let out = exprTy (ordered x y)
              selected = Expr out sp (EIf cond (ordered y x) (ordered x y))
          pure (Expr out sp (ELet (PBind i) a (Expr out sp (ELet (PBind j) b selected))))
        _ -> semError sp "E2030: expected two comparison arguments"
explicit env sp q path raw values = do
  op <- O.named q
  pure $ do
    case reverse (S.pathSegments path) of
      S.Segment _ _ (Just _) : _ -> semError sp "the operator method takes no generic arguments"
      _ -> pure ()
    let decl = lookupTrait (index env) (O.owner op)
    case decl of
      Just (Definition _ (S.ItemTrait _ _ _ _ _ members') _) ->
        case find ((== O.method op) . traitItemName) (fromMaybe [] members') of
          Just (S.TraitFunction _ _ fn _) -> do
            unless (length raw == length (S.fnParams fn)) (semError sp "incorrect operator argument count")
            forM_ (zip (S.fnParams fn) raw) $ \(S.Param _ mods expected _, S.Arg at written clause) -> do
              let named n = unless (S.identText expected == S.identText n)
                    (semError at ("expected argument " <> S.identText expected))
              unless ((S.ModRef `elem` mods) == (S.ModRef `elem` written))
                (semError at "incorrect ref modifier")
              case clause of
                S.ArgNamed _ name _ -> named name
                S.ArgFieldInitShorthand _ name -> named name
                _ -> pure ()
          _ -> semError sp "unknown operator method"
      _ -> semError sp "unknown operator trait"
    types <- traverse (parseType env) (genericArgs path)
    invoke env sp (Explicit types) op values

constrain :: Span -> Style -> [Ty] -> TC ()
constrain sp (Explicit types) expected
  | not (null types) = unifyList sp types expected
constrain _ _ _ = pure ()

invoke :: Env -> Span -> Style -> Op -> [Expr] -> TC Expr
invoke env sp style op args = case (O.kind op, args) of
  (Unary, [x]) -> do
    constrain sp style [exprTy x]
    t <- walk (exprTy x)
    apply [t] t args args
  (Assignment, [x,y]) -> do
    constrain sp style [exprTy x, exprTy y]
    t <- walk (exprTy x)
    u <- walk (exprTy y)
    delayed <- stringHole t
    selected <- if delayed then pure Nothing else lookupImpl [t,u]
    case selected of
      Nothing -> Projection.assign env sp (Projection.asValue x) y $ Just $ \a b -> do
        if delayed then do
          unless (O.intrinsic op == "add") (missing sp op [t,u])
          unify sp (exprTy b) (Named "ByteArray")
        else unify sp (exprTy a) (exprTy b)
        pure (intrinsic sp (if (delayed || t == Named "ByteArray") && O.intrinsic op == "add"
                            then "byte_array_add" else O.intrinsic op) (exprTy a) [a,b])
      Just impl -> do
        lhs <- reference x
        concrete env sp op impl unit [lhs,y]
  (IndexView, [x,y]) -> subscript env sp style [op] x y
  (IndexMut, [x,y]) -> subscript env sp style [op] x y
  (_, [x,y]) -> do
    unify sp (exprTy x) (exprTy y)
    t <- walk (exprTy x)
    case O.kind op of
      Equality -> do
        case style of
          Explicit _ | t == peel t -> semError sp "PartialEq methods expect snapshots"
          _ -> pure ()
        let (carrier, borrowed) = case style of
              Explicit _ -> (peel t, args)
              Syntax -> (t, map borrow args)
        constrain sp style [carrier]
        case carrier of
          TySnapshot _ -> do
            -- The snapshot blanket implementation forwards equality to the
            -- underlying type. Its default ne negates that eq, even if the
            -- underlying type supplies a separate ne override.
            -- Preserve the outer permission check even when the underlying
            -- implementation itself declares a const method.
            when (checkConstantArguments env) (requireConstEquality sp [GType carrier])
            let strip e = case exprKind e of
                  ESnapshot x' -> x'
                  _ -> Expr carrier sp (EDesnap e)
                eq = fromMaybe op (O.binary S.BEqEq)
            same <- invoke forwardedEnv sp (Explicit []) eq (map strip borrowed)
            pure (if O.method op == "ne" then intrinsic sp "not" bool [same] else same)
          _ -> apply [carrier] bool borrowed args
      Ordering | TySnapshot item <- t -> do
        constrain sp style [t]
        require sp "Copy" [item]
        let values = [Expr item sp (EDesnap a) | a <- args]
        apply [item] bool values values
      k -> do
        constrain sp style [t]
        apply [t] (if k == Ordering then bool else t) args args
  _ -> semError sp "incorrect operator argument count"
  where
    -- An expansion introduced by a core forwarder did not appear as a
    -- direct source call. Only 2.22 checks its inner arguments as well.
    forwardedEnv = env {inConstant = checkConstantArguments env}
    reference value
      | Projection.isReference value = pure value
      | otherwise = Projection.mutableRef env value
    apply declared output inputs primitive = do
      -- Select the representation without resolving the source literal.
      -- A later return type can still fix a concatenation's result, while
      -- comparing two unannotated strings leaves both types unresolved.
      types <- case declared of
        [t] -> do
          delayed <- stringHole t
          pure (if delayed then [Named "ByteArray"] else declared)
        _ -> pure declared
      selected <- lookupImpl types
      when (inConstant env) $ case selected of
        Just (GImpl (QualName ns) _)
          | Just (Definition _ (S.ItemFunction _ _ _ fn _) _) <-
              Map.lookup (QualName (ns <> [O.method op])) (items (index env))
          , S.fnConst fn -> pure ()
        _ | O.kind op == Equality && checkConstantArguments env ->
              requireConstEquality sp (map GType types <> maybeToList selected)
        Just (GImpl (QualName ns) _) | take 1 ns /= ["core"] -> nonConstant sp
        _ -> pure ()
      case selected of
        Just impl -> concrete env sp op impl output inputs
        Nothing | types == [Named "ByteArray"], O.kind op == Equality ->
          let same = intrinsic sp "byte_array_equal" bool inputs
          in pure (if O.method op == "ne" then intrinsic sp "not" bool [same] else same)
        Nothing | types == [Named "ByteArray"], O.intrinsic op == "add" ->
          pure (intrinsic sp "byte_array_add" output primitive)
        Nothing | O.kind op == Equality, [carrier] <- types, [a,b] <- inputs
                , let program = Traits.programFor env
                , not (derivedTrait program "PartialEq" carrier) -> do
          let eq = fromMaybe op (O.binary S.BEqEq)
              child x y = invoke forwardedEnv sp (Explicit []) eq [x,y]
          same <- DerivedEq.compareAggregate program sp carrier a b child
          pure (if O.method op == "ne" then intrinsic sp "not" bool [same] else same)
        Nothing -> pure (intrinsic sp (O.intrinsic op) output primitive)
    lookupImpl types
      -- A literal may acquire its type only from the result or a later
      -- statement. Avoid allowing an unrelated impl to determine its type.
      | all unresolved types = require sp (O.trait op) types >> pure Nothing
      | otherwise = Traits.operatorImpl env sp [op] types >>= \case
          Just (_, GImpl q _) | q == O.owner op -> pure Nothing
          Just (_, impl) -> pure (Just impl)
          Nothing -> missing sp op types
    unresolved TyVar {} = True
    unresolved _ = False

-- A core wrapper can forward a comparison to a user method. Check the
-- resolved type arguments before specializing or short-circuiting a branch.
-- See cairo-lang-semantic/src/items/constant.rs and cairo#10394.
checkConstantEquality :: Env -> Span -> [GenericArgC] -> TC ()
checkConstantEquality env sp args = unless (all argument args) (nonConstant sp)
  where
    allowed = \case
      TyCon q params -> (core q || builtinType q params) && all argument params
      TyTuple fields -> all allowed fields
      TySnapshot item -> allowed item
      TyFixedArray item _ -> allowed item
      TyClosure {} -> False
      TyVar {} -> False
    -- Some canonical constructors are introduced by typeApplication directly.
    -- An unknown name cannot acquire permission from an absent declaration.
    builtinType q@(QualName [n]) params = Map.notMember q (declarations env) && case (n,params) of
      ("BoundedInt",[GConst (ConstInt _),GConst (ConstInt _)]) -> True
      ("EthAddress",[]) -> True
      (_, [GType _]) | n `elem` ["Range","RangeInclusive","RangeIterator"] -> True
      _ -> intrinsicArity n == Just (length params) && all isType params
    builtinType _ _ = False
    isType (GType _) = True
    isType _ = False
    argument = \case
      GType t -> allowed t
      GConst _ -> True
      GImpl q params -> core q && all argument params
      GImplVar {} -> False
    core q = take 1 (itemScope q) == ["core"]

concrete :: Env -> Span -> Op -> GenericArgC -> Ty -> [Expr] -> TC Expr
concrete env sp op (GImpl (QualName ns) gs) output args = do
  let current = QualName (ns <> [O.method op])
      member = if O.kind op == Assignment && Map.notMember current (items (index env))
        then QualName (ns <> [O.legacyMethod op]) else current
      call = Expr output sp (ECall (CallFn member gs) args)
  Projection.projectCall env call
concrete env sp op (GImplVar witness) output args =
  Projection.projectCall env (Expr output sp (ECall (CallImplVar witness (O.method op) []) args))
concrete _ sp _ _ _ _ = semError sp "operator did not resolve to a concrete implementation"

missing :: Span -> Op -> [Ty] -> TC a
missing sp op types = semError sp ("no implementation of " <> nameText (O.owner op) <> genericName (map GType types))

indexValue :: Env -> Span -> Expr -> Expr -> TC Expr
indexValue env sp = subscript env sp Syntax O.indexing

subscript :: Env -> Span -> Style -> [Op] -> Expr -> Expr -> TC Expr
subscript env sp style choices collection key = do
  t <- walk (exprTy collection)
  let carrier = peel t
      viewable op = t == carrier || O.kind op == IndexView
      candidates = filter viewable choices
  constrain sp style [carrier, exprTy key]
  deferred <- stringHole carrier
  when deferred (semError sp "E2139: ambiguous indexing of an untyped string literal")
  indexType <- walk (exprTy key)
  selected <- Traits.operatorImpl env sp candidates [carrier,indexType]
  case selected of
    Just (op, impl) -> do
      receiver <- case O.kind op of
        IndexView -> do
          case style of
            Explicit _ -> when (t == carrier) (semError sp "IndexView requires a snapshot")
            Syntax -> pure ()
          pure (if t == carrier then borrow collection else collection)
        _ | Projection.isReference collection -> pure collection
          | otherwise -> Projection.mutableRef env collection
      output <- Traits.projection env sp impl "Target"
      concrete env sp op impl output [receiver,key]
    Nothing | not (any ((== IndexView) . O.kind) candidates) ->
      semError sp ("no mutable indexing implementation for " <> tyName t)
    Nothing -> case carrier of
      App "Array" _ -> builtIn
      App "Span" _ -> builtIn
      Named "bytes31" -> builtIn
      Named "ByteArray" -> do
        value <- builtIn
        message <- number sp felt (shortString "Index out of bounds")
        builtin env sp (QualName ["expect"]) [] [value, message]
      TyVar {} -> builtIn
      _ -> semError sp ("no indexing implementation for " <> tyName t)
  where
    builtIn = do
      case style of
        Explicit _ -> do
          ty <- walk (exprTy collection)
          when (ty == peel ty) (semError sp "IndexView requires a snapshot")
        Syntax -> pure ()
      builtin env sp (QualName ["at"]) [] [collection,key]
