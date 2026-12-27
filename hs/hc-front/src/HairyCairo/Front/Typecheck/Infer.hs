-- | Inference variables are scoped to a monomorphic function instance.
-- Numeric defaults are delayed until all uses, including loop bodies and
-- later statements, have constrained the corresponding binding.
module HairyCairo.Front.Typecheck.Infer
  ( TC, Env (..), Binding (..), Closure (..), Obligation (..)
  , initial, runTC, runTCWarned, warn, freshType, newVar, walk, unify, close, defaultNumbers
  , collectionType, deferredReason, resolveDeferred, stringLiteral, stringHole
  , number, numericHole, require, obligations, withSpan, parseType, genericArgs, argExpr
  , nonConstant, requireConstEquality
  , constInteger, literal, lookupName, paramsOf, bindGenerics
  , resolveTypes, typeParamNames, ctor, intrinsicArity, unifyList, typeApplication, syntax
  , argumentNames, parentImpl, projectedBindings, bindFunctionArgs, bindImplPath
  , setClosureOwner, registerClosure, localFunctions
  ) where

import Control.Monad (forM, forM_, unless, when, zipWithM_)
import Control.Monad.Except (liftEither)
import Control.Monad.State.Strict (StateT, evalStateT, gets, modify', runStateT)
import Data.Bifunctor (first)
import Data.ByteString qualified as BS
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as Utf8
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Parser (SyntaxError (..))
import HairyCairo.Front.Resolve
import HairyCairo.Front.Resolve.Function qualified as Function
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Syntax.Literal (decodeNumber, decodeString)
import HairyCairo.Front.Types

data Binding = Binding VarId Ty Bool

data Closure = Closure
  { closureName :: QualName
  , closureSite :: Span
  , closureCaptures :: [Param]
  , closureInputs :: [Param]
  , closureOutput :: Ty
  , closureBody :: Expr
  }

data Env = Env
  { index :: Index
  , declarations :: Map QualName TypeDecl
  , scope :: [Text]
  , locals :: Map Text Binding
  , generics :: Map Text GenericArgC
  , closures :: Map Text Closure
  , returnType :: Ty
  , declaredNopanic :: Bool
  , abstractBody :: Bool
  , loopType :: Maybe Ty
  , opened :: Map Text [Text]
  , expanding :: [QualName]
  , assumptions :: [(QualName, [GenericArgC])]
  , boundTraits :: Set.Set QualName
  , functionBounds :: [Function.Bound]
  , activeFeatures :: Set.Set Text
  , inConstant :: Bool
  }

initial :: Index -> Env
initial table = Env table mempty (root table) mempty mempty mempty unit False False Nothing mempty [] [] mempty [] Set.empty False

data Obligation
  = Obligation Span Text [Ty]
  | ConstEquality Span [GenericArgC]

data Deferred = StringValue | FromIterator Ty

deferredLabel :: Deferred -> Text
deferredLabel StringValue = "string literal"
deferredLabel (FromIterator _) = "Iterator::collect"

data Infer = Infer
  { counter :: !Int
  , links :: !(Map TyVarId Ty)
  , numeric :: ![(Span, Ty, Integer)]
  , pending :: ![Obligation]
  , deferred :: ![(Span,Ty,Deferred)]
  , ownerName :: !QualName
  , lifted :: ![Closure]
  , warned :: ![FrontError]
  }

type TC = StateT Infer (Either FrontError)

start :: Infer
start = Infer 0 mempty [] [] [] (QualName []) [] []

runTC :: TC a -> Either FrontError a
runTC m = evalStateT m start

-- | Also return the warnings in source order.
runTCWarned :: TC a -> Either FrontError (a, [FrontError])
runTCWarned m = fmap (reverse . warned) <$> runStateT m start

-- | A finding that the official compiler reports as a warning. The caller has
-- to leave the program in a state that the later stages accept. The core library
-- is not the user's code.
warn :: Env -> Span -> Text -> TC ()
warn env sp message = unless (take 1 (scope env) == ["core"]) $
  modify' (\s -> s {warned = located (index env) (scope env) (warning sp message) : warned s})

setClosureOwner :: QualName -> TC ()
setClosureOwner q = modify' (\s -> s {ownerName = q})

registerClosure :: Span -> [Param] -> [Param] -> Ty -> Expr -> TC Closure
registerClosure sp captured params ret body = do
  owner <- gets ownerName
  i <- fresh
  let name = QualName [nameText owner <> "[closure" <> decimal i <> "]"]
      closure = Closure name sp captured params ret body
  modify' (\s -> s {lifted = closure : lifted s})
  pure closure

localFunctions :: TC [Closure]
localFunctions = reverse <$> gets lifted

fresh :: TC Int
fresh = do
  i <- gets counter
  modify' (\s -> s {counter = i + 1})
  pure i

freshType :: TC Ty
freshType = TyVar . TyVarId <$> fresh

newVar :: TC VarId
newVar = VarId <$> fresh

withSpan :: Span -> Either Text a -> TC a
withSpan s = liftEither . first (FrontError "FE-SEM-1" s)

syntax :: Either SyntaxError a -> TC a
syntax = liftEither . first (\(SyntaxError code sp msg) -> FrontError code sp msg)

walk :: Ty -> TC Ty
walk t = case t of
  TyVar v -> gets (Map.lookup v . links) >>= \case
    Nothing -> pure t
    Just dst -> do
      target <- walk dst
      modify' (\s -> s {links = Map.insert v target (links s)})
      pure target
  TyCon q as -> TyCon q <$> mapArgsM walk as
  TyTuple ts -> TyTuple <$> traverse walk ts
  TyFixedArray a n -> (\x -> TyFixedArray x n) <$> walk a
  TySnapshot a -> TySnapshot <$> walk a
  TyClosure n ts -> TyClosure n <$> traverse walk ts

unifyList :: Span -> [Ty] -> [Ty] -> TC ()
unifyList s xs ys = do
  unless (length xs == length ys) (semError s ("expected " <> decimal (length ys) <> " elements, found " <> decimal (length xs)))
  zipWithM_ (unify s) xs ys

unify :: Span -> Ty -> Ty -> TC ()
unify s actual expected = do
  x <- walk actual
  y <- walk expected
  let mismatch = semError s ("expected " <> tyName y <> ", found " <> tyName x)
      bind v dst = do
        when (Set.member v (freeTypes dst)) (semError s "recursive type constraint")
        modify' (\st -> st {links = Map.insert v dst (links st)})
      arg (GType a) (GType b) = unify s a b
      arg (GImpl f as) (GImpl g bs)
        | f == g, length as == length bs = zipWithM_ arg as bs
      arg a b = unless (a == b) mismatch
  case (x, y) of
    _ | x == y || x == never || y == never -> pure ()
    (TyVar v, dst) -> bind v dst
    (src, TyVar v) -> bind v src
    (TyCon a as, TyCon b bs) | a == b && length as == length bs -> zipWithM_ arg as bs
    (TyTuple as, TyTuple bs) -> unifyList s as bs
    (TyClosure q as, TyClosure r bs) | q == r -> unifyList s as bs
    (TySnapshot a, TySnapshot b) -> unify s a b
    (TyFixedArray a i, TyFixedArray b j) | i == j -> unify s a b
    _ -> mismatch

close :: Span -> Ty -> TC Ty
close sp t = do
  x <- walk t
  unless (Set.null (freeTypes x)) (semError sp ("cannot infer type " <> tyName x))
  pure x

number :: Span -> Ty -> Integer -> TC Expr
number sp t n = do
  modify' (\s -> s {numeric = (sp, t, n) : numeric s})
  pure (Expr t sp (ELit n))

numericHole :: Ty -> TC Bool
numericHole t@TyVar {} = do
  ns <- gets numeric
  any (== t) <$> traverse (\(_, u, _) -> walk u) ns
numericHole _ = pure False

-- The implemented representation of a generic result does not uniquely
-- determine its source type. Let the surrounding expression constrain it
-- first, including a type annotation on a later use of the same binding.
deferType :: Span -> Deferred -> TC Ty
deferType sp choice = do
  target <- freshType
  modify' (\st -> st {deferred = (sp,target,choice) : deferred st})
  pure target

-- The consumer supplies B in FromIterator<B, Item>. In particular,
-- an iterator of u8 may yield either ByteArray or Array<u8>.
collectionType :: Span -> Ty -> TC Ty
collectionType sp item = do
  target <- deferType sp (FromIterator item)
  require sp "FromIterator" [target,item]
  pure target

-- Cairo selects StringLiteral<T> from the surrounding type. Its builtin
-- ByteArray representation does not make an unconstrained literal an
-- unambiguous method receiver or a default type for an equality operand.
stringLiteral :: Span -> TC Ty
stringLiteral sp = deferType sp StringValue

stringHole :: Ty -> TC Bool
stringHole t = (== Just "string literal") <$> deferredReason t

deferredReason :: Ty -> TC (Maybe Text)
deferredReason ty = walk ty >>= \case
  unresolved@TyVar{} -> do
    entries <- gets deferred
    choices <- forM entries $ \(_,target,choice) -> (deferredLabel choice,) <$> walk target
    pure (lookup unresolved [(t,label) | (label,t) <- choices])
  _ -> pure Nothing

resolveDeferred :: TC ()
resolveDeferred = do
  entries <- gets deferred
  forM_ entries $ \(sp,target,choice) -> walk target >>= \case
    TyVar{} -> semError sp ("E2314: type annotations needed for " <> deferredLabel choice)
    supplied -> case choice of
      StringValue -> unify sp supplied (Named "ByteArray")
      FromIterator item -> case supplied of
        Named "ByteArray" -> unify sp item (uint 8)
        App "Array" ty -> unify sp item ty
        -- Abstract bodies prove the trait obligation from a declared
        -- bound. Their concrete instantiations still select a layout.
        TyCon (QualName ["$parameter",_]) [] -> pure ()
        _ -> semError sp ("E2311: no FromIterator implementation for " <> tyName supplied)

defaultNumbers :: TC ()
defaultNumbers = do
  ns <- gets numeric
  forM_ ns $ \(sp, t, _) -> walk t >>= \case
    TyVar _ -> unify sp t felt
    _ -> pure ()
  forM_ ns $ \(sp, t, n) -> do
    target <- close sp t
    let check u = case integerRange u of
          Just (lo, hi) -> unless (lo <= n && n <= hi) (semError sp ("literal " <> decimal n <> " out of range for " <> tyName u))
          Nothing -> semError sp ("invalid numeric type " <> tyName target)
    case target of
      Named "bytes31" -> semError sp "a bytes31 value cannot be created from a numeric literal"
      App "NonZero" inner -> when (n == 0) (semError sp "expected a nonzero literal") >> check inner
      _ -> check target

require :: Span -> Text -> [Ty] -> TC ()
require sp n ts = modify' (\s -> s {pending = Obligation sp n ts : pending s})

nonConstant :: Span -> TC a
nonConstant sp = semError sp "E2127: This expression is not supported as constant."

-- Hold on to the original receiver and witness until inference has closed
-- every type. An unresolved numeric literal is never evidence of eligibility.
requireConstEquality :: Span -> [GenericArgC] -> TC ()
requireConstEquality sp args = modify' (\s -> s {pending = ConstEquality sp args : pending s})

obligations :: TC [Obligation]
obligations = gets pending >>= traverse (\case
  Obligation s n ts -> Obligation s n <$> traverse (close s) ts
  ConstEquality s args -> ConstEquality s <$> mapArgsM (close s) args)

lookupName :: Env -> S.Path Span -> TC QualName
lookupName env path = case S.pathIdents path of
  -- A named impl witness is already a resolved item. In particular, a trait
  -- may be implemented in a private module behind a public re-export.
  n : rest | Just (GImpl (QualName q) _) <- Map.lookup n (generics env) -> pure (QualName (q <> rest))
           | Just q <- Map.lookup n (opened env) -> resolveHere (q <> rest)
  names -> resolveHere names
  where
    resolveHere = liftEither . resolve (index env) (scope env) (S.pathAnn path)

genericArgs :: S.Path a -> [S.Expr a]
genericArgs path = [argExpr a | seg <- S.pathSegments path, Just as <- [S.segGenerics seg], a <- S.gaArgs as]

argExpr :: S.GenericArg a -> S.Expr a
argExpr (S.GenericArgUnnamed _ e) = e
argExpr (S.GenericArgNamed _ _ e) = e

literal :: Span -> Bool -> Text -> TC (Integer, Maybe Text)
literal sp short raw
  | short = do
      str <- withSpan sp (decodeString raw)
      let suffix = snd (T.breakOnEnd "'" raw)
      when (BS.length (Utf8.encodeUtf8 str) > 31) (semError sp "short string exceeds 31 bytes")
      pure (shortString str, T.stripPrefix "_" suffix)
  | otherwise = withSpan sp (decodeNumber raw)

constInteger :: Env -> S.Expr Span -> TC Integer
constInteger env expr = case expr of
  S.ELiteral s text -> fst <$> literal s False text
  S.EShortString s text -> fst <$> literal s True text
  S.EUnary _ S.UMinus x -> negate <$> rec x
  S.EParenthesized _ x -> rec x
  -- A generic argument containing an operator is written as a block,
  -- e.g. BoundedInt<0, { SHIFT - 1 }>. An empty block or a terminating
  -- semicolon has type unit and cannot supply a constant integer.
  S.EBlock (S.Block _ [S.SExpr _ _ value False]) -> rec value
  S.EBlock (S.Block sp []) -> semError sp "expected a constant integer, found unit"
  S.EBlock (S.Block sp [S.SExpr _ _ _ True]) -> semError sp "expected a constant integer, found unit"
  S.EBinary sp x op y -> do
    l <- rec x
    r <- rec y
    case op of
      S.BPlus -> pure (l + r)
      S.BMinus -> pure (l - r)
      S.BMul -> pure (l * r)
      S.BDiv | r /= 0 -> pure (quot l r)
      S.BMod | r /= 0 -> pure (rem l r)
      _ -> outside sp "constant operation"
  S.EPath path -> do
    q <- lookupName env path
    let sp = S.pathAnn path
    case Map.lookup (lastName q) (generics env) of
      Just (GConst (ConstInt n)) -> pure n
      _ -> case Map.lookup q (items (index env)) of
        Just (Definition ns (S.ItemConst _ _ _ _ _ body) _) -> do
          when (q `elem` expanding env) (semError sp "constant cycle")
          constInteger env {scope = ns, expanding = q : expanding env} body
        _ -> outside sp ("constant " <> nameText q)
  _ -> outside (S.exprAnn expr) "expected a constant integer"
  where
    rec = constInteger env

typeParamNames :: [S.GenericParam a] -> [Text]
typeParamNames ps = [S.identText i | S.GPType _ i <- ps]

paramsOf :: S.Item a -> [S.GenericParam a]
paramsOf item = fromMaybe [] $ case item of
  S.ItemStruct _ _ _ _ gs _ -> gs
  S.ItemEnum _ _ _ _ gs _ -> gs
  S.ItemExternType _ _ _ _ gs -> gs
  S.ItemTypeAlias _ _ _ _ gs _ -> gs
  S.ItemImpl _ _ _ _ gs _ _ -> gs
  S.ItemImplAlias _ _ _ _ gs _ -> gs
  S.ItemTrait _ _ _ _ gs _ -> gs
  S.ItemFunction _ _ _ fn _ -> S.fnGenerics fn
  S.ItemExternFunction _ _ _ fn -> S.fnGenerics fn
  _ -> Nothing

-- | A named witness is part of a concrete function instance. Distinct
-- explicit impl arguments can have different bodies at the same types.
argumentNames :: [S.GenericParam a] -> [Text]
argumentNames = concatMap $ \case
  S.GPType _ i -> [S.identText i]
  S.GPConst _ i _ -> [S.identText i]
  S.GPImplNamed _ i _ _ -> [S.identText i]
  _ -> []

parentImpl :: Index -> QualName -> Maybe (QualName, Definition)
parentImpl table member = do
  let q = QualName (itemScope member)
  def@(Definition _ S.ItemImpl {} _) <- Map.lookup q (items table)
  pure (q, def)

-- | Split the arguments on Impl::<T>::item::<U>. When the prefix is a
-- witness like I or Self, reuse its previously selected concrete arguments.
projectedBindings :: Env -> QualName -> S.Path Span -> TC ([(Text, GenericArgC)], [S.Expr Span])
projectedBindings env member path = case parentImpl (index env) member of
  Nothing -> pure ([], genericArgs path)
  Just (owner, Definition _ item _) -> do
    let sp = S.pathAnn path
        params = paramsOf item
        names = argumentNames params
        args seg = maybe [] (map argExpr . S.gaArgs) (S.segGenerics seg)
        (prefix, suffix) = case reverse (S.pathSegments path) of
          lastSeg : prev : _ -> (args prev, args lastSeg)
          _ -> ([], genericArgs path)
    bindings <- case S.pathIdents path of
      firstName : _ | Just (GImpl impl values) <- Map.lookup firstName (generics env), impl == owner -> do
        unless (length values == length names && null prefix) (semError sp "incorrect impl arguments")
        pure (zip names values)
      _ -> bindGenerics env sp params prefix
    pure (bindings, suffix)

-- | Positional type and const parameters. Anonymous trait witnesses are
-- selected after inference from the concrete arguments.
bindGenerics :: Env -> Span -> [S.GenericParam Span] -> [S.Expr Span] -> TC [(Text, GenericArgC)]
bindGenerics env sp = go
  where
    go [] [] = pure []
    go [] (_ : _) = semError sp "too many generic arguments"
    go (gp : rest) args = case gp of
      S.GPType _ i -> do
        (ty, remaining) <- case args of
          [] -> (,[]) <$> freshType
          x : xs -> (,xs) <$> parseType env x
        ((S.identText i, GType ty) :) <$> go rest remaining
      S.GPConst _ i _ -> case args of
        [] -> outside sp "const generic inference"
        x : xs -> do
          n <- constInteger env x
          ((S.identText i, GConst (ConstInt n)) :) <$> go rest xs
      _ -> go rest args

-- A placeholder or an omitted named witness triggers selection after the
-- argument constraints are known. Explicit impls disambiguate overlapping
-- candidates and are retained in the monomorphic call key.
bindFunctionArgs :: (Env -> S.Path Span -> TC GenericArgC) -> Env -> Span -> [S.GenericParam Span]
                 -> [S.GenericArg Span] -> TC [(Text, GenericArgC)]
bindFunctionArgs resolveImpl env sp params raw = do
  let names = argumentNames params
  actual <- assign names False Map.empty raw
  fmap concat $ forM params $ \param -> case argumentNames [param] of
    [] -> pure []
    key : _ -> case (param, Map.lookup key actual) of
      (S.GPImplNamed {}, Nothing) -> pure []
      (S.GPImplNamed {}, Just S.EUnderscore {}) -> pure []
      (S.GPImplNamed {}, Just (S.EPath path)) -> do
        selected <- resolveImpl env path
        pure [(key, selected)]
      (S.GPImplNamed {}, _) -> semError sp "expected an impl argument"
      (_, argument) -> bindGenerics env sp [param] (maybe [] pure argument)
  where
    assign _ _ table [] = pure table
    assign names named table (arg : rest) = case arg of
      S.GenericArgUnnamed s value -> case names of
        _ | named -> semError s "positional argument after named generic argument"
        [] -> semError s "too many generic arguments"
        n : ns -> assign ns False (Map.insert n value table) rest
      S.GenericArgNamed s i value -> do
        let key = S.identText i
        unless (key `elem` names && Map.notMember key table) (semError s ("unexpected generic argument " <> key))
        assign names True (Map.insert key value table) rest

-- Resolve impl paths and aliases identically for calls and coupon types.
-- During type collection we cannot run trait search yet. The selected
-- function instance rechecks every explicit witness at monomorphisation.
bindImplPath :: (Env -> QualName -> Span -> [S.GenericParam Span] -> TC GenericArgC)
             -> Env -> S.Path Span -> TC GenericArgC
bindImplPath select env path = do
  q <- lookupName env path
  let sp = S.pathAnn path
      table = index env
  case (S.pathIdents path, Map.lookup q (items table)) of
    ([name], _) | Just value@GImpl {} <- Map.lookup name (generics env) -> pure value
    (_, Just (Definition ns item _)) -> do
      when (q `elem` expanding env) (semError sp "recursive impl alias")
      let params = paramsOf item
      bindings <- bindGenerics env sp params (genericArgs path)
      let local = (initial table) {scope = ns, generics = Map.fromList bindings, expanding = q : expanding env}
      case item of
        S.ItemImpl {} -> select local q sp params
        S.ItemImplAlias _ _ _ _ _ target -> bindImplPath select local target
        _ -> semError sp ("expected an impl, found " <> nameText q)
    _ -> outside sp ("unknown impl " <> nameText q)

couponImpl :: Env -> S.Path Span -> TC GenericArgC
couponImpl = bindImplPath $ \local q sp params -> do
  values <- forM (argumentNames params) $ \n ->
    maybe (outside sp "implicit nested witness in coupon") pure (Map.lookup n (generics local))
  pure (GImpl q values)

parseType :: Env -> S.Expr Span -> TC Ty
parseType env = \case
  S.EPath path -> typeApplication env path
  S.EUnary _ S.UAt ty -> TySnapshot <$> parseType env ty
  S.ETuple _ ts -> TyTuple <$> traverse (parseType env) ts
  S.EParenthesized _ t -> parseType env t
  S.EFixedSizeArray s [ty] (Just size) -> do
    n <- constInteger env size
    unless (n >= 0 && n <= 32767) (outside s "fixed array length outside 0..32767")
    TyFixedArray <$> parseType env ty <*> pure n
  S.EUnderscore _ -> freshType
  x -> outside (S.exprAnn x) "expected a type"

typeApplication :: Env -> S.Path Span -> TC Ty
typeApplication env path = do
  q <- lookupName env path
  let n = lastName q
      sp = S.pathAnn path
      raw = genericArgs path
      couponOwner = QualName (itemScope q)
      table = index env
  case (S.pathIdents path, Map.lookup n (generics env), Map.lookup q (items (index env))) of
    (_, _, Nothing) | n == "Coupon", Just (Definition _ item _) <- lookupSignature table couponOwner -> do
      -- Resolve the prefix first, including imports and impl qualifiers.
      -- A module's ordinary type named Coupon remains an ordinary item.
      let (qualifier, site) = case reverse (S.pathSegments path) of
            part : rest -> (path {S.pathSegments = reverse rest}, S.segAnn part)
            [] -> (path, sp)
      unless (couponsEnabled table (scope env))
        (semError site "E2167: Coupons are disabled in the current crate. Enable coupons in experimental_features.")
      case item of
        S.ItemExternFunction {} -> semError site "E2165: Coupon cannot be used with extern functions."
        S.ItemFunction {} -> do
          when (Map.notMember couponOwner (items table))
            (outside sp ("coupon for external corelib body " <> nameText couponOwner))
          (inherited, _) <- projectedBindings env couponOwner qualifier
          let written = case reverse (S.pathSegments qualifier) of
                part : _ -> maybe [] S.gaArgs (S.segGenerics part)
                [] -> []
          gs <- bindFunctionArgs couponImpl env sp (paramsOf item) written
          let allArgs = inherited <> gs
              expected = maybe [] (paramsOf . defItem . snd) (parentImpl table couponOwner) <> paramsOf item
          unless (map fst allArgs == argumentNames expected)
            (outside sp "implicit named witness in a function coupon")
          pure (coupon couponOwner (map snd allArgs))
        _ -> semError site "E2086: invalid path to a coupon"
    ([key,"Output"],_,_) | Just (Function.Bound _ _ _ out) <- Map.lookup key (generics env) >>= Function.project -> do
      unless (null raw) (semError sp "Output takes no generic arguments")
      pure out
    (_,_,_) | n == "Output", Just mode <- Function.mode (QualName (itemScope q)), [owner,inputs] <- raw -> do
      ty <- parseType env owner >>= walk
      args <- parseType env inputs >>= walk
      let fits (Function.Bound f t a _) = f == mode && t == ty && a == args
      case filter fits (functionBounds env) of
        [Function.Bound _ _ _ out] -> pure out
        [] -> semError sp "no matching function trait for Output"
        _ -> semError sp "ambiguous function Output"
    ([_], Just (GType ty), _) -> do
      unless (null raw) (semError sp "type parameter takes no arguments")
      pure ty
    (_, _, Just (Definition ns item _)) -> do
      (inherited, own) <- projectedBindings env q path
      gs <- bindGenerics env sp (paramsOf item) own
      case item of
        S.ItemTypeAlias _ _ _ _ _ ty -> do
          when (q `elem` expanding env) (semError sp "recursive type alias")
          parseType env {scope = ns, generics = Map.fromList (inherited <> gs), expanding = q : expanding env} ty
        S.ItemExternType {} -> pure (TyCon (QualName [n]) (map snd gs))
        S.ItemStruct {} -> pure (TyCon q (map snd gs))
        S.ItemEnum {} -> pure (TyCon q (map snd gs))
        _ -> semError sp (nameText q <> " is not a type")
    _ | n `elem` ["Felt252Dict","Felt252DictEntry","SquashedFelt252Dict","FromNullableResult"]
      , let owner = ["core",if n == "FromNullableResult" then "nullable" else "dict"]
            implicit = n `elem` ["Felt252Dict","SquashedFelt252Dict"] &&
                       moduleEdition (index env) (scope env) `elem` ["2023_01","2023_10","2023_11"]
            glob = owner `elem` Map.findWithDefault [] (scope env) (wildcards (index env))
      , itemScope q /= owner && not (null (itemScope q) && (implicit || glob)) ->
        semError sp ("E0006: type not found " <> nameText q)
    _ | n == "CircuitInput", [x] <- raw -> do
      k <- constInteger env x
      when (k < 0 || k >= 32767) (semError sp "invalid circuit input number")
      pure (TyCon (QualName ["CircuitInput"]) [GConst (ConstInt k)])
    _ | n == "UnitInt", [x] <- raw -> do
      k <- constInteger env x
      pure (bounded k k)
    _ | q == QualName ["core","sha256","u2"], null raw -> pure (bounded 0 3)
    _ | q == QualName ["core","sha512","u3"], null raw -> pure (bounded 0 7)
    _ | q == QualName ["core","pedersen","HashState"], null raw -> pure (App "PedersenState" felt)
    _ | q == QualName ["core","poseidon","HashState"], null raw -> pure (Named "PoseidonState")
    _ | n == "EthAddress" -> do
      unless (itemScope q `elem` [["core","starknet"],["core","starknet","eth_address"]])
        (semError sp ("E0006: type not found " <> nameText q))
      unless (null raw) (semError sp "EthAddress takes no type arguments")
      pure (Named n)
    _ | q == QualName ["core","starknet","account","Call"] -> do
      unless (null raw) (semError sp "Call takes no type arguments")
      pure (Named n)
    _ | Just ty <- starknetInfo q -> do
      unless (null raw) (semError sp (n <> " takes no type arguments"))
      pure ty
    _ | q == QualName ["core","starknet","SyscallResult"] -> case raw of
      [ty] -> (`result` array felt) <$> parseType env ty
      _ -> semError sp "expected one type argument for SyscallResult"
    _ | Just (canonical,arity) <- storageType q -> do
      -- A bare path in a local annotation can receive its value type
      -- later, e.g. Option<(StoragePath, StoragePath)> initialized to None.
      args <- if null raw && n == "StoragePath" then (:[]) <$> freshType
              else traverse (parseType env) raw
      unless (length args == arity) (semError sp ("incorrect type arguments for " <> n))
      pure (TyCon canonical (map GType args))
    _ | n == "BuiltinCosts", null raw -> pure (builtinCosts (withdrawGas (index env)))
    _ | n `elem` ["ByteArrayIter","ByteSpanIter","ShortString"] -> do
      let internal = scope env == ["core","native"] && null (itemScope q)
          exported = n /= "ShortString" && itemScope q == ["core","byte_array"]
      unless (internal || exported) (semError sp ("E0006: type not found " <> nameText q))
      unless (null raw) (semError sp (n <> " takes no type arguments"))
      pure (Named n)
    _ | n `elem` ["ArrayIter","SpanIter","OptionIter"] -> do
      let owner = if n == "OptionIter" then "option" else "array"
      unless (itemScope q == ["core",owner]) (semError sp ("E0006: type not found " <> nameText q))
      case raw of
        [] -> App n <$> freshType
        [arg] -> App n <$> parseType env arg
        _ -> semError sp ("incorrect type arguments for " <> n)
    _ | n `elem` ["Range","RangeInclusive","RangeIterator","RangeInclusiveIterator"] -> do
      unless (itemScope q `elem` [["core","ops"],["core","ops","range"]])
        (semError sp ("E0006: type not found " <> nameText q))
      case raw of
        [] -> App n <$> freshType
        [arg] -> App n <$> parseType env arg
        _ -> semError sp ("incorrect type arguments for " <> n)
    _ | n == "BoundedInt" && length raw == 2 -> do
      ns <- traverse (constInteger env) raw
      pure (TyCon (QualName [n]) (map (GConst . ConstInt) ns))
    _ -> do
      ts <- traverse (parseType env) raw
      ctor sp n ts

-- Preserve the exact record version used by the syscall. The public
-- ResourcesBounds name still points at the v2 ResourceBounds declaration.
starknetInfo :: QualName -> Maybe Ty
starknetInfo q
  | itemScope q == base = lookup n
      [ ("ResourcesBounds",infoType 2 "ResourceBounds"), ("BlockInfo",infoType 1 "BlockInfo")
      , ("TxInfo",infoType 3 "TxInfo"), ("ExecutionInfo",infoType 3 "ExecutionInfo") ]
  | itemScope q == info && n `elem` ["BlockInfo","TxInfo","ExecutionInfo"] = Just (infoType 1 n)
  | Just version <- lookup (itemScope q) [(info <> ["v2"],2),(info <> ["v3"],3)]
  , n `elem` ["TxInfo","ExecutionInfo","ResourceBounds"] =
      Just (infoType (if n == "ResourceBounds" then 2 else version) n)
  | otherwise = Nothing
  where
    n = lastName q
    base = ["core","starknet"]
    info = base <> ["info"]

-- Retain the defining module even without an indexed corelib. In particular,
-- the storage-only Map<K,V> must never receive the iterator adapter's layout.
storageType :: QualName -> Maybe (QualName,Int)
storageType q
  | n == "Map" = imported "map" 2
  | n == "Vec" = imported "vec" 1
  | n `elem` ["StorageBase","FlattenedStorage"] = imported "storage_base" 1
  | itemScope q == storage, n `elem` ["Mutable","StoragePath","PendingStoragePath","StoragePointer","StoragePointer0Offset"] = Just (q,1)
  | otherwise = Nothing
  where
    n = lastName q
    storage = ["core","starknet","storage"]
    imported sub arity
      | itemScope q `elem` [storage,storage <> [sub]] = Just (QualName (storage <> [sub,n]),arity)
      | otherwise = Nothing

-- Unqualified type constructors that the frontend supplies in place of
-- corelib declarations. Constant eligibility uses this same vocabulary.
intrinsicArity :: Text -> Maybe Int
intrinsicArity n
  | Just _ <- integerWidth (Named n) = Just 0
  | n `elem` primitive = Just 0
  | n `elem` unary = Just 1
  | n == "Result" = Just 2
  | otherwise = Nothing
  where
    primitive =
        [ "felt252", "bool", "never", "bytes31", "ByteArray", "EcPoint", "EcState", "RangeCheck"
        , "GasBuiltin", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon", "GasReserve", "System"
        , "StorageBaseAddress", "StorageAddress", "ContractAddress", "ClassHash", "SegmentArena"
        , "Formatter", "Error", "u384", "CircuitModulus", "qm31", "Sha256StateHandle", "Sha512StateHandle", "Secp256k1Point", "Secp256r1Point"
        ]
    unary = ["CircuitElement","Array", "Span", "Box", "NonZero", "Option", "Nullable", "Felt252Dict", "Felt252DictEntry", "SquashedFelt252Dict", "FromNullableResult", "IsZeroResult"]

ctor :: Span -> Text -> [Ty] -> TC Ty
ctor sp n ts = do
  let arity k = unless (length ts == k) (semError sp ("incorrect type arguments for " <> n))
  case n of
    "usize" -> arity 0 >> pure usize
    "m31" -> arity 0 >> pure m31
    "u96" -> arity 0 >> pure u96
    _ | Just k <- intrinsicArity n -> arity k >> pure (TyCon (QualName [n]) (map GType ts))
      | Just other <- lookup n elsewhere -> semError sp ("no type has the name " <> n <> ". " <> other)
      | otherwise -> outside sp ("unresolved type " <> n)
  where
    -- Names of other languages that no library of Cairo has.
    elsewhere = concatMap (\(names, other) -> [(name, other) | name <- names])
      [ (["string","String","str"], "A text is a ByteArray, or a felt252 if it has 31 characters at most")
      , (["number","int","uint","integer"], "Name the size, such as u32, i64 or u256")
      , (["float","double","f32","f64"], "Cairo has only whole numbers")
      , (["address"], "Use starknet::ContractAddress")
      , (["uint256"], "Use u256")
      , (["boolean"], "Use bool")
      ]

resolveTypes :: Index -> TC Program
resolveTypes table = do
  entries <- forM (Map.toList (items table)) $ \(q, Definition ns item _) -> withinSource table ns $ do
    let ps = paramsOf item
        gs = typeParamNames ps
        ids = take (length gs) (map TyVarId [-1, -2 ..])
        env = (initial table) {scope = ns, generics = Map.fromList (zip gs (map (GType . TyVar) ids))}
        save build attrs fs = do
          when (length gs /= length ps) (outside (S.itemAnn item) "non-type parameter on user type")
          when (length (Set.fromList (map fst fs)) /= length fs) (semError (S.itemAnn item) "duplicate member or variant")
          pure [(q, build q ids fs, attributeNames attrs)]
    case item of
      S.ItemStruct _ attrs _ _ _ fields -> do
        fs <- forM fields $ \(S.Member _ _ _ i t) -> (S.identText i,) <$> parseType env t
        save StructDecl attrs fs
      S.ItemEnum _ attrs _ _ _ fields -> do
        fs <- forM fields $ \(S.Variant _ _ i t) -> (S.identText i,) <$> maybe (pure unit) (parseType env) t
        save EnumDecl attrs fs
      S.ItemTypeAlias sp _ _ _ _ rhs | mentionsCoupon rhs -> do
        t <- parseType env rhs
        unless (freeTypes t `Set.isSubsetOf` Set.fromList ids)
          (semError sp "E2314: type annotations needed for coupon function")
        pure []
      _ -> pure []
  let defs = concat entries
  pure (Program (Map.fromList [(q, decl) | (q, decl, _) <- defs]) (Map.fromList [(q, ds) | (q, _, ds) <- defs]) [] [] [])
  where
    -- Type aliases are normally expanded at use. A coupon alias additionally
    -- has to pass the feature and function checks even when never used.
    mentionsCoupon = \case
      S.EPath p -> "Coupon" `elem` S.pathIdents p || any mentionsCoupon (genericArgs p)
      S.EUnary _ S.UAt t -> mentionsCoupon t
      S.EParenthesized _ t -> mentionsCoupon t
      S.ETuple _ ts -> any mentionsCoupon ts
      S.EFixedSizeArray _ ts _ -> any mentionsCoupon ts
      _ -> False
