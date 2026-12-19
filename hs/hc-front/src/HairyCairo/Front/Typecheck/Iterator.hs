-- | Invocation checking for iterator operations. Arguments are bound in
-- source order. Mutable receivers are read after evaluating the ordinary
-- operands, just like a user function taking a reference.
module HairyCairo.Front.Typecheck.Iterator (dispatch, forLoop) where

import Control.Monad (forM_, unless, when, zipWithM)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve (itemScope, traitInScope)
import HairyCairo.Front.Resolve.Iterator (adapters, canonical, consumers, formals, mutable)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Builtin.Signature (bindParameters)
import HairyCairo.Front.Typecheck.Closure qualified as Closure
import HairyCairo.Front.Typecheck.Infer
  ( Env(..), TC, argExpr, collectionType, freshType, newVar, number, parseType, require, unify, unifyList, walk )
import HairyCairo.Front.Typecheck.Iterator.Consume qualified as Consume
import HairyCairo.Front.Typecheck.Iterator.Core
import HairyCairo.Front.Typecheck.Iterator.Protocol
import HairyCairo.Front.Typecheck.Projection qualified as Projection
import HairyCairo.Front.Types

type Check = Env -> S.Expr Span -> TC Expr

dispatch :: Check -> Env -> Span -> Maybe Expr -> QualName -> S.Path Span -> [S.Arg Span] -> TC (Maybe Expr)
dispatch check env sp receiver q path raw
  | name == "from_iter", Nothing <- receiver, owner == "FromIterator"
  , not (Map.member owner (generics env))
  , canonical (QualName (itemScope q)) == QualName ["core","iter","FromIterator"] = do
      -- FromIterator consumes an iterable, while Iterator.collect starts
      -- with an existing cursor. They share the same inferred destination.
      input <- case raw of
        [arg] -> argument "iter" False arg >>= check env
        _ -> semError sp "E2030: FromIterator::from_iter takes one argument"
      iterable <- bindParameters sp ["I"] methodArgs
      parameters <- bindParameters sp ["T","A"] traitArgs
      forM_ iterable (\ty -> parseType env ty >>= unify sp (exprTy input))
      iterator <- prepare env sp False input
      driver <- expectDriver env sp (exprTy iterator)
      output <- build env sp False iterator driver "collect" []
      forM_ (zip parameters [exprTy output,element driver]) $ \(arg,ty) ->
        parseType env arg >>= unify sp ty
      pure (Just output)
  | name `notElem` ("into_iter" : "peek" : adapters <> consumers) = pure Nothing
  | otherwise = case (receiver,raw) of
      (Nothing,[x,y]) | q == QualName ["core","iter","zip"] || q == QualName ["core","iter","adapters","zip","zip"] -> do
        let operand label arg = argument label False arg >>= check env >>= prepare env sp False
        first <- operand "a" x
        second <- operand "b" y
        pure (Just (pack sp (App2 "Zip" (exprTy first) (exprTy second)) [first,second]))
      (Just self,args) -> attempt True self args
      (Nothing,first:args) | owner == trait && not (Map.member owner (generics env)) -> do
        self <- argument "self" byRef first >>= check env
        forM_ ownerParameters (\arg -> parseType env arg >>= unify sp (exprTy self))
        attempt False self args
      (Nothing,[]) | owner == trait -> semError sp "missing iterator receiver"
      _ -> pure Nothing
  where
    name = lastName q
    byRef = name == "peek" || name `elem` mutable
    trait = case name of
      "into_iter" -> "IntoIterator"
      "peek" -> "PeekableTrait"
      _ -> "Iterator"
    owner = lastName (QualName (itemScope q))
    arguments segment = maybe [] S.gaArgs (S.segGenerics segment)
    (methodArgs,traitArgs) = case reverse (S.pathSegments path) of
      segment : parent : _ -> (arguments segment,arguments parent)
      [segment] -> (arguments segment,[])
      _ -> ([],[])
    explicit = map argExpr methodArgs
    ownerParameters = map argExpr traitArgs
    attempt method self args = do
      let labels = formals name
          actuals = do
            unless (length labels == length args) (semError sp "E2030: incorrect number of iterator arguments")
            unless (length ownerParameters <= 1) (semError sp "incorrect iterator trait parameters")
            unless (null explicit || length explicit == 1 && name `elem` ["map","fold","collect","chain","zip"])
              (semError sp "incorrect iterator method parameters")
            when (name == "collect") $ do
              _ <- bindParameters sp ["B"] methodArgs
              _ <- bindParameters sp ["T"] traitArgs
              pure ()
            zipWithM (`argument` False) labels args
      if name == "into_iter"
        then actuals >> Just <$> prepare env sp method self
        else do
          t <- walk (exprTy self)
          driverFor env sp t >>= \case
            Nothing | method, name == "next", App "AddInputResult" _ <- t -> pure Nothing
            Nothing | method, TyCon key _ <- t, Map.member key (declarations env) -> pure Nothing
            Nothing -> semError sp ("E0002: no iterator method " <> name <> " on " <> tyName t)
            Just driver -> do
              let peekScopes = [["core","iter"],["core","iter","adapters","peekable"]]
              when (name == "peek" && method && not (traitInScope (index env) (scope env) sp peekScopes trait))
                (semError sp "E0002: method requires PeekableTrait")
              syntax <- actuals
              xs <- operands check env sp driver name syntax
              resultExpr <- build env sp method self driver name xs
              forM_ explicit $ \target -> do
                expected <- parseType env target
                case (name,xs) of
                  ("collect",_) -> unify sp (exprTy resultExpr) expected
                  ("map",[Expr (Callable _ _ output _) _ _]) -> unify sp output expected
                  (_,x:_) -> unify sp (exprTy x) expected
                  _ -> semError sp "unexpected generic argument"
              pure (Just resultExpr)

argument :: Text -> Bool -> S.Arg Span -> TC (S.Expr Span)
argument label byRef (S.Arg at mods clause) = do
  unless (mods == [S.ModRef | byRef]) (semError at "incorrect iterator argument modifier")
  let named n = unless (S.identText n == label) (semError at ("E2124: expected argument " <> label))
  case clause of
    S.ArgUnnamed x -> pure x
    S.ArgNamed _ n x -> named n >> pure x
    S.ArgFieldInitShorthand _ n -> do
      named n
      pure (S.EPath (S.Path at False [S.Segment at n Nothing]))

operands :: Check -> Env -> Span -> Driver -> Text -> [S.Expr Span] -> TC [Expr]
operands check env sp driver name syntax = do
  let item = element driver
      callback inputs output syntaxArg = do
        fn <- case syntaxArg of
          S.EClosure at ps ret _ body ->
            Closure.valueOf at <$> Closure.defineExpected (Just inputs) check env at ps ret body
          S.EPath p | Just cl <- Closure.resolve env p -> Closure.valueOf sp <$> Closure.alias sp cl
          _ -> check env syntaxArg
        walk (exprTy fn) >>= \case
          Callable _ params resultTy captured -> do
            unifyList sp params inputs
            unify sp resultTy output
            forM_ captured $ \t -> do
              require sp "Drop" [t]
              require sp "Copy" [t]
            pure fn
          _ -> semError sp "expected an iterator callback"
  case (name,syntax) of
    ("fold",[initExpr,fn]) -> do
      start <- check env initExpr
      let t = exprTy start
      f <- callback [t,item] t fn
      pure [start,f]
    ("map",[fn]) -> do
      output <- freshType
      (:[]) <$> callback [item] output fn
    (n,[fn]) | n `elem` ["find","filter"] -> (:[]) <$> callback [TySnapshot item] bool fn
    (n,[fn]) | n `elem` ["any","all"] -> (:[]) <$> callback [item] bool fn
    _ -> traverse (check env) syntax

build :: Env -> Span -> Bool -> Expr -> Driver -> Text -> [Expr] -> TC Expr
build env sp method self driver name args = do
  let t = exprTy self
      terminal v inputs
        | name == "peek" = peekStep env sp t v
        | otherwise = Consume.terminal env sp driver name v inputs
      stage [] action = action []
      stage (x:xs) action = do
        v <- newVar
        rest <- stage xs (action . (value sp (exprTy x) v :))
        pure (bind sp v x rest)
      byValue = do
        owner <- newVar
        body <- stage args (terminal owner)
        pure (bind sp owner self body)
      byRef = stage args $ \actuals -> do
        target <- Projection.mutableRef env self
        Projection.updateRef env sp target (\v -> terminal v actuals)
  case (name,args) of
    -- The caller consumes its iterator and receives a B on success.
    -- Its FromIterator bound says nothing about the implementation's
    -- accumulator. Expanding that private loop in an abstract body
    -- would require PanicDestruct<B> on every gas withdrawal before B
    -- is even returned. Concrete instances below check the actual loop.
    ("collect",[]) | abstractBody env -> do
      target <- collectionType sp (element driver)
      pure (Expr target sp (EIntrinsic "from_iter" [] [self]))
    ("peekable",[]) -> do
      let item = element driver
      pure (pack sp (App2 "Peekable" t item) [self,none sp (option item)])
    ("enumerate",[]) -> do
      zero <- number sp usize 0
      pure (pack sp (App "Enumerate" t) [self,zero])
    ("take",[count]) -> do
      unify sp usize (exprTy count)
      pure (pack sp (App "Take" t) [self,count])
    (op,[fn]) | op `elem` ["map","filter"] -> do
      let wrapper = if op == "map" then "Map" else "Filter"
      pure (pack sp (App2 wrapper t (exprTy fn)) [self,fn])
    (op,[other]) | op `elem` ["zip","chain"] -> do
      right <- prepare env sp False other
      let u = exprTy right
      if op == "zip" then pure (pack sp (App2 "Zip" t u) [self,right]) else do
        second <- expectDriver env sp u
        -- The pinned compiler leaves the blanket IntoIterator projection
        -- opaque in chain's TypeEqual constraint. A collection resolves to
        -- its concrete iterator normally. A direct iterator cannot do so.
        given <- walk (exprTy other)
        prepared <- walk u
        when (given == prepared) (semError sp "E2308: unresolved IntoIterator item type for chain")
        unify sp (element driver) (element second)
        pure (Expr (App2 "Chain" t u) sp (EEnumVariant (QualName ["Chain"]) 0 (tuple sp [self,right])))
    _ | name == "peek" || name `elem` mutable ->
          if not (Projection.isTemporary self) then byRef
          else if method then byValue
          else semError sp "iterator reference requires a mutable variable"
      | otherwise -> byValue
