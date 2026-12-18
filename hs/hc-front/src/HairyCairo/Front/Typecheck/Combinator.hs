-- | Corelib Option, Result and Nullable methods. Eager arguments and callback
-- environments are evaluated in source order before branching. Only the
-- selected arm runs its callback, including any panic or early return.
module HairyCairo.Front.Typecheck.Combinator (dispatch) where

import Control.Monad (forM_, unless, when)
import Control.Monad.State.Strict (StateT, lift, modify', runStateT)
import Data.Maybe (isJust)
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve (itemScope)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Builtin (intrinsic)
import HairyCairo.Front.Typecheck.Builtin.Signature qualified as Signature
import HairyCairo.Front.Typecheck.Callable qualified as Callable
import HairyCairo.Front.Typecheck.Closure qualified as Closure
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Pattern (variant)
import HairyCairo.Front.Typecheck.Projection qualified as Projection
import HairyCairo.Front.Types

type Check = Env -> S.Expr Span -> TC Expr
type Build = StateT [(VarId, Expr)] TC

stage :: Expr -> Build Expr
stage value = do
  key <- lift newVar
  modify' ((key,value):)
  pure (Expr (exprTy value) (exprSpan value) (EVar key))

common, optional, fallible, nullable :: [Text]
common = ["map","map_or","map_or_else","and_then","or_else","and","or","unwrap_or_else","unwrap_or_default"]
optional = ["ok_or","ok_or_else","is_some_and","is_none_or","filter","xor","flatten","take"]
fallible = ["map_err","ok","err","into_is_ok","into_is_err"]
nullable = ["deref_or","deref_or_else"]

dispatch :: Check -> Env -> Span -> Maybe Expr -> QualName -> S.Path Span -> [S.Arg Span] -> TC (Maybe Expr)
dispatch expression env sp receiver q path raw
  | method `notElem` (common <> optional <> fallible <> nullable) = pure Nothing
  | otherwise = case (receiver, raw) of
      (Just value, rest) -> attempt value rest
      (Nothing, first@(S.Arg at mods _):rest)
        | owner `elem` ["OptionTrait","ResultTrait","OptionFlattenTrait"] ||
          method `elem` nullable && owner `elem` ["NullableTrait","NullableImpl"] -> do
        value <- argument "self" first >>= expression env
        unless ((method == "take") == (S.ModRef `elem` mods)) (semError at "incorrect ref modifier")
        when (method == "take" && Projection.isTemporary value) (semError at "expected a mutable variable")
        attempt value rest
      _ -> pure Nothing
  where
    method = lastName q
    owner = lastName (QualName (itemScope q))
    attempt value rest = walk (exprTy value) >>= \case
      t@(App "Option" item) | method `elem` (common <> optional), owner /= "ResultTrait" ->
        Just <$> build expression env sp path value t item Nothing rest
      t@(App2 "Result" item err) | method `elem` (common <> fallible), owner /= "OptionTrait" ->
        Just <$> build expression env sp path value t item (Just err) rest
      t | container@(App "Nullable" item) <- peel t, method `elem` nullable -> do
        (_,_,adjusted) <- Signature.arguments env sp (isJust receiver) q path raw [value]
        case adjusted of
          [self] -> Just <$> build expression env sp path self container item Nothing rest
          _ -> semError sp "expected a nullable receiver"
      _ -> pure Nothing

argument :: Text -> S.Arg Span -> TC (S.Expr Span)
argument label (S.Arg sp mods clause) = do
  unless (null mods || label == "self" && mods == [S.ModRef]) (semError sp "unexpected argument modifier")
  let named name = unless (S.identText name == label) (semError sp ("E2124: expected argument " <> label))
  case clause of
    S.ArgUnnamed e -> pure e
    S.ArgNamed _ name e -> named name >> pure e
    S.ArgFieldInitShorthand _ name -> do
      named name
      pure (S.EPath (S.Path sp False [S.Segment sp name Nothing]))

build :: Check -> Env -> Span -> S.Path Span -> Expr -> Ty -> Ty -> Maybe Ty -> [S.Arg Span] -> TC Expr
build expression env sp path input container item err actuals = do
  (answer,bindings) <- runStateT run []
  let bind next (v,x) = Expr (exprTy next) sp (ELet (PBind v) x next)
  pure (foldl bind answer bindings)
  where
    method = case reverse (S.pathIdents path) of n:_ -> n; [] -> ""
    explicit = case reverse (S.pathSegments path) of
      segment:_ -> [argExpr x | Just gs <- [S.segGenerics segment], x <- S.gaArgs gs]
      [] -> []
    freshOutput = lift $ case explicit of
      [] -> freshType
      [value] -> parseType env value
      _ -> outside sp "explicit closure type arguments"
    unitValue = Expr unit sp (ETuple [])
    truth b = variant bool (if b then 1 else 0) unitValue sp
    some x = variant (option (exprTy x)) 0 x sp
    none t = variant (option t) 1 unitValue sp
    wrap t = maybe (option t) (result t) err
    branch t i x = variant t i x sp
    binders (App "Nullable" _) value = do
      present <- lift newVar
      let subject = intrinsic sp "match_nullable" (App "FromNullableResult" item) [value]
          wrapped = Expr (box item) sp (EVar present)
          unwrapped = intrinsic sp "unbox" item [wrapped]
          key = QualName ["FromNullableResult"]
          match yes no = Expr item sp (EMatch subject
            [MatchArmC (PVariant key 0 PWild) no, MatchArmC (PVariant key 1 (PBind present)) yes])
      pure (unwrapped,unitValue,match)
    binders valueTy value = do
      ok <- lift newVar
      failure <- lift newVar
      let ty = maybe unit id err
          match x y = Expr (exprTy x) sp (EMatch value
            [MatchArmC (PVariant (QualName [tyName valueTy]) 0 (PBind ok)) x,
             MatchArmC (PVariant (QualName [tyName valueTy]) 1 (PBind failure)) y])
      pure (Expr item sp (EVar ok), Expr ty sp (EVar failure), match)
    eager label arg = lift (argument label arg >>= expression env) >>= stage
    callback label arg inputs ret = do
      syntaxArg <- lift (argument label arg)
      let direct make = do
            (closure,bindings) <- lift make
            modify' (reverse bindings <>)
            lift $ do
              forM_ (closureCaptures closure) $ \(Param _ t _) -> require sp "Drop" [t]
              Closure.apply env sp closure [] inputs
      call <- case syntaxArg of
        S.EClosure at ps annotation _ body ->
          direct (Closure.defineExpected (Just (map exprTy inputs)) expression env at ps annotation body)
        S.EPath p | Just cl <- Closure.resolve env p -> direct (Closure.alias (S.pathAnn p) cl)
        _ -> do
          -- The callback expression itself is eager. Only its invocation
          -- is conditional, so a skipped branch still owns its captures.
          fn <- lift (expression env syntaxArg) >>= stage
          lift $ do
            require sp "Drop" [exprTy fn]
            Callable.local env sp fn [] inputs
      lift $ do
        unify sp (exprTy call) ret
        pure call {exprTy = ret}
    expect t e = lift (unify sp (exprTy e) t)
    dropType t = lift (require sp "Drop" [t])
    run = do
      value <- stage input
      (x,y,match) <- binders container value
      let errors = maybe [] (const [y]) err
          passthrough t = branch t 1 y
          opName = maybe "f" (const "op") err
          other = maybe "optb" (const "other") err
      case (method,actuals,err) of
        ("deref_or",[d],Nothing) -> do
          fallback <- eager "default" d
          expect item fallback
          dropType item
          pure (match x fallback)
        ("deref_or_else",[f],Nothing) -> do
          dropType item
          fallback <- callback "f" f [] item
          pure (match x fallback)
        ("map",[f],_) -> do
          t <- freshOutput
          out <- callback "f" f [x] t
          pure (match (branch (wrap t) 0 out) (passthrough (wrap t)))
        ("map_err",[f],Just _) -> do
          t <- freshOutput
          out <- callback "op" f [y] t
          pure (match (branch (result item t) 0 x) (branch (result item t) 1 out))
        ("map_or",[d,f],_) -> do
          t <- freshOutput
          fallback <- eager "default" d
          expect t fallback
          dropType t
          forM_ err dropType
          out <- callback "f" f [x] t
          pure (match out fallback)
        ("map_or_else",[d,f],_) -> do
          t <- freshOutput
          when (err == Nothing) (dropType t)
          fallback <- callback "default" d errors t
          out <- callback "f" f [x] t
          pure (match out fallback)
        ("unwrap_or_else",[f],_) -> do
          forM_ err dropType
          out <- callback "f" f errors item
          pure (match x out)
        ("unwrap_or_default",[],_) -> do
          forM_ err dropType
          pure (match x (Expr item sp (EIntrinsic "default" [] [])))
        ("and_then",[f],_) -> do
          t <- wrap <$> freshOutput
          out <- callback opName f [x] t
          pure (match out (passthrough t))
        ("or_else",[f],_) -> do
          t <- maybe (pure container) (const (result item <$> freshOutput)) err
          out <- callback opName f errors t
          pure (match (branch t 0 x) out)
        ("and",[arg],_) -> do
          t <- freshOutput
          dropType item
          dropType t
          forM_ err dropType
          out <- eager other arg
          expect (wrap t) out
          pure (match out (passthrough (wrap t)))
        ("or",[arg],_) -> do
          t <- maybe (pure container) (const (result item <$> freshOutput)) err
          dropType item
          forM_ err dropType
          dropType t
          out <- eager other arg
          expect t out
          pure (match (branch t 0 x) out)
        ("xor",[arg],Nothing) -> do
          dropType item
          out <- eager other arg
          expect container out
          (_,_,second) <- binders container out
          pure (match (second (none item) (some x)) out)
        ("ok_or",[arg],Nothing) -> do
          t <- freshOutput
          dropType t
          out <- eager "err" arg
          expect t out
          pure (match (branch (result item t) 0 x) (branch (result item t) 1 out))
        ("ok_or_else",[f],Nothing) -> do
          t <- freshOutput
          dropType t
          out <- callback "err" f [] t
          pure (match (branch (result item t) 0 x) (branch (result item t) 1 out))
        (name,[f],Nothing) | name `elem` ["is_some_and","is_none_or"] -> do
          test <- callback "f" f [x] bool
          pure (match test (truth (name == "is_none_or")))
        ("filter",[f],Nothing) -> do
          dropType item
          let snap = Expr (TySnapshot item) sp (ESnapshot x)
          test <- callback "predicate" f [snap] bool
          pure (match (Expr container sp (EIf test (some x) (none item))) (none item))
        ("flatten",[],Nothing) -> do
          t <- lift freshType
          lift (unify sp item (option t))
          pure (match x (none t))
        ("take",[],Nothing) -> do
          if Projection.isTemporary input then pure value else do
            write <- lift (Projection.assign env sp input (none item) Nothing)
            pure (Expr container sp (ESeq write value))
        ("ok",[],Just t) -> do
          dropType t
          dropType item
          pure (match (some x) (none item))
        ("err",[],Just t) -> do
          dropType item
          dropType t
          pure (match (none t) (some y))
        (name,[],Just t) | name `elem` ["into_is_ok","into_is_err"] -> do
          dropType item
          dropType t
          pure (match (truth (name == "into_is_ok")) (truth (name == "into_is_err")))
        _ -> lift (semError sp ("wrong number of arguments to " <> method))
