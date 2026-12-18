-- | Corelib Range and RangeInclusive. Half-open ranges over Sierra's
-- supported integers use IntRange. An inclusive iterator carries a final
-- exhausted bit so that yielding the maximum integer never increments it.
module HairyCairo.Front.Typecheck.Range
  ( value, prepare, pop, dispatch
  ) where

import Control.Monad (forM_, unless, when)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Builtin (borrow, intrinsic)
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Operator qualified as Operator
import HairyCairo.Front.Typecheck.Projection qualified as Projection
import HairyCairo.Front.Types

new :: Span -> Ty -> [Expr] -> Expr
new sp t = Expr t sp . EConstruct (QualName [tyName t])

bind :: Span -> Pattern -> Expr -> Expr -> Expr
bind sp pattern' arg body = Expr (exprTy body) sp (ELet pattern' arg body)

variable :: Span -> Ty -> VarId -> Expr
variable sp t = Expr t sp . EVar

truth :: Span -> Bool -> Expr
truth sp yes = Expr bool sp (EEnumVariant (QualName ["bool"]) (if yes then 1 else 0)
                           (Expr unit sp (ETuple [])))

value :: Span -> Bool -> Expr -> Expr -> TC Expr
value sp inclusive start end = do
  unify sp (exprTy start) (exprTy end)
  let t = App (if inclusive then "RangeInclusive" else "Range") (exprTy start)
  pure (new sp t [start,end])

range, iterator :: Text -> Bool
range family = family `elem` ["Range","RangeInclusive"]
iterator family = family `elem` ["IntRange","RangeIterator","RangeInclusiveIterator"]

-- Return Nothing for unrelated iterables. Resolve the item type before
-- checking the loop body. In particular, two untyped numeric endpoints
-- default to felt252 and cannot infer a range iterator from its uses.
prepare :: Env -> Span -> Expr -> TC (Maybe (Ty, Expr))
prepare env sp expr = walk (exprTy expr) >>= \case
  App family item | iterator family -> pure (Just (item,expr))
  t@(App family item) | range family -> do
    numeric <- numericHole item
    when numeric (semError sp "E2311: no IntoIterator implementation for felt252 ranges")
    case item of
      TyCon (QualName ["$parameter",_]) _ -> outside sp "generic range iteration"
      _ -> pure ()
    width <- case integerWidth item of
      Just (_, width) | width <= 256 -> pure width
      _ -> semError sp ("E2137: no IntoIterator implementation for " <> tyName t)
    let fast = family == "Range" && width <= 128
        create lo hi
          | fast = pure (intrinsic sp "int_range_try_new" (App "IntRange" item) [lo,hi])
          | family == "RangeInclusive" = do
              empty <- Operator.binary env sp S.BGT lo hi
              pure (new sp (App "RangeInclusiveIterator" item) [lo,hi,empty])
          | otherwise = do
              before <- Operator.binary env sp S.BLT lo hi
              pure (new sp (App "RangeIterator" item) [Expr item sp (EIf before lo hi),hi])
    resultExpr <- case exprKind expr of
      -- Preserve evaluation order and the direct Sierra form for 0..n.
      EConstruct _ [lo,hi] | fast -> create lo hi
      _ -> do
        a <- newVar
        b <- newVar
        initialValue <- create (variable sp item a) (variable sp item b)
        let fields = PStruct (QualName [tyName t]) [PBind a,PBind b]
        pure (bind sp fields expr initialValue)
    pure (Just (item,resultExpr))
  _ -> pure Nothing

-- Each step saves the value and updates the iterator before entering the
-- loop body. A continue on the final inclusive value sees an exhausted
-- iterator, even when the body runs nested loops or returns early.
pop :: Env -> Span -> Ty -> Ty -> VarId -> TC Expr
pop env sp t item ident = case t of
  App "IntRange" _ -> pure (intrinsic sp "int_range_pop_front" (option item) [Expr t sp (ERef ident)])
  _ -> do
    cursor <- newVar
    bound <- newVar
    endFlag <- newVar
    let inclusive = nameOf t == "RangeInclusiveIterator"
        current = variable sp item cursor
        final = variable sp item bound
        flag = variable sp bool endFlag
        fields = [cursor,bound] ++ [endFlag | inclusive]
        pattern' = PStruct (QualName [tyName t]) (map PBind fields)
        old = [current,final] ++ [flag | inclusive]
        output = option item
        resultAt i arg = Expr output sp (EEnumVariant (QualName ["Option"]) i arg)
        returned state out = Expr output sp (ESeq (Expr unit sp (EAssign ident (new sp t state))) out)
        none = resultAt 1 (Expr unit sp (ETuple []))
        some = resultAt 0 current
    lastStep <- Operator.binary env sp S.BEqEq current final
    one <- number sp item 1
    advance <- Operator.binary env sp S.BPlus current one
    let finished = if inclusive then flag else lastStep
        progress = returned ([advance,final] ++ [flag | inclusive]) some
        next | inclusive = Expr output sp (EIf lastStep (returned [current,final,truth sp True] some) progress)
             | otherwise = progress
        response = Expr output sp (EIf finished (returned old none) next)
    pure (bind sp pattern' (variable sp t ident) response)

-- Receiver methods on ranges require the appropriate trait in scope.
-- Explicit trait calls have their own argument and snapshot checks.
dispatch :: Env -> Span -> QualName -> Bool -> S.Path Span -> [S.Arg Span] -> [Expr] -> TC (Maybe Expr)
dispatch env sp q method path raw args = case args of
  owner : rest | name `elem` ["contains","is_empty","clone","into_iter","next"] -> do
    t <- walk (exprTy owner)
    case peel t of
      carrier@(App family item)
        | range family && name `elem` ["contains","is_empty"]
          || (range family || iterator family) && name == "clone" -> do
            let trait = if name == "clone" then "Clone" else family <> "Trait"
            when (method && name /= "clone" && not (visible trait))
              (semError sp ("E0002: method requires " <> trait))
            signature trait (if name == "clone" then carrier else item) ["item" | name == "contains"]
            unless (method || t == TySnapshot carrier)
              (semError sp "range method expects a snapshot")
            let receiver = if t == carrier then borrow owner else owner
            Just <$> inspect env sp carrier item receiver name rest
        | (range family || iterator family), name == "into_iter" -> do
            signature "IntoIterator" carrier []
            unless (t == carrier) (semError sp "into_iter takes the range by value")
            fmap snd <$> prepare env sp owner
        | iterator family, name == "next" -> do
            signature "Iterator" carrier []
            unless (t == carrier) (semError sp "next requires a mutable iterator")
            reference <- case exprKind owner of
              ERef _ -> pure (Just owner)
              EVar _ -> Just <$> Projection.mutableRef env owner
              EMember _ _ -> Just <$> Projection.mutableRef env owner
              _ -> pure Nothing
            resultExpr <- case reference of
              Just ref -> Projection.updateRef env sp ref (pop env sp t item)
              Nothing -> do
                v <- newVar
                bind sp (PBind v) owner <$> pop env sp t item v
            pure (Just resultExpr)
      _ -> pure Nothing
  _ -> pure Nothing
  where
    name = lastName q
    table = index env
    ns = scope env
    visible trait =
      let matches candidate = case resolve table ns sp [candidate] of
            Right target -> lastName target == trait && itemScope target `elem` [["core","ops"],["core","ops","range"]]
            _ -> False
          imports = [lastName key | key <- Map.keys (aliases table), itemScope key == ns]
          glob = any (`elem` [["core","ops"],["core","ops","range"]]) (Map.findWithDefault [] ns (wildcards table))
       in glob || any matches (trait:imports)
    signature trait generic other = do
      let names = ["self" | not method] <> other
          parameters = genericArgs path
      unless (method || lastName (QualName (itemScope q)) == trait)
        (semError sp ("expected " <> trait <> "::" <> name))
      unless (length names == length raw) (semError sp "incorrect range method argument count")
      forM_ (zip names raw) $ \(expected,S.Arg at mods clause) -> do
        let label n = unless (S.identText n == expected) (semError at ("E2124: expected argument " <> expected))
        unless ((S.ModRef `elem` mods) == (expected == "self" && name == "next"))
          (semError at "incorrect ref modifier")
        case clause of
          S.ArgNamed _ n _ -> label n
          S.ArgFieldInitShorthand _ n -> label n
          _ -> pure ()
      case parameters of
        [] -> pure ()
        [arg] | not method -> parseType env arg >>= unify sp generic
        _ -> semError sp "incorrect generic arguments for range method"

inspect :: Env -> Span -> Ty -> Ty -> Expr -> Text -> [Expr] -> TC Expr
inspect env sp carrier item receiver name args = do
  ident <- newVar
  let saved = variable sp (TySnapshot carrier) ident
      field i = Expr (TySnapshot item) sp (EMember saved i)
      start = field 0
      end = field 1
      inclusive = nameOf carrier == "RangeInclusive"
      compareValues = Operator.binary env sp
  answer <- case (name,args) of
    ("clone",[]) -> do
      require sp "Copy" [item]
      let extract t e = Expr t sp (EDesnap e)
          copyMember i t = extract t (Expr (TySnapshot t) sp (EMember saved i))
      pure $ case members (declarations env) carrier of
        Just fields -> new sp carrier (zipWith copyMember [0..] fields)
        Nothing -> extract carrier saved
    ("is_empty",[])
      | inclusive -> compareValues S.BGT start end
      | otherwise -> do
          nonempty <- compareValues S.BLT start end
          pure (intrinsic sp "not" bool [nonempty])
    ("contains",[input]) -> do
      unify sp (exprTy input) (TySnapshot item)
      key <- newVar
      let candidate = variable sp (TySnapshot item) key
      lower <- compareValues S.BLE start candidate
      upper <- compareValues (if inclusive then S.BLE else S.BLT) candidate end
      pure (bind sp (PBind key) input (Expr bool sp (EIf lower upper (truth sp False))))
    _ -> semError sp "invalid range method call"
  pure (bind sp (PBind ident) receiver answer)
