-- | Select IntoIterator and Iterator once, then build each mutable next
-- step from the selected protocol. Wrappers are ordinary typed structures.
-- Their state survives early exits, nested adapters and projected ref calls.
module HairyCairo.Front.Typecheck.Iterator.Protocol
  ( prepare, driverFor, expectDriver, forLoop, peekStep
  ) where

import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Builtin (borrow, intrinsic)
import HairyCairo.Front.Typecheck.Closure qualified as Closure
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Iterator.Core
import HairyCairo.Front.Typecheck.Range qualified as Range
import HairyCairo.Front.Typecheck.Traits qualified as Traits
import HairyCairo.Front.Types

-- Keep a bare array or span in a for loop unwrapped. Their iterator is a
-- one-field product and the existing fused pop-and-match lowering has no
-- need to construct it.
forLoop :: Env -> Span -> Expr -> VarId -> TC (Ty, Expr, Expr)
forLoop env sp input owner = do
  t <- walk (exprTy input)
  let cursor a op = pure (a,input,intrinsic sp op (option a) [ref sp t owner])
  case t of
    App "Array" a -> cursor a "array_pop_front"
    App "Span" a -> cursor (TySnapshot a) "span_pop_front"
    _ -> do
      iterator <- prepare env sp True input
      driver <- expectDriver env sp (exprTy iterator)
      next <- step driver owner
      pure (element driver,iterator,next)

prepare :: Env -> Span -> Bool -> Expr -> TC Expr
prepare env sp auto input = do
  t <- walk (exprTy input)
  let wrapper name item inner = pure (pack sp (App name item) [inner])
      custom = Traits.protocol env sp "IntoIterator" t >>= \case
        Just selected@(GImpl (QualName ns) gs) -> do
          output <- Traits.projection env sp selected "IntoIter"
          let call = CallFn (QualName (ns <> ["into_iter"])) gs
          pure (Expr output sp (ECall call [input]))
        Just _ -> outside sp "abstract IntoIterator witness"
        Nothing -> driverFor env sp t >>= \case
          Just _ -> pure input
          Nothing -> case t of
            TySnapshot inner | auto -> do
              require sp "Copy" [inner]
              prepare env sp auto (Expr inner sp (EDesnap input))
            TyCon (QualName ["$parameter",_]) _ -> outside sp "abstract iterable"
            _ -> semError sp ("E2137: no IntoIterator implementation for " <> tyName t)
  case t of
    App "Array" a -> wrapper "ArrayIter" a input
    App "Span" a -> wrapper "SpanIter" a input
    TySnapshot (App "Array" a) ->
      wrapper "SpanIter" a (intrinsic sp "span" (App "Span" a) [input])
    TySnapshot u@(App "Span" a) -> wrapper "SpanIter" a (Expr u sp (EDesnap input))
    TySnapshot (TyFixedArray a _) -> do
      require sp "Drop" [a]
      wrapper "SpanIter" a (intrinsic sp "fixed_span" (App "Span" a) [input])
    App "Option" a -> wrapper "OptionIter" a input
    App2 "Result" a err -> do
      require sp "Destruct" [a]
      require sp "Destruct" [err]
      x <- newVar
      let tag = QualName ["Result"]
          arms = [ MatchArmC (PVariant tag 0 (PBind x)) (some sp (value sp a x))
                 , MatchArmC (PVariant tag 1 PWild) (none sp a) ]
      wrapper "OptionIter" a (Expr (option a) sp (EMatch input arms))
    _ -> Range.prepare env sp input >>= maybe custom (pure . snd)

expectDriver :: Env -> Span -> Ty -> TC Driver
expectDriver env sp t = driverFor env sp t >>= \case
  Just driver -> pure driver
  Nothing -> semError sp ("E2137: no Iterator implementation for " <> tyName t)

driverFor :: Env -> Span -> Ty -> TC (Maybe Driver)
driverFor env sp ty = do
  t <- walk ty
  let simple item pop = pure (Just (Driver item pop))
      inner = expectDriver env sp
      numberAt = number sp usize
      single field item op = simple item $ \owner ->
        stored sp t owner [field] $ \case
          [v] -> pure (intrinsic sp op (option item) [ref sp field v])
          _ -> invalid
      pair a b item action = simple item $ \owner ->
        stored sp t owner [a,b] $ \case
          [x,y] -> action x y
          _ -> invalid
      invalid = semError sp "invalid iterator representation"
  case t of
    App family u | family `elem` ["IntRange","RangeIterator","RangeInclusiveIterator"] ->
      simple u (Range.pop env sp t u)
    App "ArrayIter" u -> single (array u) u "array_pop_front"
    App "SpanIter" u -> single (App "Span" u) (TySnapshot u) "span_pop_front"
    App "OptionIter" u -> simple u $ \owner -> do
      v <- newVar
      let p = PStruct (QualName ["OptionIter"]) [PBind v]
          reset = store sp owner (pack sp t [none sp u])
          resultExpr = after sp reset (value sp (option u) v)
      pure (Expr (option u) sp (ELet p (value sp t owner) resultExpr))
    App "Take" a -> do
      driver <- inner a
      let item = element driver
      pair a usize item $ \iter count -> do
        zero <- numberAt 0
        one <- numberAt 1
        let n = value sp usize count
            finished = intrinsic sp "eq" bool [n,zero]
            update = store sp count (intrinsic sp "sub" usize [n,one])
        next <- step driver iter
        pure (choice sp finished (none sp item) (after sp update next))
    App "Enumerate" a -> do
      driver <- inner a
      let item = TyTuple [usize,element driver]
      pair a usize item $ \iter count -> guardStep sp driver iter item $ \x -> do
        previous <- newVar
        one <- numberAt 1
        let n = value sp usize count
            update = store sp count (intrinsic sp "add" usize [n,one])
            output = some sp (tuple sp [value sp usize previous,x])
        pure (bind sp previous n (after sp update output))
    App2 "Map" a f@(Callable _ [arg] output _) -> do
      driver <- inner a
      unify sp (element driver) arg
      pair a f output $ \iter fn -> guardStep sp driver iter output $ \x ->
        some sp <$> Closure.invokeValue env sp (value sp f fn) [x]
    App2 "Filter" a f@(Callable _ [arg] output _) -> do
      driver <- inner a
      unify sp (TySnapshot (element driver)) arg
      unify sp bool output
      pair a f (element driver) $ \iter fn -> seek sp driver iter $ \x ->
        Closure.invokeValue env sp (value sp f fn) [borrow x]
    App2 "Zip" a b -> do
      first <- inner a
      second <- inner b
      let item = TyTuple [element first,element second]
      pair a b item $ \left right -> guardStep sp first left item $ \x ->
        guardStep sp second right item $ \y -> pure (some sp (tuple sp [x,y]))
    App2 "Chain" a b -> do
      first <- inner a
      second <- inner b
      unify sp (element first) (element second)
      simple (element first) (chainStep sp t a b first second)
    App2 "Peekable" a item -> do
      driver <- inner a
      unify sp item (element driver)
      simple item (buffered sp t a driver False)
    _ -> Traits.protocol env sp "Iterator" t >>= \case
      Just selected@(GImpl (QualName ns) gs) -> do
        item <- Traits.projection env sp selected "Item"
        let dst = CallFn (QualName (ns <> ["next"])) gs
        simple item $ \v -> pure (Expr (option item) sp (ECall dst [ref sp t v]))
      Just _ -> outside sp "abstract Iterator witness"
      Nothing -> pure Nothing

peekStep :: Env -> Span -> Ty -> VarId -> TC Expr
peekStep env sp ty owner = walk ty >>= \case
  t@(App2 "Peekable" a item) -> do
    require sp "Copy" [item]
    require sp "Drop" [item]
    inner <- expectDriver env sp a
    buffered sp t a inner True owner
  _ -> semError sp "E0002: peek requires a Peekable iterator"

-- A cached None records a peek at exhaustion. A subsequent next consumes
-- that cached answer too, without asking a non-fused iterator twice.
buffered :: Span -> Ty -> Ty -> Driver -> Bool -> VarId -> TC Expr
buffered sp t inner driver retain owner =
  let output = option (element driver)
      buffer = option output
  in stored sp t owner [inner,buffer] $ \case
    [iter,cache] -> do
      saved <- newVar
      out <- newVar
      load <- step driver iter
      let readCache = matchSome sp (value sp buffer cache) saved (value sp output saved) load
          response = value sp output out
          update = store sp cache (if retain then some sp response else none sp output)
      pure (bind sp out readCache (after sp update response))
    _ -> semError sp "invalid Peekable representation"

chainStep :: Span -> Ty -> Ty -> Ty -> Driver -> Driver -> VarId -> TC Expr
chainStep sp t a b first second owner = do
  left <- newVar
  right <- newVar
  tailId <- newVar
  let tag = QualName ["Chain"]
      output = option (element first)
      save i x = store sp owner (Expr t sp (EEnumVariant tag i x))
      both = save 0 (tuple sp [value sp a left,value sp b right])
      end v = do
        x <- newVar
        action <- step second v
        let only = save 1 (value sp b v)
        pure (bind sp x action (after sp only (value sp output x)))
  current <- newVar
  action <- step first left
  rest <- end right
  lastIter <- end tailId
  let yes = after sp both (some sp (value sp (element first) current))
      next = matchSome sp action current yes rest
      arms = [ MatchArmC (PVariant tag 0 (PTuple [PBind left,PBind right])) next
             , MatchArmC (PVariant tag 1 (PBind tailId)) lastIter ]
  pure (Expr output sp (EMatch (value sp t owner) arms))
