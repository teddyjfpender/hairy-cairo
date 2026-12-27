-- | Source ownership obligations, before replacing declared effects with
-- the effects of the actual call graph.
-- A successful concrete instantiation cannot supply a missing Copy or Drop
-- bound on a type parameter. This pass works backwards over typed Core.
-- Lower.Ownership still checks the actual SSA variables of every instance.
module HairyCairo.Front.Typecheck.Ownership (validateAbstract, validateConcrete, validateCaptures) where

import Control.Monad (foldM, forM, forM_, unless, when, zipWithM)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (descendants, written)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve (Index (sourceRanges), withdrawGas)
import HairyCairo.Front.Resolve.Source (sourceLocation, sourceName)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Fields qualified as Fields
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Nopanic (mayPanic)
import HairyCairo.Front.Types

-- Primitive values with unconditional Copy and Drop need no source checks.
data Resource = Resource
  { resourceType :: Ty
  , mayCopy :: Bool
  , mayDrop :: Bool
  , mayUnwind :: Bool
  }

-- An unused resource on a panic-only path can be disposed of with
-- PanicDestruct. An ordinary path needs Drop or Destruct.
data Need = Need
  { live :: Set VarId
  , panicOnly :: Bool
  , nextUse :: Map VarId Span -- only for messages
  }

-- | Whether two demands ask for the same.
agrees :: Need -> Need -> Bool
agrees a b = live a == live b && panicOnly a == panicOnly b

data Context = Context
  { resources :: Map VarId Resource
  , origins :: Map VarId VarId
  , returnTo :: Need
  , loopEdges :: Maybe (Need, Need) -- break, continue
  , verifying :: Bool
  }

empty :: Need
empty = Need Set.empty False Map.empty

rigid :: Ty -> Bool
rigid = \case
  Coupon _ _ -> True
  TyCon (QualName ["$parameter", _]) _ -> True
  TyCon _ gs -> any rigid (typedArgs gs)
  TyTuple ts -> any rigid ts
  TySnapshot _ -> False
  TyFixedArray t _ -> rigid t
  TyClosure _ ts -> any rigid ts
  TyVar _ -> False

-- Instantiate the ordinary structural capability checker with just the
-- type parameter's declared impls. Destruct does not confer Drop on a
-- container holding the value, so only propagate Copy and Drop themselves.
declaration :: Env -> Program -> Program
declaration env program =
  let parameters = Map.fromList [(q, facts env t)
        | GType t@(TyCon q@(QualName ["$parameter", _]) _) <- Map.elems (generics env)]
   in program {progDerives = parameters <> progDerives program}

validateAbstract :: Env -> Program -> [Param] -> Expr -> TC ()
validateAbstract env program params body = do
  let abstract = declaration env program
  split <- Fields.separate abstract rigid params body
  validate rigid env abstract params split

-- A callable Copy closure is invoked through Fn and its environment must
-- still be droppable. FnOnce consumes a non-Copy environment. If Copy is
-- unknown for an opaque type, neither implementation is guaranteed.
validateCaptures :: Env -> Program -> Set QualName -> Closure -> TC ()
validateCaptures env program called cl = do
  let abstract = declaration env program
      okToDrop t = destructible abstract t || Set.member "Destruct" (facts env t)
      obviouslyLinear (App "Array" _) = True
      obviouslyLinear (Coupon _ _) = True
      obviouslyLinear (TyCon q _) = maybe False (Set.notMember "Copy") (Map.lookup q (progDerives program))
      obviouslyLinear _ = False
      sp = closureSite cl
  types <- traverse (\(Param _ t _) -> walk t) (closureCaptures cl)
  if all (copyable abstract) types
    then unless (all okToDrop types) (semError sp "E3002: unused closure value (missing Drop)")
    else when (Set.member (closureName cl) called && any rigid types && not (any obviouslyLinear types))
      (semError sp "E2138: closure invocation requires a Copy or known non-Copy environment")

-- Check source moves before erasing no-op aliases and before lowering can
-- observe that a potentially panicking function happens to be infallible.
validateConcrete :: Env -> Program -> [Param] -> Expr -> TC ()
validateConcrete env program params body = do
  let tracked t = case t of
        Coupon _ _ -> True
        TySnapshot _ -> False
        TyCon q _ | Map.member q (progTypes program) -> not (copyable program t && droppable program t)
        App "Array" _ -> True
        App family _ | family `elem` ["Felt252Dict","Felt252DictEntry"] -> True
        App family _ | family `elem` ["Range","RangeInclusive","RangeIterator","RangeInclusiveIterator"] -> True
        TyCon (QualName [family]) _
          | family `elem` ["ArrayIter","OptionIter","ByteArrayIter","ByteSpanIter","Take","Enumerate","Map","Filter","Zip","Chain","Peekable"] -> True
        Callable _ _ _ captures -> any tracked captures
        Named "ByteArray" -> True
        TyCon _ args -> any tracked (typedArgs args)
        TyTuple ts -> any tracked ts
        TyFixedArray ty _ -> tracked ty
        _ -> False
  when (any (\(Param _ t _) -> tracked t) params || any (tracked . exprTy) (descendants body))
    (validate tracked env program params body)

facts :: Env -> Ty -> Set Text
facts env t = Set.fromList [lastName q | (q,[GType u]) <- assumptions env, u == t]

validate :: (Ty -> Bool) -> Env -> Program -> [Param] -> Expr -> TC ()
validate tracked env abstract params body = do
  initialValues <- fmap Map.unions $ forM params $ \(Param v t _) -> binding v <$> walk t
  let returned = Set.fromList [v | Param v _ True <- params, Map.member v initialValues]
      exit = empty {live = returned}
      context = Context initialValues Map.empty exit Nothing True
  before <- visit context body exit
  finishBindings context (exprSpan body) initialValues Nothing before
  where
    resource t =
      let known name = Set.member name (facts env t)
          copy = known "Copy" || copyable abstract t
          discard = known "Drop" || known "Destruct" || destructible abstract t
      in Resource t copy discard (discard || known "PanicDestruct")
    binding v t = if tracked t then Map.singleton v (resource t) else Map.empty
    origin ctx v = Map.findWithDefault v v (origins ctx)
    sameValue ctx v demand = any ((== origin ctx v) . origin ctx) (live demand)
    -- Report the later use, as the official compiler does. The move is correct
    -- on its own.
    failCopy sp v demand r =
      let sources = sourceRanges (index env)
          called at = maybe "a value" (\name -> "`" <> name <> "`") (sourceName sources (scope env) at)
          line at = case reverse . Text.splitOn ":" <$> sourceLocation sources (scope env) at of
            Just (column : row : _ : _) -> " at " <> row <> ":" <> column
            _ -> ""
          reason = tyName (resourceType r) <> " (missing Copy)"
      in case Map.lookup v (nextUse demand) of
        Just again | again /= sp ->
          semError again ("E3001: use after move of " <> called again <> ", moved" <> line sp <> ": " <> reason)
        Just _ -> semError sp ("E3001: use after move of " <> called sp <> " in the next round of the loop: " <> reason)
        Nothing -> semError sp ("E3001: use after move of " <> called sp <> ": " <> reason)
    failDrop sp r = semError sp ("E3002: unused value of " <> tyName (resourceType r) <> " (missing Drop). Use the value, or add #[derive(Drop)] to its type")
    discardable ctx sp unwind r = when (verifying ctx) $
      unless (if unwind then mayUnwind r else mayDrop r) (failDrop sp r)
    dropAt ctx sp unwind v = forM_ (Map.lookup v (resources ctx)) (discardable ctx sp unwind)
    canPanic ctx sp demand = mapM_ (dropAt ctx sp True) (live demand)
    dropUnused ctx sp ty = do
      t <- walk ty
      when (tracked t) (discardable ctx sp False (resource t))
    -- A let alias can share the original value if an extant name is
    -- demanded again. Consuming it twice is checked separately below.
    finishBindings ctx sp additions alias demand =
      forM_ (Map.toList additions) $ \(v,r) ->
        unless (Set.member v (live demand) || maybe False (\a -> sameValue ctx a demand) alias)
          (discardable ctx sp (panicOnly demand) r)

    consume ctx sp v demand = case Map.lookup v (resources ctx) of
      Nothing -> pure demand
      Just r -> do
        when (verifying ctx && Set.member v (live demand) && not (mayCopy r)) (failCopy sp v demand r)
        pure (using sp v demand)
    borrow ctx sp v demand = case Map.lookup v (resources ctx) of
      Nothing -> pure demand
      Just r -> do
        unless (Set.member v (live demand)) (discardable ctx sp (panicOnly demand) r)
        pure (using sp v demand)
    using sp v demand = demand {live = Set.insert v (live demand), nextUse = Map.insert v sp (nextUse demand)}
    define ctx sp v demand = do
      unless (Set.member v (live demand)) (dropAt ctx sp (panicOnly demand) v)
      pure demand {live = Set.delete v (live demand)}
    join ctx sp left right = do
      let missing from other =
            forM_ (live from Set.\\ live other) $ \v ->
              unless (sameValue ctx v other) (dropAt ctx sp (panicOnly other) v)
      missing left right
      missing right left
      pure (Need (live left <> live right) (panicOnly left && panicOnly right) (nextUse left <> nextUse right))

    bindings ctx sp ty alias pat = do
      t <- walk ty
      let productBindings ps = case members (declarations env) t of
            Just ts -> Map.unions <$> zipWithM (\u -> bindings ctx sp u Nothing) ts ps
            Nothing -> outside sp "abstract product pattern"
      case pat of
        PBind v -> pure (binding v t)
        PWild -> case alias of
          Just _ -> pure Map.empty
          Nothing -> dropUnused ctx sp t >> pure Map.empty
        PLit _ -> pure Map.empty
        PTuple ps -> productBindings ps
        PStruct _ ps -> productBindings ps
        PVariant _ i payload -> case drop i <$> variants (declarations env) t of
          Just (u : _) -> bindings ctx sp u Nothing payload
          _ -> outside sp "abstract enum pattern"

    scoped ctx sp ty alias pat action after = do
      additions <- bindings ctx sp ty alias pat
      let aliases = case (pat,alias) of
            (PBind v,Just a) -> Map.insert v (origin ctx a) (origins ctx)
            _ -> origins ctx
          inside = ctx {resources = additions <> resources ctx, origins = aliases}
      before <- visit inside action after
      finishBindings ctx sp additions alias before
      case (pat, alias) of
        (PWild, Just v) | not (sameValue ctx v before) -> dropUnused ctx sp ty
        _ -> pure ()
      pure before {live = live before Set.\\ Map.keysSet additions}

    -- A catch-all reached only for the remaining enum tags drops their
    -- payloads. It must not require Drop for tags handled by earlier arms.
    matchArms ctx sp value arms after = do
      t <- walk (exprTy value)
      let selected = Set.fromList [i | MatchArmC (PVariant _ i _) _ <- arms]
          arm (MatchArmC PWild action)
            | Just ts <- variants (declarations env) t = do
                forM_ (zip [0..] ts) $ \(i,u) ->
                  unless (Set.member i selected) (dropUnused ctx sp u)
                visit ctx action after
          arm (MatchArmC pat action) = scoped ctx sp t Nothing pat action after
      traverse arm arms >>= \case
        [] -> pure empty
        x:xs -> foldM (join ctx sp) x xs

    inputs ctx args start = foldM (\d e -> visit ctx e d) start (reverse args)
    call ctx sp kind args after = do
      let refs = [v | Expr _ _ (ERef v) <- args]
          byValue = [a | a <- args, case exprKind a of ERef _ -> False; _ -> True]
      beforeOutputs <- foldM (\d v -> define ctx sp v d) after refs
      beforeRefs <- foldM (\d v -> consume ctx sp v d) beforeOutputs refs
      before <- inputs ctx byValue beforeRefs
      -- Diagnose a second move of the same input before the derivative
      -- unwind obligation. The panic path still sees the post-input set.
      when (mayPanic (index env) kind) (canPanic ctx sp beforeOutputs)
      pure before

    -- Compute live inputs to a back edge before enforcing linearity. A
    -- provisional empty back edge would incorrectly discard loop state.
    loop ctx sp value after = do
      -- A loop is a helper call. A variable written in its body is a
      -- reference parameter and is also returned when the helper exits.
      let refs = written value `Set.intersection` Map.keysSet (resources ctx)
          exit = after {live = live after <> refs}
          frame d = ctx {loopEdges = Just (exit,d)}
          solve old = do
            entering <- visit (frame old) {verifying = False} value old
            let next = Need (live old <> live entering) False (nextUse old <> nextUse entering)
            if agrees next old then pure old else solve next
      edge <- solve empty
      before <- visit (frame edge) value edge
      forM_ (refs Set.\\ live after) (dropAt ctx sp (panicOnly after))
      canPanic ctx sp after {live = live after Set.\\ refs}
      when (repeats value && withdrawGas (index env))
        (canPanic ctx sp before)
      pure before

    visit ctx (Expr _ sp kind) after = case kind of
      ELit _ -> pure after
      EVar v -> consume ctx sp v after
      ERef v -> consume ctx sp v after
      EAssign v rhs -> define ctx sp v after >>= visit ctx rhs
      ELet (PTuple ps) (Expr _ _ (ETuple xs)) action
        | length ps == length xs, all isVariable xs -> do
            let alias (pat, val) rest = Expr (exprTy action) sp (ELet pat val rest)
            visit ctx (foldr alias action (zip ps xs)) after
      ELet pat value action -> do
        let alias = case exprKind value of EVar v -> Just v; _ -> Nothing
        before <- scoped ctx sp (exprTy value) alias pat action after
        visit ctx value before
      ESeq first second -> do
        before <- visit ctx second after
        case exprKind first of
          EVar _ -> pure before -- A bare expression statement has no consuming operation.
          _ -> dropUnused ctx sp (exprTy first) >> visit ctx first before
      ECall _ args -> call ctx sp kind args after
      -- The primitive representation records the operands without the
      -- implicit borrows. Derive introduces them after monomorphisation.
      EIntrinsic op _ args | op `elem` ["eq","ne"] ->
        call ctx sp kind (map snapshotOf args) after
      EIntrinsic _ _ args -> call ctx sp kind args after
      EConstruct _ args -> inputs ctx args after
      EEnumVariant _ _ e -> visit ctx e after
      ETuple args -> inputs ctx args after
      EMember owner _ -> visit ctx owner after
      EMatch value arms -> matchArms ctx sp value arms after >>= visit ctx value
      EIf test yes no -> do
        left <- visit ctx yes after
        right <- visit ctx no after
        join ctx sp left right >>= visit ctx test
      ELoop value -> loop ctx sp value after
      EBreak x -> do
        let target = maybe empty fst (loopEdges ctx)
        maybe (pure target) (\e -> visit ctx e target) x
      EContinue -> pure (maybe empty snd (loopEdges ctx))
      EReturn e -> visit ctx e (returnTo ctx)
      ESnapshot e -> case exprKind e of
        EVar v -> borrow ctx sp v after
        EDesnap x -> visit ctx x after
        _ -> dropUnused ctx sp (exprTy e) >> visit ctx e after
      EDesnap e -> visit ctx e after
      EPanic e -> visit ctx e empty {panicOnly = True}
    isVariable = \case Expr _ _ EVar{} -> True; _ -> False

-- Normal completion repeats only in tail position. An explicit continue
-- also takes a back edge from a branch in the middle of the block.
repeats :: Expr -> Bool
repeats = edge True
  where
    edge atEnd (Expr ty _ kind) = case kind of
      EContinue -> True
      ELet _ value next -> edge False value || edge atEnd next
      ESeq value next -> edge False value || edge atEnd next
      EIf test yes no -> edge False test || edge atEnd yes || edge atEnd no
      EMatch val arms -> edge False val || any (\(MatchArmC _ e) -> edge atEnd e) arms
      _ -> atEnd && ty /= never
