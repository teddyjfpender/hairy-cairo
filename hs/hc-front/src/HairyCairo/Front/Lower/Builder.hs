-- | Structured Core to flat SSA. The mutable state is the compiler's current
-- block cursor, not mutable target memory. Each branch starts from the same
-- input environment. A join names new SSA values only where branches differ.
module HairyCairo.Front.Lower.Builder
  ( Build, lowerFn, lowerFnFor, lowerPanicHelpers, failAt, refuse, invalid, at, source, currentFn, isMetered, currentTarget, findFn
  , varType, getVar, setVar, getImplicit, setImplicit, freshVar
  , invoke, effect, one, split, splitResults, splitCondition, withFallback, withInlineReturns, explicitReturn
  , enumCase, branchBool, finish, halt
  , construct, deconstruct, enum, literalValue, constantExpr, constantOf, unitValue, boolValue, snapshot
  , arrayOf, panic, panicLiteral, panicFelt, panicArray, outOfGas, propagatePanic, functionCall, takeRef
  , typesOf, outputs, returns, squashDict, squashHelpers
  ) where

import Control.Monad (foldM, forM, forM_, unless, when, zipWithM_)
import Control.Monad.Except (ExceptT (..), MonadError, catchError, runExceptT, throwError)
import Control.Monad.State.Strict (MonadState, StateT, gets, modify', runStateT)
import Data.List (elemIndex, nub, sortOn, transpose)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Types
import HairyCairo.Sierra.Target (CairoTarget (..), defaultCairoTarget)

data Key = Local VarId | Builtin Ty
  deriving stock (Eq, Ord, Show)

-- Each arm inherits the constants defined along its dominating path.
-- A join retains the pre-branch cache, excluding sibling-only definitions.
data Cursor = Cursor BlockId [LStatement] (Map Key LVar) (Map (Op,[LVar]) [LVar])

type Exit = ([LVar], Cursor, Set LVar)

data Context = Context
  { program :: Program
  , cairoVersion :: CairoTarget
  , metered :: Bool
  , function :: FnDecl
  , location :: Span
  , nextBlock :: !Int
  , variables :: !(Map LVar LVarInfo)
  , immediateTypes :: !(Map LVar Ty)
  , blocks :: !(Map BlockId LBlock)
  , resources :: !(Set LVar)
  , requestedPanics :: [Maybe Integer]
  , conditions :: [(Bool,Exit)]
  , inlineReturns :: Maybe [Exit]
  , cursor :: !Cursor
  }

-- The inner exception exits the current arm after emitting a terminator.
-- A diagnostic uses the outer Either and cannot be caught by another arm.
newtype Build a = Build (ExceptT () (StateT Context (Either FrontError)) a)
  deriving newtype (Functor, Applicative, Monad, MonadState Context, MonadError ())

instance MonadFail Build where
  fail = failAt . T.pack

failWith :: Text -> Text -> Build a
failWith code msg = do
  sp <- gets location
  n <- gets (nameText . fnName . function)
  Build (ExceptT (throwError (FrontError code sp (n <> ": " <> msg))))

failAt, refuse, invalid :: Text -> Build a
failAt = failWith "FE-LOW-1"
refuse = failWith "FE-LOW-0"
invalid = failWith "FE-SEM-1"

source :: Build Program
source = gets program

typesOf :: Build (Map QualName TypeDecl)
typesOf = gets (progTypes . program)

currentFn :: Build FnDecl
currentFn = gets function

isMetered :: Build Bool
isMetered = gets metered

currentTarget :: Build CairoTarget
currentTarget = gets cairoVersion

findFn :: QualName -> Build FnDecl
findFn name = do
  p <- source
  case filter ((== name) . fnName) (progFns p) of
    [f] -> pure f
    _ -> failAt ("unresolved function " <> nameText name)

at :: Span -> Build a -> Build a
at sp action = do
  old <- gets location
  modify' (\s -> s {location = sp})
  x <- action
  modify' (\s -> s {location = old})
  pure x

-- A nonpanicking procedure carries only its implicit and ref outputs.
-- Unit is still part of a PanicResult's success tuple when it may panic.
voidResult :: FnDecl -> Bool
voidResult f = fnNoPanic f && fnReturn f == unit

-- A loop's input order follows uses. Its extra returns follow changes.
-- Apply the same permutation to the return types, returned values and
-- the caller's reference destinations.
refParameters :: FnDecl -> [a] -> [a]
refParameters f values = map snd (sortOn rank [(v,x) | (Param v _ True,x) <- zip (fnParams f) values])
  where rank (v,_) = maybe maxBound id (elemIndex v (fnRefOrder f))

outputs :: FnDecl -> [Ty]
outputs f = map paramTy (refParameters f (fnParams f)) <> [fnReturn f | not (voidResult f)]

-- An always-diverging function has no success tuple, even if it accepts
-- mutable arguments. Its panicking ABI is just the raw panic data.
valuesReturned :: FnDecl -> [Ty]
valuesReturned f
  | fnNoPanic f = outputs f
  | fnReturn f == never = [panicData]
  | otherwise = [panicResult (outputs f)]

returns :: FnDecl -> [Ty]
returns f = fnImplicits f <> valuesReturned f

lowerFn :: Bool -> Program -> FnDecl -> Build LVar -> Either FrontError (LFunction, [Maybe Integer])
lowerFn = lowerFnFor defaultCairoTarget

lowerFnFor :: CairoTarget -> Bool -> Program -> FnDecl -> Build LVar -> Either FrontError (LFunction, [Maybe Integer])
lowerFnFor target gasEnabled prog f action = do
  let entry = BlockId 0
      ps = fnImplicits f <> map paramTy (fnParams f)
      vs = take (length ps) (map LVar [0 ..])
      info = Map.fromList (zip vs [LVarInfo t (exprSpan (fnBody f)) | t <- ps])
      inputs = Map.fromList (zip (map Builtin (fnImplicits f) <> map (Local . paramVar) (fnParams f)) vs)
      initial = Context prog target gasEnabled f (exprSpan (fnBody f)) 1 info mempty mempty
        (Set.fromList [v | (v,t) <- zip vs ps, resource t]) [] [] Nothing (Cursor entry [] inputs Map.empty)
      Build lower = action >>= finish
  (_, ctx) <- runStateT (runExceptT lower) initial
  let fn = LFunction (fnName f) vs (returns f) (variables ctx) (blocks ctx) entry
  unless (length (blockOrder fn) == Map.size (blocks ctx))
    (lowError (exprSpan (fnBody f)) "unreachable block in lowered function")
  pure (fn, reverse (requestedPanics ctx))

freshVar :: Ty -> Build LVar
freshVar ty = do
  sp <- gets location
  i <- gets (LVar . Map.size . variables)
  modify' (\s -> s {variables = Map.insert i (LVarInfo ty sp) (variables s)})
  pure i

varType :: LVar -> Build Ty
varType v = gets (Map.lookup v . variables) >>= maybe (failAt ("missing value " <> decimal v)) (pure . lvarTy)

changeCursor :: (Cursor -> Cursor) -> Build ()
changeCursor f = modify' (\s -> s {cursor = f (cursor s)})

getKey :: Key -> Build LVar
getKey k = do
  Cursor _ _ env _ <- gets cursor
  maybe (failAt ("missing input " <> decimal k)) pure (Map.lookup k env)

setKey :: Key -> LVar -> Build ()
setKey k v = changeCursor (\(Cursor b ss env cache) -> Cursor b ss (Map.insert k v env) cache)

getVar :: VarId -> Build LVar
getVar = getKey . Local

setVar :: VarId -> LVar -> Build ()
setVar = setKey . Local

getImplicit :: Ty -> Build LVar
getImplicit = getKey . Builtin

setImplicit :: Ty -> LVar -> Build ()
setImplicit = setKey . Builtin

takeRef :: Expr -> Build VarId
takeRef (Expr _ _ (ERef v)) = pure v
takeRef _ = failAt "ref argument was not resolved"

newBlock :: Build BlockId
newBlock = do
  i <- gets nextBlock
  modify' (\s -> s {nextBlock = i + 1})
  pure (BlockId i)

terminate :: Cursor -> BlockEnd -> Build ()
terminate (Cursor b ss _ _) end = do
  exists <- gets (Map.member b . blocks)
  when exists (failAt "block terminated twice")
  modify' (\s -> s {blocks = Map.insert b (LBlock (reverse ss) end) (blocks s)})

halt :: BlockEnd -> Build a
halt end = do
  c <- gets cursor
  terminate c end
  throwError ()

invoke :: Op -> [LVar] -> [Ty] -> Build [LVar]
invoke op args tys = do
  outs <- traverse freshVar tys
  case (op,args,outs) of
    (Op "const_as_immediate" [Type ty],[],[v]) ->
      modify' (\s -> s {immediateTypes = Map.insert v ty (immediateTypes s)})
    _ -> pure ()
  track args outs
  changeCursor (\(Cursor b ss env cache) -> Cursor b (Invoke op args outs : ss) env cache)
  pure outs

effect :: [Ty] -> Op -> [LVar] -> [Ty] -> Build [LVar]
effect builtins op args tys = do
  inputs <- traverse getImplicit builtins
  outputs' <- invoke op (inputs <> args) (builtins <> tys)
  let (replaced, outs) = splitAt (length builtins) outputs'
  zipWithM_ setImplicit builtins replaced
  pure outs

one :: Op -> [LVar] -> Ty -> Build LVar
one op@(Op name _) args t = do
  -- Copying is made explicit by the normal ownership pass at each use.
  prog <- source
  let literal = name == "const_as_immediate"
             || (name == "struct_construct" && t == unit)
             || (name == "enum_init" && t == bool)
      emit = do [v] <- invoke op args [t]; pure v
  if not (literal && copyable prog t && droppable prog t) then emit else do
    Cursor _ _ _ cache <- gets cursor
    let key = (op,args)
    case Map.lookup key cache of
      Just [v] -> pure v
      _ -> do
        v <- emit
        changeCursor (\(Cursor b ss env _) -> Cursor b ss env (Map.insert key [v] cache))
        pure v

type Alternative = ([Ty], [LVar] -> Build LVar)

split :: [Ty] -> Op -> [LVar] -> [Alternative] -> Build LVar
split builtins op args alternatives = do
  [out] <- splitResults builtins op args [(ts, fmap pure . act) | (ts,act) <- alternatives]
  pure out

-- Branches of a conversion can produce independent limbs. Merge these
-- fields first, so both paths agree on stack order before constructing
-- the result and no composite has to cross branch_align.
splitResults :: [Ty] -> Op -> [LVar] -> [([Ty], [LVar] -> Build [LVar])] -> Build [LVar]
splitResults builtins op args alternatives = do
  start@(Cursor _ _ initial cache) <- gets cursor
  inherited <- inheritedCache cache
  site <- gets location
  active <- gets resources
  bs <- traverse getImplicit builtins
  arms <- forM alternatives $ \(ts, act) -> do
    bid <- newBlock
    outs <- traverse freshVar (builtins <> ts)
    pure (MatchArmL bid outs, act)
  terminate start (EndMatch op (bs <> args) (map fst arms))
  exits <- fmap catMaybes $ forM arms $ \(MatchArmL b outs, act) -> do
    modify' (\s -> s {cursor = Cursor b [] initial inherited, location = site, resources = active})
    track args outs
    let (updates, values) = splitAt (length builtins) outs
    zipWithM_ setImplicit builtins updates
    exitFields (act values)
  modify' (\s -> s {location = site})
  mergeExits start exits

-- Only inherit stable references. A projected parameter still has its
-- fixed frame address after an unknown call. Carrying a projection
-- of a temporary into a sibling arm can require extra local slots.
inheritedCache :: Map (Op,[LVar]) [LVar] -> Build (Map (Op,[LVar]) [LVar])
inheritedCache cache = do
  f <- currentFn
  let parameters = length (fnImplicits f) + length (fnParams f)
      keep (Op "const_as_immediate" _,_) _ = True
      keep (Op n _,[LVar v]) _ =
        v < parameters && n `elem` ["struct_deconstruct","struct_snapshot_deconstruct"]
      keep _ _ = False
  pure (Map.filterWithKey keep cache)

exitOf :: Build LVar -> Build (Maybe Exit)
exitOf act = exitFields (pure <$> act)

exitFields :: Build [LVar] -> Build (Maybe Exit)
exitFields act = (do
  v <- act
  c <- gets cursor
  r <- gets resources
  pure (Just (v,c,r))) `catchError` const (pure Nothing)

-- Local returns in an expanded function are ordinary value edges to the
-- end of that expansion. Arguments are outside this scope. Nested calls
-- save the surrounding exits, just as splitCondition saves its tests.
-- A real panic still terminates the caller and contributes no join edge.
withInlineReturns :: Build LVar -> Build LVar
withInlineReturns body = do
  start <- gets cursor
  site <- gets location
  parent <- gets inlineReturns
  modify' (\s -> s {inlineReturns = Just []})
  normal <- exitOf body
  Just early <- gets inlineReturns
  modify' (\s -> s {inlineReturns = parent, location = site})
  [value] <- mergeExits start (reverse early <> catMaybes [normal])
  pure value

explicitReturn :: Build LVar -> Build LVar -> Build LVar
explicitReturn local outer = gets inlineReturns >>= \case
  Nothing -> outer
  Just _ -> do
    v <- local
    c <- gets cursor
    r <- gets resources
    modify' (\s -> s {inlineReturns = (([v],c,r):) <$> inlineReturns s})
    throwError ()

-- A short-circuit expression can reach the same continuation from
-- several tests. Record the live cursor on each edge. The continuation
-- itself runs once in the merged environment, without a temporary bool
-- or a second dispatch. Nested conditions save the outer list of edges.
splitCondition :: ((Bool -> Build LVar) -> Build LVar) -> Build LVar -> Build LVar -> Build LVar
splitCondition tests yes no = splitPaths tests [(True,yes),(False,no)] False

-- Several checks may select the same fallback, while the ordinary path
-- continues computing a value. Keep each incoming implicit state, merge
-- only at the shared fallback, then join its value to the normal result.
withFallback :: (Build LVar -> Build LVar) -> Build LVar -> Build LVar
withFallback attempt fallback = splitPaths (\choose -> attempt (choose False)) [(False,fallback)] True

splitPaths :: ((Bool -> Build LVar) -> Build LVar) -> [(Bool,Build LVar)] -> Bool -> Build LVar
splitPaths tests alternatives keepResult = do
  start <- gets cursor
  site <- gets location
  parent <- gets conditions
  modify' (\s -> s {conditions = []})
  let capture chosen = do
        c <- gets cursor
        r <- gets resources
        modify' (\s -> s {conditions = (chosen,([],c,r)) : conditions s})
        throwError ()
  residual <- exitOf (tests capture)
  paths <- gets (reverse . conditions)
  modify' (\s -> s {conditions = parent, location = site})
  case residual of
    Just _ | not keepResult -> failAt "conditional did not select a successor"
    _ -> pure ()
  exits <- forM alternatives $ \(chosen,act) ->
    case [edge | (side,edge) <- paths, side == chosen] of
      [] -> pure Nothing
      incoming -> do
        modify' (\s -> s {location = site})
        [] <- mergeExits start incoming
        exitOf act
  modify' (\s -> s {location = site})
  [out] <- mergeExits start (catMaybes (residual : exits))
  pure out

mergeExits :: Cursor -> [Exit] -> Build [LVar]
mergeExits (Cursor _ _ initial cache) exits =
  case exits of
    [] -> throwError ()
    [(v, c, r)] -> modify' (\s -> s {cursor = c, resources = r}) >> pure v
    _ -> do
      join <- newBlock
      -- Lexically local bindings of an arm do not escape its scope.
      let keys = Map.keys initial
          row (vs, Cursor _ _ env _, _) = vs <> [Map.findWithDefault old k env | (k, old) <- Map.toList initial]
          rows = map row exits
      merged <- forM (transpose rows) $ \case
        [] -> failAt "empty join"
        x : xs | all (== x) xs -> pure x
               | otherwise -> do
                   ty <- varType x
                   others <- traverse varType xs
                   unless (all (== ty) others) (failAt ("incompatible types at join " <> decimal (ty : others)))
                   freshVar ty
      let project ((_,_,r), incoming) =
            let ids = Map.fromList (zip incoming merged)
            in Set.map (\v -> Map.findWithDefault v v ids) r
      case map project (zip exits rows) of
        r : rs | all (== r) rs -> modify' (\s -> s {resources = r})
        _ -> refuse "different dictionary ownership at branch join"
      forM_ (zip exits rows) $ \((_, end, _), incoming) ->
        terminate end (EndGoto join [(to, v) | (to,v) <- zip merged incoming, to /= v])
      let (outs,values) = splitAt (length merged - length keys) merged
      inherited <- inheritedCache cache
      changeCursor (const (Cursor join [] (Map.fromList (zip keys values)) inherited))
      pure outs

snapshot :: LVar -> Build LVar
snapshot v = do
  t <- varType v
  out <- freshVar (TySnapshot t)
  changeCursor (\(Cursor b ss env cache) -> Cursor b (Invoke (typed "snapshot_take" t) [v] [v,out] : ss) env cache)
  pure out

construct :: Ty -> [LVar] -> Build LVar
construct t args = one (typed "struct_construct" t) args t

-- An SSA identity is unique throughout the function. This reverse map
-- records facts about a value already in scope and is never used to
-- introduce a value across a merge or from an unrelated branch.
constantOf :: LVar -> Build (Maybe Ty)
constantOf v = gets (Map.lookup v . immediateTypes)

deconstruct :: LVar -> Build [LVar]
deconstruct v = do
  t <- varType v
  ds <- typesOf
  prog <- source
  ts <- maybe (failAt ("expected a product " <> tyName t)) pure (members ds t)
  let op = if peel t /= t && not (sierraCopy ds (peel t)) then "struct_snapshot_deconstruct" else "struct_deconstruct"
      key = (typed op (peel t),[v])
      splitFields = invoke (fst key) [v] ts
      reusable u = copyable prog u && droppable prog u
  -- Share repeated projections of an immutable SSA value. Keep every
  -- operation on linear variables visible to the ownership pass.
  if not (all reusable (t:ts)) then splitFields else do
    Cursor _ _ _ cache <- gets cursor
    case Map.lookup key cache of
      Just values -> pure values
      Nothing -> do
        -- The earlier profile materializes a single wide constant and
        -- projects it. The current one folds each requested limb. Both
        -- keep a full word passed to another function as a single Const.
        target <- currentTarget
        immediate <- if target == Cairo222 then constantOf v else pure Nothing
        let component (GType c@(TyCon (QualName ["Const"]) (GType u : _))) = Just (u,c)
            component _ = Nothing
        values <- case immediate of
          Just (TyCon (QualName ["Const"]) (GType u : parts))
            | u == t, t `elem` [uint 256,uint 512]
            , Just fields <- traverse component parts, map fst fields == ts ->
                traverse (\(ty,c) -> one (typed "const_as_immediate" c) [] ty) fields
          _ -> splitFields
        changeCursor (\(Cursor b ss env current) -> Cursor b ss env (Map.insert key values current))
        pure values

enum :: Ty -> Int -> LVar -> Build LVar
enum t i payload = one (Op "enum_init" [Type t, Value (toInteger i)]) [payload] t

enumCase :: LVar -> [LVar -> Build LVar] -> Build LVar
enumCase v arms = do
  t <- varType v
  ds <- typesOf
  ts <- maybe (failAt ("expected an enum " <> tyName t)) pure (variants ds t)
  unless (length ts == length arms) (failAt "incorrect number of enum arms")
  let op = if peel t /= t && not (sierraCopy ds (peel t)) then "enum_snapshot_match" else "enum_match"
  split [] (typed op (peel t)) [v] [([u], \xs -> do [x] <- pure xs; arm x) | (u,arm) <- zip ts arms]

branchBool :: LVar -> Build LVar -> Build LVar -> Build LVar
branchBool cond yes no = enumCase cond [const no, const yes]

literalValue :: Ty -> Integer -> Build LVar
literalValue t n = do
  case t of
    App "NonZero" _ | n == 0 -> invalid "zero value for NonZero"
    _ -> pure ()
  one (typed "const_as_immediate" (constant t n)) [] t

constant :: Ty -> Integer -> Ty
constant ty value =
  let limbs :: Int -> [GenericArgC]
      limbs k = [GType (constant (uint 128) (value `div` (base ^ i) `mod` base)) | i <- [0..k-1]]
      base = 2 ^ (128 :: Int)
      payload = case ty of
        Named "u256" -> limbs 2
        Named "u512" -> limbs 4
        App "NonZero" inner -> [GType (constant inner value)]
        _ -> [GConst (ConstInt value)]
  in TyCon (QualName ["Const"]) (GType ty : payload)

-- A boxed literal is represented by a nested Const type, including the
-- selector of each enum. Keep calls and variable uses on the ordinary
-- path so we never skip an effect or disguise a move.
constantExpr :: Expr -> Maybe Ty
constantExpr (Expr t _ node) =
  let apply payload = TyCon (QualName ["Const"]) (GType t : payload)
      productType fields = apply . map GType <$> traverse constantExpr fields
  in case node of
    ELit n | Just (lo,hi) <- integerRange t, lo <= n && n <= hi -> Just (constant t n)
    EConstruct _ fields -> productType fields
    ETuple fields -> productType fields
    EEnumVariant _ idx field -> do
      c <- constantExpr field
      pure (apply [GConst (ConstInt (toInteger idx)), GType c])
    _ -> Nothing

unitValue :: Build LVar
unitValue = construct unit []

boolValue :: Bool -> Build LVar
boolValue b = unitValue >>= enum bool (if b then 1 else 0)

arrayOf :: Ty -> [LVar] -> Build LVar
arrayOf t xs = do
  a <- one (typed "array_new" t) [] (array t)
  foldM (\arr item -> one (typed "array_append" t) [arr,item] (array t)) a xs

-- The standard library outlines each constant failure into a small shared
-- wrapper. Its payload is returned directly, without a second panic tag.
-- Record only the wrappers referenced by reachable lowering paths.
panicName :: Maybe Integer -> QualName
panicName Nothing = QualName ["core","panic_with_felt252"]
panicName (Just n) = QualName ["core","panic_with_const_felt252","<" <> decimal n <> ">"]

panicCall :: Maybe Integer -> [LVar] -> Build a
panicCall request args = do
  modify' (\s -> s {requestedPanics = request : requestedPanics s})
  one (Op "function_call" [UserFn (panicName request)]) args panicData >>= propagatePanic

panic :: Text -> Build a
panic = panicLiteral . shortString

panicLiteral :: Integer -> Build a
panicLiteral n = panicCall (Just n) []

panicFelt :: LVar -> Build a
panicFelt code = panicCall Nothing [code]

-- On a failed withdrawal the pending destructors run before constructing
-- the failure payload. The latter therefore needs no local across squash.
outOfGas :: Build a
outOfGas = cleanup [] >> panicLiteral (shortString "Out of gas")

lowerPanicHelpers :: Bool -> Program -> [Maybe Integer] -> Either FrontError [LFunction]
lowerPanicHelpers _ _ [] = pure []
lowerPanicHelpers gasEnabled p requests = forM (nub (requests <> [Nothing])) $ \request -> do
  let q = panicName request
      message = VarId 0
      params = case request of
        Just _ -> []
        Nothing -> [Param message felt False]
      f = FnDecl q [] [] params [] Map.empty panicData [] True InlineNever (Expr panicData unknownSpan (EIntrinsic "panic_payload" [] []))
  when (any ((== q) . fnName) (progFns p))
    (lowError unknownSpan ("duplicate core panic helper " <> nameText q))
  fmap fst $ lowerFn gasEnabled p f $ case request of
    Just n -> do
      v <- literalValue felt n
      one (Op "function_call" [UserFn (panicName Nothing)]) [v] panicData
    Nothing -> do
      v <- getVar message
      arr <- arrayOf felt [v]
      tag <- construct (Named "Panic") []
      construct panicData [tag,arr]

panicArray :: LVar -> Build a
panicArray dataArray = do
  tag <- construct (Named "Panic") []
  construct panicData [tag,dataArray] >>= propagatePanic

propagatePanic :: LVar -> Build a
propagatePanic dataVar = do
  f <- currentFn
  when (fnNoPanic f) (failAt "panic in a non-panicking function")
  cleanup []
  bs <- traverse getImplicit (fnImplicits f)
  val <- if fnReturn f == never then pure dataVar else enum (panicResult (outputs f)) 1 dataVar
  halt (EndReturn (bs <> [val]))

finish :: LVar -> Build a
finish v = do
  f <- currentFn
  when (fnReturn f == never && not (fnNoPanic f)) (failAt "reachable success return in a never function")
  refs <- traverse (getVar . paramVar) (refParameters f (fnParams f))
  let args = refs <> [v | not (voidResult f)]
  cleanup args
  bs <- traverse getImplicit (fnImplicits f)
  ret <- if fnNoPanic f then pure args else do
    pack <- construct (TyTuple (outputs f)) args
    boxed <- enum (panicResult (outputs f)) 0 pack
    pure [boxed]
  halt (EndReturn (bs <> ret))

functionCall :: Bool -> Callee -> [Expr] -> [LVar] -> Build LVar
functionCall tailPosition callee raw args = do
  (op,q) <- case callee of
    CallFn target [] -> pure ("function_call",target)
    CallCoupon target [] -> case reverse raw of
      Expr (Coupon ns gs) _ _ : _ | instantiate (QualName ns) gs == target ->
        pure ("coupon_call",target)
      _ -> failAt "coupon does not correspond to the monomorphic callee"
    _ -> failAt "expected a monomorphic callee"
  f <- findFn q
  refs <- traverse takeRef (refParameters f raw)
  let consume outs
        | voidResult f = zipWithM_ setVar refs outs >> unitValue
        | otherwise = case reverse outs of
            value : rest -> zipWithM_ setVar refs (reverse rest) >> pure value
            [] -> failAt "function with no result"
  outs <- effect (fnImplicits f) (Op op [UserFn q]) args (valuesReturned f)
  caller <- currentFn
  live <- gets resources
  -- Forward the callee result intact only when both success and failure have
  -- the same layout and no local cleanup or ref reordering is required.
  when (tailPosition && fnNoPanic f == fnNoPanic caller && fnReturn f == fnReturn caller
        && refs == map paramVar (refParameters caller (fnParams caller))
        && outputs f == outputs caller && Set.null live) $ do
    builtins <- traverse getImplicit (fnImplicits caller)
    halt (EndReturn (builtins <> outs))
  case outs of
    [payload] | not (fnNoPanic f), fnReturn f == never -> propagatePanic payload
    [wrapped] | not (fnNoPanic f) -> enumCase wrapped [\v -> deconstruct v >>= consume, propagatePanic]
    _ -> consume outs

-- Dictionaries have a Destruct impl rather than Drop. Track their SSA
-- ownership across calls, matches and early returns. An outstanding entry on
-- a panic path must first be finalised with the value type's zero default.
resource :: Ty -> Bool
resource t = nameOf t `elem` ["Felt252Dict", "Felt252DictEntry"]

track :: [LVar] -> [LVar] -> Build ()
track consumed created = do
  ts <- traverse varType created
  let added = Set.fromList [v | (v,t) <- zip created ts, resource t]
  modify' (\s -> s {resources = added <> (resources s Set.\\ Set.fromList consumed)})

-- The corelib squash method is #[inline(never)]. Share its sizeable
-- validator across explicit calls, implicit destruction and panic cleanup.
-- Each supported dictionary value type selects its own corelib witness.
squashName :: Ty -> QualName
squashName item =
  let impl | item == felt = "core::Felt252Felt252DictValue"
           | item == bool = "core::BoolFelt252DictValue"
           | App "Nullable" t <- item = "core::nullable::NullableFelt252DictValue" <> genericName [GType t]
           | Just (False,w) <- integerWidth item = "core::integer::U" <> decimal w <> "Felt252DictValue"
           | otherwise = tyName item
  in QualName ["core","dict","Felt252DictImpl","<" <> tyName item <> ", " <> impl <> ">","squash"]

squashDict :: Ty -> LVar -> Build LVar
squashDict item v = do
  [out] <- effect [rc,Named "SegmentArena",gas] (Op "function_call" [UserFn (squashName item)])
                  [v] [App "SquashedFelt252Dict" item]
  pure out

squashHelpers :: Bool -> Program -> [LFunction] -> Either FrontError [LFunction]
squashHelpers gasEnabled prog fs = traverse helper (Set.toAscList items)
  where
    items = Set.fromList
      [item | f <- fs, LBlock ss _ <- Map.elems (lfnBlocks f)
            , Invoke (Op "function_call" [UserFn q]) [_,_,_,d] _ <- ss
            , Just (LVarInfo (App "Felt252Dict" item) _) <- [Map.lookup d (lfnVars f)]
            , q == squashName item]
    helper item = do
      let v = VarId 0
          args = [Param v (App "Felt252Dict" item) False]
          out = App "SquashedFelt252Dict" item
          body = Expr out unknownSpan (EIntrinsic "dict_squash" [] [])
          declaration = FnDecl (squashName item) [] [] args [] Map.empty out
                        [rc,Named "SegmentArena",gas] True InlineNever body
      fst <$> lowerFn gasEnabled prog declaration (getVar v >>= squashPrimitive item)

squashPrimitive :: Ty -> LVar -> Build LVar
squashPrimitive item v = do
  [out] <- effect [rc,gas,Named "SegmentArena"] (typed "felt252_dict_squash" item)
                  [v] [App "SquashedFelt252Dict" item]
  pure out

cleanup :: [LVar] -> Build ()
cleanup returned = do
  live <- gets resources
  forM_ (Set.toAscList (live Set.\\ Set.fromList returned)) $ \v -> varType v >>= \case
    App "Felt252Dict" item -> squash item v
    App "Felt252DictEntry" item -> do
      def <- case item of
        App "Nullable" t -> one (typed "null" t) [] item
        _ | item == bool -> boolValue False
          | otherwise -> literalValue item 0
      one (typed "felt252_dict_entry_finalize" item) [v,def] (App "Felt252Dict" item) >>= squash item
    _ -> failAt "invalid tracked dictionary"
  where
    squash item v = do
      _ <- squashDict item v
      pure ()
