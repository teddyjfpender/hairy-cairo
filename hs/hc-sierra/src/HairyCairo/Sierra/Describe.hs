-- | Evaluates an operation's description at concrete generic arguments. The result is a
-- signature, a price and a flat code template, which the backend lowers without interpreting
-- names or types again.
module HairyCairo.Sierra.Describe
  ( specialise
  , tagOf
  ) where

import Control.Monad (foldM, unless, when)
import Control.Monad.Trans.State.Strict (StateT, execStateT, get, gets, modify')
import Control.Monad.Trans.Class (lift)
import Data.Maybe (isJust)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified HairyCairo.Sierra.Circuit as C
import HairyCairo.Sierra.Core
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Syntax

type Spec = Either RegistryError

type Env = Map String Datum

-- | A user type by its name in the descriptions.
tagOf :: Descriptions -> String -> UserTypeId
tagOf ds t = UserTypeId (Map.findWithDefault 0 t (dsTags ds))

specialise :: Descriptions -> Map TypeId C.Layout -> Registry -> String -> LongId -> Spec Libfunc
specialise ds layouts r name (LongId g args) = do
  op <- maybe (Left (Unsupported g name)) Right (Map.lookup g (dsOperations ds))
  start <- bindArgs (opParams op) args
  (env, paramTypes, pats) <- foldM header (start, [], []) (opLines op)
  coded <- case opCode op of
    Template cond _ -> eval env cond >>= bool
    _ -> pure False
  let templated = case opCode op of Template _ ss | coded -> Just ss; _ -> Nothing
  code <- maybe (pure Nothing) (fmap Just . template env pats) templated
  let cellsEnv = maybe (rawEnv env (map paramSize paramTypes) pats) codeEnv code
  outs <- concat <$> traverse (branches env) (opLines op)
  sigs <- traverse (\(e, o) -> branchSig e o) outs
  let noFall = null outs || any (\case NoFallthrough -> True; _ -> False) (opLines op)
      signature = Signature (map fst paramTypes) (map fst sigs) (if noFall then Nothing else Just 0)
      cellsOf (e, o) = traverse (\(e', Item _ cells _ _) -> eval (e' <> cellsEnv) cells >>= flat) =<< itemsOf e o
  body <- case (opCode op, code) of
    (Native n es, _) -> Algorithm n <$> evalArgs env es
    (_, Just c) -> do
      exits <- traverse (\(i, b@(_, o)) -> (exitLabel noFall i o,) <$> (cellsOf b >>= traverse (traverse slot))) (zip [0 :: Int ..] outs)
      pure (Steps (codeInputs c) (reverse (codeSteps c)) exits)
    _ -> Reuse <$> traverse cellsOf outs
  fact <- concat <$> traverse (\case Fact es -> evalArgs env es; _ -> pure []) (opLines op)
  pure (Libfunc g signature (map (fst . snd) sigs) (map (snd . snd) sigs) body fact)
  where
    bad :: String -> Spec a
    bad = Left . SpecializationError name

    exitLabel noFall i o = if i == 0 && not noFall then "Fallthrough" else outLabel o

    paramSize (t, _) = maybe 0 id (typeSize r t)

    bindArgs [] [] = pure Map.empty
    bindArgs [('*', k)] rest = Map.singleton k . VList <$> traverse argValue rest
    bindArgs ((c, k) : ps) (a : as) = do
      v <- argValue a
      case (c, v) of
        ('T', VType t) | isJust (lookupType r t) -> pure ()
        ('i', VInt _) -> pure ()
        ('f', VFun f) -> () <$ function f
        _ -> bad ("unexpected generic argument for " <> k)
      Map.insert k v <$> bindArgs ps as
    bindArgs _ _ = bad "wrong number of generic arguments"
    argValue = \case
      ArgType t -> pure (VType t)
      ArgValue v -> pure (VInt v)
      ArgUserFunc f -> pure (VFun f)
      ArgUserType t -> pure (VTag t)
      _ -> bad "unsupported generic argument"

    header (env, types, pats) = \case
      Let k e -> (\v -> (Map.insert k v env, types, pats)) <$> eval env e
      Need c msg -> do
        ok <- eval env c >>= bool
        unless ok (eval env msg >>= \case VStr m -> bad m; _ -> bad "unmet requirement")
        pure (env, types, pats)
      In ps -> do
        new <- concat <$> traverse (parameter env) ps
        let numbered = zip [length types ..] new
        -- A list over no parameters is still a list.
        let lists = Map.fromList [(k, VList []) | Param (Just _) (Whole (k, _)) _ <- ps]
        pure (lists <> env, types <> [(t, ()) | (t, _) <- new], pats <> [(i, t, p) | (i, (t, p)) <- numbered])
      _ -> pure (env, types, pats)
    parameter env = \case
      Params e -> eval env e >>= list >>= traverse (fmap (,Cells []) . typeId)
      Param Nothing p t -> (\v -> [(v, p)]) <$> (eval env t >>= typeId)
      Param (Just (k, l)) p t -> eval env l >>= list >>= traverse (\v -> (,p) <$> (eval (Map.insert k v env) t >>= typeId))

    branches env = \case
      Branch o -> case outEach o of
        Nothing -> pure [(env, o)]
        Just (k, l) -> do
          vs <- eval env l >>= list
          pure [(Map.insert k (VInt i) env, o) | (i, _) <- zip [0 ..] vs]
      _ -> pure []
    itemsOf env o = concat <$> traverse items (outItems o)
      where
        items it@(Item b _ _ _) = case b of
          Nothing -> pure [(env, it)]
          Just (k, l) -> do
            vs <- eval env l >>= list
            pure [(Map.insert k (VInt i) env, it) | (i, _) <- zip [0 ..] vs]
    branchSig env o = do
      outs <- itemsOf env o >>= traverse (\(e, Item _ _ t ref) -> OutVar <$> (eval e t >>= typeId) <*> (eval e ref >>= refInfo))
      ap <- evalArgs env (outAp o) >>= \case
        [VInt n] -> pure (ApKnown (fromInteger n))
        VStr rule : vs -> pure (ApRule rule vs)
        _ -> bad "malformed ap change"
      price <- evalArgs (env <> Map.fromList [(k, VStr k) | k <- resources]) (outCost o) >>= \case
        VStr rule : vs -> pure (PriceRule rule vs)
        VInt steps : more -> Price . (("steps", fromInteger steps) :) <$> pairs more
        _ -> bad "malformed price"
      newOnly <- eval env (outNewVars o) >>= bool
      let change = case ap of
            ApRule "@unknown" _ -> SApUnknown
            ApRule "@align" _ -> SApBranchAlign
            ApRule "@call" [VFun f] -> SApFunctionCall f
            _ -> SApKnown newOnly
      pure (BranchSig outs change, (ap, price))
    resources = ["hole", "rc", "rc96", "pedersen", "poseidon", "bitwise", "ecop", "addmod", "mulmod", "blake"]
    pairs = \case
      VStr k : VInt n : more -> ((k, fromInteger n) :) <$> pairs more
      [] -> pure []
      _ -> bad "malformed price"

    -- Values ------------------------------------------------------------------------------------

    int = \case VInt v -> pure v; _ -> bad "expected an integer"
    bool = \case VBool b -> pure b; _ -> bad "expected a condition"
    list = \case VList vs -> pure vs; _ -> bad "expected a list"
    typeId = \case VType t -> pure t; _ -> bad "expected a type"
    refInfo = \case VRef i -> pure i; _ -> bad "expected a reference kind"
    slot = \case VSlot s -> pure s; _ -> bad "expected a variable"
    flat = \case VList vs -> concat <$> traverse flat vs; v -> pure [v]
    function f = maybe (bad "unknown function") pure (Map.lookup f (regFunctions r))
    entry t = maybe (bad "unknown type argument") pure (lookupType r t)
    info t = teInfo <$> entry t
    range t = maybe (bad "not a numeric type") pure (typeRange r t)
    size t = maybe (bad "unsized type") (pure . toInteger) (typeSize r t)
    circuit t = maybe (bad "not a declared circuit") pure (Map.lookup t layouts)

    evalArgs env es = concat <$> traverse one es
      where
        one (Spread e) = eval env e >>= list
        one e = pure <$> eval env e

    eval :: Env -> Expr -> Spec Datum
    eval env = \case
      Num n -> pure (VInt n)
      Str s -> pure (VStr s)
      Tag t -> maybe (bad ("unknown tag " <> t)) (pure . VTag . UserTypeId) (Map.lookup t (dsTags ds))
      List es -> VList <$> evalArgs env es
      Spread _ -> bad "misplaced spread"
      Unary '!' e -> VBool . not <$> (eval env e >>= bool)
      Unary _ e -> VInt . negate <$> (eval env e >>= int)
      Index e i -> do
        vs <- eval env e >>= list
        k <- eval env i >>= int
        if k >= 0 && k < toInteger (length vs) then pure (vs !! fromInteger k) else bad "index out of range"
      Binary "&&" a b -> eval env a >>= bool >>= \x -> if x then eval env b else pure (VBool False)
      Binary "||" a b -> eval env a >>= bool >>= \x -> if x then pure (VBool True) else eval env b
      Binary "==" a b -> VBool <$> ((==) <$> eval env a <*> eval env b)
      Binary "!=" a b -> VBool <$> ((/=) <$> eval env a <*> eval env b)
      Binary o a b -> do
        x <- eval env a >>= int
        y <- eval env b >>= int
        when (o `elem` ["/", "%"] && y == 0 || o == "^" && y < 0) (bad "undefined arithmetic")
        pure $ case o of
          "+" -> VInt (x + y)
          "-" -> VInt (x - y)
          "*" -> VInt (x * y)
          "/" -> VInt (x `div` y)
          "%" -> VInt (x `mod` y)
          "^" -> VInt (x ^ y)
          "<" -> VBool (x < y)
          ">" -> VBool (x > y)
          "<=" -> VBool (x <= y)
          _ -> VBool (x >= y)
      Name k
        | Just v <- Map.lookup k env -> pure v
        | Just ([], e) <- Map.lookup k (dsFunctions ds) -> eval Map.empty e
        | Just b <- lookup k [("true", True), ("false", False)] -> pure (VBool b)
        | Just i <- lookup k refNames -> pure (VRef i)
        | otherwise -> concrete k []
      Call "if" [c, a, b] -> eval env c >>= bool >>= \x -> eval env (if x then a else b)
      Call "map" [Name k, l, e] -> eval env l >>= list >>= fmap VList . traverse (\v -> eval (Map.insert k v env) e)
      Call "filter" [Name k, l, e] -> eval env l >>= list >>= fmap VList . filterM' (\v -> eval (Map.insert k v env) e >>= bool)
      Call k es -> do
        vs <- evalArgs env es
        case Map.lookup k (dsFunctions ds) of
          Just (ps, e) | length ps == length vs -> eval (Map.fromList (zip ps vs)) e
          Just _ -> bad ("wrong number of arguments of " <> k)
          Nothing -> maybe (typeArgs vs >>= concrete k) id (primitive k vs)
    filterM' p xs = concat <$> traverse (\x -> (\b -> [x | b]) <$> p x) xs
    refNames =
      [ ("none", ZeroSized), ("cells", SimpleDerefs), ("local", NewLocalVar)
      , ("const", Deferred DConst), ("add", Deferred DAddConst), ("gen", Deferred DGeneric)
      ]
    typeArgs = traverse $ \case
      VType t -> pure (ArgType t)
      VInt v -> pure (ArgValue v)
      VTag t -> pure (ArgUserType t)
      VFun f -> pure (ArgUserFunc f)
      _ -> bad "invalid type argument"
    concrete gid as = maybe (Left (MissingDeclaration (name <> ": " <> gid))) (Right . VType) (Map.lookup (LongId gid as) (regTypeByLong r))

    primitive :: String -> [Datum] -> Maybe (Spec Datum)
    primitive k vs = case (k, vs) of
      ("error", [VStr m]) -> Just (bad m)
      ("min", _) -> Just (VInt . minimum <$> traverse int vs)
      ("max", _) -> Just (VInt . maximum <$> traverse int vs)
      ("sum", [VList xs]) -> Just (VInt . sum <$> traverse int xs)
      ("count", [VList xs]) -> Just (pure (VInt (toInteger (length xs))))
      ("range", [VInt n]) -> Just (pure (VList (map VInt [0 .. n - 1])))
      ("slice", [VList xs, VInt from, VInt n])
        | from >= 0 && n >= 0 && from + n <= toInteger (length xs) -> Just (pure (VList (take (fromInteger n) (drop (fromInteger from) xs))))
        | otherwise -> Just (bad "slice out of range")
      ("ceil_sqrt", [VInt n]) -> Just (pure (VInt (let s = isqrt n in if s * s /= n then s + 1 else s)))
      ("ascii", [VStr s]) -> Just (pure (VInt (foldl (\acc c -> acc * 256 + toInteger (fromEnum c)) 0 s)))
      ("numbered", [VStr s, VInt n]) -> Just (pure (VStr (s <> show n)))
      ("imm", [VInt n]) -> Just (pure (VImm n))
      ("same", [VInt n]) -> Just (pure (VRef (SameAsParam (fromInteger n))))
      ("part_of", [VInt n]) -> Just (pure (VRef (PartialParam (fromInteger n))))
      ("tmp", [VInt n]) -> Just (pure (VRef (NewTempVar (fromInteger n))))
      ("selector", [VInt n, VInt i]) -> Just (pure (VInt (toInteger (variantSelector (fromInteger n) (fromInteger i)))))
      ("search_depths", [VInt n, VBool b]) -> Just (pure (VList (map (VInt . toInteger) (enumMatchV2ApChanges b (fromInteger n)))))
      ("lo", [VType t]) -> Just (VInt . rangeLower <$> range t)
      ("up", [VType t]) -> Just (VInt . rangeUpper <$> range t)
      ("size", [VType t]) -> Just (VInt <$> size t)
      ("dup", [VType t]) -> Just (VBool . infoDuplicatable <$> info t)
      ("droppable", [VType t]) -> Just (VBool . infoDroppable <$> info t)
      ("storable", [VType t]) -> Just (VBool . infoStorable <$> info t)
      ("zst", [VType t]) -> Just (VBool . infoZeroSized <$> info t)
      ("is_type", [v]) -> Just (pure (VBool (case v of VType t -> isJust (lookupType r t); _ -> False)))
      ("is_int", [VType t]) -> Just ((\e -> VBool (case teCore e of TyUint _ -> True; TySint _ -> True; _ -> False)) <$> entry t)
      ("is", [VType t, VStr w]) -> Just ((\e -> VBool (wrapper (teCore e) == w)) <$> entry t)
      ("inner", [VType t]) -> Just $ entry t >>= \e -> case teCore e of
        TyNonZero u -> pure (VType u)
        TySnapshot u -> pure (VType u)
        TyBox u -> pure (VType u)
        TyConst u _ -> pure (VType u)
        _ -> bad "not a const type"
      ("members", [VType t]) -> Just $ entry t >>= \e -> case teCore e of
        TyStruct ms -> pure (VList (map VType ms))
        _ -> bad "not a struct"
      ("variants", [VType t]) -> Just $ entry t >>= \e -> case teCore e of
        TyEnum ts -> pure (VList (map VType ts))
        _ -> bad "not an enum"
      ("function", [VType t]) -> Just $ entry t >>= \e -> case teCore e of
        TyCoupon f -> VFun f <$ function f
        _ -> bad "expected a coupon for a declared function"
      ("params", [VFun f]) -> Just (VList . map VType . fnParamTypes <$> function f)
      ("rets", [VFun f]) -> Just (VList . map VType . fnRetTypes <$> function f)
      ("values", [VType t]) -> Just (either bad (pure . VList . map VInt) (constValues r t))
      ("circuit_inputs", [VType t]) -> Just (VInt . toInteger . C.inputEnd <$> circuit t)
      ("circuit_cells", [VType t]) -> Just (VInt . toInteger . C.cellCount <$> circuit t)
      ("circuit_adds", [VType t]) -> Just (VInt . toInteger . length . C.addGates <$> circuit t)
      ("circuit_muls", [VType t]) -> Just (VInt . toInteger . length . C.mulGates <$> circuit t)
      ("circuit_table", [VType t]) -> Just (VList . map VInt . C.descriptor <$> circuit t)
      ("circuit_offset", [VType t, VType gate]) -> Just $ circuit t >>= \l ->
        maybe (bad "gate is not in the circuit") (pure . VInt . (4 *) . toInteger) (Map.lookup gate (C.positions l))
      _ -> Nothing
    wrapper = \case
      TyNonZero _ -> "NonZero"
      TySnapshot _ -> "Snapshot"
      TyBox _ -> "Box"
      TyBoundedInt _ _ -> "BoundedInt"
      _ -> ""

    -- | Without code, a name stands for its argument's cells.
    rawEnv env sizes pats =
      let cells i = [VCell i j | j <- [0 .. sizes !! i - 1]]
          bound (i, _, p) = case p of
            Whole (k, _) -> [(k, VList (cells i))]
            Cells ks -> zip (map fst ks) (cells i)
       in Map.fromList (("all", VList (concatMap (\(i, _, _) -> cells i) pats)) : concatMap bound pats) <> env

    -- Templates ---------------------------------------------------------------------------------

    template env pats body = flip execStateT (Building env [] [] 0) $ do
      mapM_ (input env) pats
      mapM_ statement body
    input env (_, t, p) = do
      cells <- case p of
        Whole (k, m) | m `elem` [DerefAll, RawAll] -> do
          n <- lift (size t)
          slots <- traverse (const fresh) [1 .. n]
          known <- gets codeEnv
          -- One name may range over several parameters.
          let old = case Map.lookup k known of Just (VList vs) -> vs; _ -> []
          assign k (VList (old <> map VSlot slots))
          pure [(if m == RawAll then InRaw else InDeref, s) | s <- slots]
        Whole c -> pure <$> single c
        Cells cs -> concat <$> traverse (\c -> if snd c == DerefAll then lift (bad "misplaced cells") else pure <$> single c) cs
      modify' (\b -> b {codeInputs = codeInputs b <> [cells]})
      where
        single (k, m) = do
          s <- fresh
          assign k (VSlot s)
          mode <- case m of
            Buffer e -> InBuffer . fromInteger <$> lift (eval env e >>= int)
            DerefOrImm -> pure InDerefOrImm
            _ -> pure InDeref
          pure (mode, s)

    fresh = do
      b <- get
      codeNext b <$ modify' (\x -> x {codeNext = codeNext x + 1})
    emit s = modify' (\b -> b {codeSteps = s : codeSteps b})
    assign k v = unless (k == "_") (modify' (\b -> b {codeEnv = Map.insert k v (codeEnv b)}))
    value e = gets codeEnv >>= \env -> lift (eval env e)
    define k f = do
      s <- fresh
      emit (f s)
      assign k (VSlot s)
      pure s

    -- | A right-hand side: a value known now, a variable, a cell behind a pointer or a sum,
    -- difference, product or quotient of two variables.
    runtime e = do
      env <- gets codeEnv
      let known x = either (const Nothing) Just (eval env x)
          isSlot x = case known x of Just (VSlot s) -> Just s; _ -> Nothing
      case e of
        Binary o a b | any (isJust . isSlot) [a, b] -> (\x y -> Sum (head o) x y) <$> operand a <*> operand b
        Index p k | Just s <- isSlot p -> Cell s . fromInteger <$> lift (eval env k >>= int)
        _ -> lift (eval env e) >>= \case
          VSlot s -> pure (Var s)
          v -> pure (Known v)
    operand e = value e >>= \case
      VSlot s -> pure s
      VInt n -> constant n
      _ -> lift (bad "expected a variable or an integer")
    constant n = do
      s <- fresh
      s <$ emit (SConst s n)
    -- | A right-hand side as one variable.
    variable e = runtime e >>= \case
      Var s -> pure s
      Known (VInt n) -> constant n
      Known _ -> lift (bad "expected a variable or an integer")
      Cell p k -> fresh >>= \s -> s <$ emit (SAt s p k)
      Sum o a b -> fresh >>= \s -> s <$ emit (SLet s o a b)
    equate x e = runtime e >>= \case
      Sum o a b -> emit (SAssert x o a b)
      _ -> variable e >>= emit . SEqual x
    label e = gets codeEnv >>= \env -> case e of
      Name k | Nothing <- Map.lookup k env -> pure k
      _ -> lift (eval env e) >>= \case
        VStr s -> pure s
        _ -> lift (bad "expected a label")

    statement :: Stmt -> StateT Building (Either RegistryError) ()
    statement = \case
      Bind ks e -> runtime e >>= \rhs -> case (ks, rhs) of
        ([k], Known v) -> assign k v
        ([k], Var s) -> () <$ define k (`SCopy` s)
        ([k], Cell p i) -> () <$ define k (\s -> SAt s p i)
        ([k], Sum o a b) -> () <$ define k (\s -> SLet s o a b)
        _ -> lift (bad "malformed binding")
      Temps ks -> mapM_ (`define` STemp) ks
      -- The name keeps its previous meaning on the right-hand side.
      Store k e -> runtime e >>= \case
        Sum o a b -> do
          s <- fresh
          emit (STemp s)
          emit (SAssert s o a b)
          assign k (VSlot s)
        _ -> do
          v <- variable e
          s <- fresh
          emit (STemp s)
          emit (SEqual s v)
          assign k (VSlot s)
      StoreMaybe k e -> variable e >>= \v -> () <$ define k (`SMaybeTemp` v)
      Equal a e -> variable a >>= (`equate` e)
      QmEqual a e -> SQmEqual <$> variable a <*> variable e >>= emit
      Put b es -> variable b >>= \s -> mapM_ (\e -> variable e >>= emit . SPut s) es
      Get b ks -> variable b >>= \s -> mapM_ (`define` SGet s) ks
      IfNonZero e l -> SJumpNz <$> variable e <*> label l >>= emit
      Goto l -> label l >>= emit . SJump
      At l -> label l >>= emit . SLabel
      Fail -> emit SFail
      Unreachable -> emit SUnreachable
      AddAp e -> value e >>= lift . int >>= emit . SAddAp . fromInteger
      EmitHint k ins outs -> SHint k <$> traverse named ins <*> traverse named outs >>= emit
      When c yes no -> value c >>= lift . bool >>= \x -> mapM_ statement (if x then yes else no)
      Each k l body -> value l >>= lift . list >>= mapM_ (\v -> assign k v >> mapM_ statement body)
      Pad body -> do
        before <- gets codeSteps
        modify' (\b -> b {codeSteps = []})
        mapM_ statement body
        inside <- gets codeSteps
        modify' (\b -> b {codeSteps = SPad (reverse inside) : before})
      Do outs k es -> do
        Procedure ps rs body <- maybe (lift (bad ("unknown procedure " <> k))) pure (Map.lookup k (dsProcedures ds))
        vs <- traverse argument es
        unless (length ps == length vs && (null outs || length outs == length rs)) (lift (bad ("wrong number of arguments of " <> k)))
        caller <- gets codeEnv
        modify' (\b -> b {codeEnv = Map.fromList (zip ps vs)})
        mapM_ statement body
        results <- traverse (value . Name) (if null outs then [] else rs)
        modify' (\b -> b {codeEnv = caller})
        mapM_ (uncurry assign) (zip outs results)
      where
        named (k, e) = (k,) <$> variable e
        -- An unbound capitalised name passes a label.
        argument e = gets codeEnv >>= \env -> case e of
          Name k | k >= "A", k < "a", Map.notMember k env, Map.notMember k (dsFunctions ds) -> pure (VStr k)
          _ -> lift (eval env e)

data Rhs = Known !Datum | Var !Int | Cell !Int !Int | Sum !Char !Int !Int

data Building = Building
  { codeEnv :: !Env
  , codeInputs :: ![[(Input, Int)]]
  , codeSteps :: ![Step]
  , codeNext :: !Int
  }

-- | Integer square root (floor).
isqrt :: Integer -> Integer
isqrt n
  | n < 2 = n
  | otherwise = go n
  where
    go x = let y = (x + n `div` x) `div` 2 in if y >= x then x else go y
