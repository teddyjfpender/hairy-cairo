{-# LANGUAGE OverloadedStrings #-}

-- | Write an entry point as one tree: calls opened, joins copied, and each value stored only where an
-- operation needs it in a cell. Matches on known variants and checked operations that ran before on
-- the same operands go away. Equal ends of failing paths are shared.
--
-- This module only proposes. @hc-check sierra-improves@ compares the result with the original program.
module HairyCairo.Opt.Unfold
  ( Signatures
  , Unfolded (..)
  , decodeSignatures
  , Prices
  , decodePrices
  , unfold
  ) where

import Control.Monad (foldM, unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict
import Data.Aeson (Value, eitherDecodeStrict', withObject, (.:))
import Data.Aeson.Types (Parser, parseEither)
import qualified Data.ByteString as BS
import Data.List (isInfixOf, isPrefixOf, isSuffixOf, nub, partition)
import qualified Data.Map.Lazy as Lazy
import qualified Data.Map.Strict as Map
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import qualified Data.Text as T
import HairyCairo.Opt.Sierra
import HairyCairo.Sierra.Program

-- * Signatures

-- | What the pinned compiler says about each declared operation (@hc-oracle signatures@).
data Signatures = Signatures
  { signatures :: !(Map.Map LibfuncId Signature)
  , widths :: !(Map.Map TypeId Int)
  }

data Signature = Signature
  { params :: ![(Allow, TypeId)]
  , _outcomes :: ![(Bool, [(Form, TypeId)])]
  -- ^ whether each branch moves the stack by a known amount, and its results
  }

-- | The forms that an operand may have besides a cell.
data Allow = Allow {allowDeferred :: !Bool, allowConst :: !Bool, _allowAdd :: !Bool}

-- | How the compiler refers to a value.
data Form = Cell | Constant | Added | Deferred | Of !Int | Parts ![Form]
  deriving stock (Eq, Show)

decodeSignatures :: BS.ByteString -> Either String Signatures
decodeSignatures raw = eitherDecodeStrict' raw >>= parseEither file
  where
    file = withObject "signatures" $ \o -> do
      rows <- o .: "signatures" >>= traverse row
      pure (Signatures (Map.fromList [(l, s) | (l, s, _) <- rows]) (Map.fromList (concat [w | (_, _, w) <- rows])))
    row :: Value -> Parser (LibfuncId, Signature, [(TypeId, Int)])
    row = withObject "signature" $ \o -> do
      l <- LibfuncId <$> o .: "id"
      ps <- o .: "params" >>= traverse param
      bs <- o .: "branches" >>= traverse branch
      pure (l, Signature [(a, t) | (a, t, _) <- ps] [(k, [(f, t) | (f, t, _) <- rs]) | (k, rs) <- bs], [(t, n) | (_, t, n) <- ps] <> [(t, n) | (_, rs) <- bs, (_, t, n) <- rs])
    param = withObject "param" $ \o -> do
      allow <- Allow <$> o .: "deferred" <*> o .: "const" <*> o .: "add_const"
      (,,) allow <$> (TypeId <$> o .: "type") <*> o .: "cells"
    branch = withObject "branch" $ \o -> do
      ap <- o .: "ap"
      rs <- o .: "results" >>= traverse result
      pure ("Known" `T.isPrefixOf` ap, rs)
    result = withObject "result" $ \o -> do
      form <- shape . T.unpack <$> o .: "reference"
      (,,) form <$> (TypeId <$> o .: "type") <*> o .: "cells"
    shape r
      | "Deferred(Const)" == r = Constant
      | "Deferred(AddConst)" == r = Added
      | "Deferred" `isPrefixOf` r = Deferred
      | "Param" `isInfixOf` r, (n, _) : _ <- reads (dropWhile (`notElem` ("0123456789" :: String)) r) = Of n
      | otherwise = Cell

decodePrices :: BS.ByteString -> Either String Prices
decodePrices raw = eitherDecodeStrict' raw >>= parseEither (withObject "prices" $ \o -> Map.fromList <$> (o .: "libfuncs" >>= traverse row))
  where
    row = withObject "libfunc" $ \o -> do
      name <- o .: "generic"
      branches <- o .: "branches"
      let builtin = case name :: String of "pedersen" -> 4050; "hades_permutation" -> 491; _ -> 0
      (,) . LibfuncId <$> o .: "id" <*> pure (map (+ builtin) branches)

-- * The tree

-- | A value of the unfolded function: a result, or something that costs nothing to build.
data Val
  = Var !Int
  | Const !LibfuncId !TypeId
  | Struct !TypeId ![Val]
  | Variant !TypeId !Integer !Val
  | Junk
  deriving stock (Eq, Ord, Show)

data Node
  = -- | An operation, which of its branches falls through, and what follows each.
    Do !LibfuncId ![Val] !Int ![([Int], Node)]
  | -- | The old program repeats an operation whose result is known. The checker finds the result by
    -- its name, so a value with that name has to live until here.
    Keep ![Int] !Node
  | -- | The results, and whether the function fails.
    Done ![Val] !Bool
  | -- | A place with a number, which other paths can come to.
    Place !Int !Node
  | -- | A path goes on as from the place with this number, with its own values for those there.
    Same !Int !(Map.Map Int Int)

-- | An unfolded function, and its statements before and after.
data Unfolded = Unfolded {unfoldedIn :: !FunctionId, unfoldedFrom :: !Int, unfoldedTo :: !Int}
  deriving stock (Eq, Show)

type Env = Map.Map VarId Val

-- | An open call: where it returns to, the variables there, and the names of its results.
data Frame = Frame !Int !Env ![VarId]

data Path = Path
  { env :: !Env
  , callers :: ![Frame]
  , roots :: !(Map.Map Int Val)
  -- ^ the value that a conversion took
  , facts :: !(Map.Map (LongId, [Val]) (Int, [Val]))
  -- ^ the branch and the results, without builtins, of an operation
  , kept :: ![Int]
  -- ^ values that the next operation must find alive
  }

-- | A path by its statement and its values, where the unknown ones have a number.
type State' = (Int, [Int], [[(VarId, Val)]], [(Int, Val)], [Val])

-- | An operation on some values, its branch and its results.
type Fact = ((LongId, [Val]), (Int, [Val]))

data Count = Count
  { fresh :: !Int
  , size :: !Int
  , typed :: !(Map.Map Int TypeId)
  , seen :: !(Map.Map State' [(Int, [Int], [Fact])])
  -- ^ the places that are finished, their unknown values in order, and the facts that what follows uses
  , used :: ![Fact]
  }

-- | The tree of a function. Fails if it has a loop, an operation that the pass does not know how to
-- place, or more than @limit@ operations.
grow :: Program -> Signatures -> Int -> Function -> Either String (Node, Map.Map Int TypeId, [Int])
grow p sigs limit f = do
  ((n, xs), c) <- runStateT start (Count 0 0 Map.empty Map.empty [])
  pure (n, typed c, xs)
  where
    libs = Map.fromList [(ldId d, ldLong d) | d <- progLibfuncs p]
    types = Map.fromList [(tdId d, tdLong d) | d <- progTypes p]
    functions = Map.fromList [(fnId g, g) | g <- progFunctions p]
    start = do
      xs <- traverse (new . snd) (fnParams f)
      n <- go (fnEntry f) (Path (Map.fromList (zip (map fst (fnParams f)) (map Var xs))) [] Map.empty Map.empty [])
      pure (n, xs)
    new t = do
      c <- get
      put c {fresh = fresh c + 1, typed = Map.insert (fresh c) t (typed c)}
      pure (fresh c)
    root path = \case
      Var x | Just v <- Map.lookup x (roots path) -> v
      Struct _ vs -> Struct (TypeId 0) (map (root path) vs)
      Variant t i v -> Variant t i (root path v)
      v -> v
    go at path = case statementAt p at of
      Nothing -> lift (Left "a path leaves the program")
      Just (Return xs) -> do
        vs <- lift (fetch xs path)
        case callers path of
          [] -> pure (Done vs (failed vs))
          Frame to saved ys : rest -> go to path {env = bind ys vs saved, callers = rest}
      Just (Invoke inv) -> invoke at inv path
    keep ys path = path {kept = nub (kept path <> concatMap vars ys)}
    failed vs = case reverse vs of
      Variant _ i _ : _ -> i /= 0
      _ -> False
    fetch xs path = maybe (Left "an unknown variable") Right (traverse (`Map.lookup` env path) xs)
    bind xs vs e = Map.union (Map.fromList (zip xs vs)) e
    invoke at (Invocation l xs brs) path0 = do
      long@(LongId name targs) <- lift (maybe (Left "an unknown libfunc") Right (Map.lookup l libs))
      vs <- lift (fetch xs path0)
      let (state0, order) = numbered at path0
          path = path0 {env = foldr Map.delete (env path0) xs}
          sig = Map.lookup l (signatures sigs)
          next k ys q = case drop k brs of
            BranchInfo to zs : _ -> go (nextStatement at to) q {env = bind zs ys (env q)}
            [] -> lift (Left "a missing branch")
          free ys = next 0 ys path
      case (name, vs) of
        ("function_call", _) | [ArgUserFunc g] <- targs, Just h <- Map.lookup g functions, [BranchInfo to ys] <- brs -> do
          when (length (callers path) > 24) (lift (Left "a loop, or calls that are too deep"))
          go (fnEntry h) path {env = Map.fromList (zip (map fst (fnParams h)) vs), callers = Frame (nextStatement at to) (env path) ys : callers path}
        _ | name `elem` nothing -> free []
        ("alloc_local", _) -> free [Junk]
        ("store_local", [_, v]) -> free [v]
        ("drop", _) -> free []
        ("dup", [v]) -> free [v, v]
        ("snapshot_take", [v]) | Just (Signature _ [(_, [(_, a), (_, b)])]) <- sig, a == b -> free [v, v]
        (_, [v]) | name `elem` ["store_temp", "rename"] -> free [v]
        ("const_as_immediate", []) | [ArgType c] <- targs, natural c, Just (Signature _ [(_, [(_, t)])]) <- sig -> free [Const l t]
        ("struct_construct", _) | [ArgType t] <- targs -> free [Struct t vs]
        ("struct_deconstruct", [Struct t [a, b]]) | wide t -> do
          -- The checker takes a `u256` apart only in both programs, or a second time. That costs nothing.
          -- It may know the number by its first halves, so these stay too.
          let key = (LongId "limbs" [], map (root path) [a, b])
          case Map.lookup key (facts path) of
            Just (_, ys) -> do
              modify (\c -> c {used = (key, (0, ys)) : used c})
              next 0 (take 2 ys) (keep ys path)
            Nothing -> do
              xs' <- traverse (new . snd) =<< maybe (lift (Left "no signature")) (\(Signature _ outs) -> pure (concatMap snd outs)) sig
              let ys = map Var xs'
                  known = (0, ys <> [a, b])
                  q = path {facts = Map.insert (LongId "limbs" [], ys) known (Map.insert key known (facts path))}
              Do l vs 0 . (: []) . (,) xs' <$> next 0 ys q
        -- The checker forgets what is in a struct once a part has no variable in either program.
        ("struct_deconstruct", [Struct _ ys]) -> next 0 ys (keep ys path)
        ("enum_init", [v]) | [ArgType t, ArgValue i] <- targs -> free [Variant t i v]
        ("enum_match_v2", [Variant _ i v]) -> next (fromInteger i) [v] path
        ("bool_not_impl", [Variant t i v]) -> free [Variant t (1 - i) v]
        _ -> do
          let key = (long, map (root path) vs')
              vs' = [v | (v, (_, t)) <- zip vs (maybe [] params sig), not (cursorType t)]
              cursors = [v | (v, (_, t)) <- zip vs (maybe [] params sig), cursorType t]
              repeats = name `elem` repeatable
          case Map.lookup key (facts path) of
            Just (k, ys) | repeats -> do
              modify (\c -> c {used = (key, (k, ys)) : used c})
              next k (cursors <> ys) (keep ys path)
            _ -> gets (Map.findWithDefault [] state0 . seen) >>= \places -> case mapMaybe (reaches path order) places of
             (place, names, needed) : _ -> do
              modify (\c -> c {used = needed <> used c})
              pure (Same place names)
             [] -> do
              Signature _ outs <- lift (maybe (Left ("no signature of " <> name)) Right sig)
              unless (all fst outs) (lift (Left (name <> " moves the stack by an unknown amount")))
              c <- get
              when (size c >= limit) (lift (Left "too many paths"))
              put c {size = size c + 1, used = []}
              -- The first path to a place gets its own copy of what follows. Later ones share another.
              let ordered xs' = if likely name vs then reverse xs' else xs'
              made <- ordered <$> traverse (uncurry (outcome name key repeats vs path next)) (ordered (zip [0 ..] outs))
              let falls = length (takeWhile (\(BranchInfo to _) -> to /= Fallthrough) brs)
              let known fact = Map.lookup (fst fact) (facts path) == Just (snd fact)
              modify (\d -> let mine = nub (filter known (used d)) in d {seen = Map.insertWith (flip (<>)) state0 [(size c, order, mine)] (seen d), used = mine <> used c})
              pure (Place (size c) (Keep (if name `elem` conversions then [] else kept path) (Do l vs (if falls < length brs then falls else 0) made)))
    outcome name key repeats vs path next k (_, rs) = do
      xs <- traverse (new . snd) rs
      let ys = map Var xs
          plain = [y | (y, (_, t)) <- zip ys rs, not (cursorType t)]
          moved = [(x, root path v) | name `elem` conversions, x <- take 1 xs, v <- take 1 vs]
          q =
            path
              { roots = Map.union (Map.fromList moved) (roots path)
              , facts = if repeats && not (null plain) then Map.insert key (k, plain) (facts path) else facts path
              , kept = if name `elem` conversions then kept path else []
              }
      m <- next k ys q
      pure (xs, m)
    -- The second branch is the usual one: the high halves of two amounts are equal, and an address is not zero.
    likely name vs = "_is_zero" `isSuffixOf` name || "_eq" `isSuffixOf` name && null [() | Const _ _ <- vs]
    numbered at path =
      let envs = env path : [e | Frame _ e _ <- callers path]
          start0 = ([], Map.empty) :: ([Int], Map.Map Int Int)
          (envs', s1) = runState (traverse (traverse (\(x, v) -> (,) x <$> number v) . Map.toList) envs) start0
          (sources, s2) = runState (traverse (\x -> (,) (snd s1 Map.! x) <$> number (roots path Map.! x)) [x | x <- reverse (fst s1), Map.member x (roots path)]) s1
          (alive, s3) = runState (traverse (number . Var) (kept path)) s2
       in ((at, [i | Frame i _ _ <- callers path], envs', sources, alive), reverse (fst s3))
    -- The names of a finished place here, if each fact that it used is known here too.
    reaches path order (place, order', needed) = go' [] (Map.fromList (zip order' order)) needed
      where
        go' found names = \case
          [] -> Just (place, names, found)
          left
            | null now -> Nothing
            | otherwise -> do
                hits <- traverse (\((l, vs), (k, ys)) -> let key = (l, map (rename names) vs) in Map.lookup key (facts path) >>= \(k', ys') -> if k == k' && length ys == length ys' then Just ((key, (k, ys')), zip (concatMap vars ys) (concatMap vars ys')) else Nothing) now
                go' (map fst hits <> found) (Map.union names (Map.fromList (concatMap snd hits))) later
            where
              ready ((_, vs), _) = all (all (`Map.member` names) . vars) vs
              (now, later) = partition ready left
    number = \case
      Var x -> do
        (order, m) <- get
        case Map.lookup x m of
          Just n -> pure (Var n)
          Nothing -> Var (Map.size m) <$ put (x : order, Map.insert x (Map.size m) m)
      Struct t vs -> Struct t <$> traverse number vs
      Variant t i v -> Variant t i <$> number v
      v -> pure v
    cursorType t = case Map.lookup t types of
      Just (LongId g _) -> g `elem` ["RangeCheck", "RangeCheck96", "Pedersen", "Poseidon", "Bitwise", "EcOp", "GasBuiltin", "System", "SegmentArena", "AddMod", "MulMod"]
      _ -> False
    wide t = case Map.lookup t types of
      Just (LongId "Struct" as) -> [Map.lookup x types | ArgType x <- as] == replicate 2 (Just (LongId "u128" []))
      _ -> False
    natural c = case Map.lookup c types of
      Just (LongId "Const" (ArgType t : as)) -> case (Map.lookup t types, as) of
        (Just (LongId g _), [ArgValue n]) -> n >= 0 && g `elem` ["u8", "u16", "u32", "u64", "u128", "felt252"]
        _ -> False
      _ -> False
    nothing = ["revoke_ap_tracking", "enable_ap_tracking", "disable_ap_tracking", "branch_align", "jump", "finalize_locals"]

-- | The value with other numbers.
rename :: Map.Map Int Int -> Val -> Val
rename m = \case
  Var x -> Var (Map.findWithDefault x x m)
  Struct t vs -> Struct t (map (rename m) vs)
  Variant t i v -> Variant t i (rename m v)
  v -> v

vars :: Val -> [Int]
vars = \case
  Var x -> [x]
  Struct _ vs -> concatMap vars vs
  Variant _ _ v -> vars v
  _ -> []

-- | Conversions that leave the cell alone. The checker reads them as moves.
conversions :: [String]
conversions =
  [ "upcast", "unwrap_non_zero", "u8_to_felt252", "u16_to_felt252", "u32_to_felt252", "u64_to_felt252", "u128_to_felt252"
  , "contract_address_to_felt252", "class_hash_to_felt252", "storage_address_to_felt252", "storage_address_from_base"
  ]

-- | Operations whose branch and results depend on their operands alone, as the checker knows them.
repeatable :: [String]
repeatable =
  conversions
    <> [ "pedersen", "hades_permutation", "storage_base_address_from_felt252", "storage_base_address_const"
       , "storage_address_from_base_and_offset", "contract_address_const", "class_hash_const", "felt252_sub", "bool_to_felt252"
       , "felt252_is_zero", "u8_try_from_felt252", "u16_try_from_felt252", "u32_try_from_felt252", "u64_try_from_felt252"
       , "contract_address_try_from_felt252", "class_hash_try_from_felt252", "storage_address_try_from_felt252", "downcast"
       , "u128s_from_felt252", "array_len", "bitwise"
       ]
    <> [w <> op | w <- ["u8", "u16", "u32", "u64", "u128"], op <- ["_overflowing_add", "_overflowing_sub", "_safe_divmod", "_is_zero"]]

-- * Statements

-- | A place that a branch goes to.
type Label = Int

data Line = Op !LibfuncId ![VarId] ![(Maybe Label, [VarId])] | Ret ![VarId] | At !Label

-- | A live result, or a constant that is in a cell already.
data Key = K !Int | C !LibfuncId
  deriving stock (Eq, Ord, Show)

type Bound = Map.Map Key (VarId, Form)

data Out = Out
  { program :: !Program
  , count :: !Integer
  , labels :: !Label
  , code :: ![Line]
  -- ^ in reverse
  , blocks :: !(Map.Map String (Label, [(VarId, TypeId)]))
  -- ^ shared ends, by their text
  , waiting :: ![(Label, Bound, Marked)]
  }

type Emit = StateT Out (Either String)

-- | A node with the values that it needs, whether all of its paths fail, whether it has a refund, its number
-- of operations, and about what its dearest path costs.
data Marked = Marked {needs :: !(Set.Set Key), ending :: !Bool, refunds :: !Bool, long' :: !Int, price :: !Int, body :: !Part}

data Part
  = Do' !LibfuncId ![Val] !Int ![([Int], Int, Marked)]
  | Keep' !Marked
  | Done' ![Val]
  | Same' !Int !(Map.Map Int Int) Marked

-- | Local prices of the branches of each operation (@hc-oracle gas-costs@), without those of builtins.
type Prices = Map.Map LibfuncId [Int]

mark :: Set.Set LibfuncId -> Prices -> Node -> Marked
mark refund prices n0 = top
  where
    top = go n0
    -- Lazy, since a place can go on at another one.
    places = Lazy.fromList (collect n0)
    collect = \case
      Do _ _ _ brs -> concatMap (collect . snd) brs
      Keep _ n -> collect n
      Place i n -> (i, go n) : collect n
      _ -> []
    go = \case
      Do l vs k brs ->
        let brs' = [(xs, cost, go n) | ((xs, n), cost) <- zip brs (Map.findWithDefault [] l prices <> repeat 0)]
            after = Set.unions [foldr (Set.delete . K) (needs m) xs | (xs, _, m) <- brs']
         in Marked (Set.union (keys vs) after) (and [ending m | (_, _, m) <- brs']) (l `Set.member` refund || or [refunds m | (_, _, m) <- brs']) (1 + sum [long' m | (_, _, m) <- brs']) (maximum (0 : [c + price m | (_, c, m) <- brs'])) (Do' l vs k brs')
      Keep xs n -> let m = go n in m {needs = Set.union (Set.fromList (map K xs)) (needs m), body = Keep' m}
      Done vs bad -> Marked (keys vs) bad False 1 0 (Done' vs)
      Place _ n -> go n
      Same i names ->
        let m = places Map.! i
         in m {needs = Set.map (renamed names) (needs m), body = Same' i names m}

renamed :: Map.Map Int Int -> Key -> Key
renamed names = \case
  K x -> K (Map.findWithDefault x x names)
  k -> k

keys :: [Val] -> Set.Set Key
keys = Set.fromList . concatMap key
  where
    key = \case
      Var x -> [K x]
      Const l _ -> [C l]
      Struct _ vs -> concatMap key vs
      Variant _ _ v -> key v
      Junk -> []

-- | The text of a node, with its results numbered by first use, and the free ones in that order.
text :: Marked -> (String, [Int])
text m0 = let (t, (order, _)) = runState (node Map.empty m0) ([], Map.empty) in (t, reverse order)
  where
    node :: Map.Map Int Int -> Marked -> State ([Int], Map.Map Int Int) String
    node names m = case body m of
      Do' l vs k brs -> do
        as <- traverse (val names) vs
        bs <- traverse (\(xs, _, n) -> mapM_ bindNew xs >> node names n) brs
        pure ("(" <> show l <> concat as <> show k <> concat bs <> ")")
      Keep' n -> node names n
      Done' vs -> (\as -> "[" <> concat as <> "]") <$> traverse (val names) vs
      Same' _ names' n -> node (Map.union (Map.map (\x -> Map.findWithDefault x x names) names') names) n
    val names = \case
      Var x -> (\n -> " " <> show n) <$> number (Map.findWithDefault x x names)
      Const l _ -> pure (" " <> show l)
      Struct t vs -> (\as -> " {" <> show t <> concat as <> "}") <$> traverse (val names) vs
      Variant t i v -> (\a -> " <" <> show t <> show i <> a <> ">") <$> val names v
      Junk -> pure " _"
    number x = do
      (order, known) <- get
      case Map.lookup x known of
        Just n -> pure n
        Nothing -> do
          put (x : order, Map.insert x (Map.size known) known)
          pure (Map.size known)
    bindNew x = modify (\(order, known) -> (order, Map.insert x (Map.size known) known))

-- | An end that is worth a jump if it occurs twice. Where paths meet, all but the least unused gas is lost, so
-- refunds come before.
worthy :: Marked -> Bool
worthy m = ending m && long' m >= 4 && not (refunds m)

-- | The texts of failing ends that occur more than once.
common :: Marked -> Set.Set String
common m0 = Map.keysSet (Map.filter (> 1) (walk m0 Map.empty))
  where
    walk :: Marked -> Map.Map String Int -> Map.Map String Int
    walk m acc
      | ending m =
          let t = fst (text m)
              acc' = if worthy m then Map.insertWith (+) t 1 acc else acc
           in if Map.member t acc then acc' else foldr walk acc' (below m)
      | otherwise = foldr walk acc (below m)
    below m = case body m of
      Do' _ _ _ brs -> [n | (_, _, n) <- brs]
      Keep' n -> [n]
      Done' _ -> []
      Same' _ _ n | ending m -> below n
      Same' {} -> []

emit :: Program -> Signatures -> Prices -> Map.Map Int TypeId -> [Int] -> Function -> Node -> Either String (Program, [Statement])
emit p sigs prices types ps f n0 = do
  let m0 = mark (Set.fromList [ldId d | d <- progLibfuncs p, longGeneric (ldLong d) == "redeposit_gas"]) prices n0
      twice = common m0
      first = Map.fromList (zip (map K ps) (zip names (repeat Cell)))
      begin = Out p (1 + maximum (0 : [n | VarId n <- names])) 0 [] Map.empty []
  -- The caller pays for the first request in advance, so gas can be left on the cheap paths of a cheap function.
  out <- execStateT (op "revoke_ap_tracking" [] [] [] >> trim (needs m0) first >>= \b -> node twice (max 0 (10000 - price m0)) b m0 >> rest twice) begin
  resolved <- resolve (reverse (code out))
  pure (program out, resolved)
  where
    names = map fst (fnParams f)
    rest twice =
      gets waiting >>= \case
        [] -> pure ()
        (l, b, m) : more -> do
          modify (\o -> o {waiting = more})
          line (At l)
          -- How much gas the ways to this place left unused is not known.
          inner twice many b m
          rest twice
    many = 1000000
    line x = modify (\o -> o {code = x : code o})
    var = state (\o -> (VarId (count o), o {count = count o + 1}))
    label = state (\o -> (labels o, o {labels = labels o + 1}))
    lib long = state (\o -> let (q, l) = ensureLibfunc long (program o) in (l, o {program = q}))
    op name targs xs ys = lib (LongId name targs) >>= \l -> line (Op l xs [(Nothing, ys)])
    typeOf = \case
      K x -> maybe (lift (Left "a value without a type")) pure (Map.lookup x types)
      C l -> case Map.lookup l (signatures sigs) of
        Just (Signature _ [(_, [(_, t)])]) -> pure t
        _ -> lift (Left "a constant without a type")
    allowed (Allow d c a) = \case
      Cell -> True
      Constant -> c
      Added -> a || d
      Deferred -> d
      Of _ -> d
      Parts _ -> d
    whole = Allow True True True
    empty t = Map.lookup t (widths sigs) == Just 0

    -- Forget what nothing needs.
    trim :: Set.Set Key -> Bound -> Emit Bound
    trim live b = do
      let (kept, dead) = Map.partitionWithKey (\k _ -> k `Set.member` live) b
      mapM_ (\(k, (x, _)) -> typeOf k >>= \t -> op "drop" [ArgType t] [x] []) (Map.toList dead)
      pure kept

    -- A variable with the value, in a form that the operand may have. `later` is needed afterwards.
    operand :: Set.Set Key -> Bound -> (Allow, TypeId) -> Val -> Emit (Bound, VarId, Form)
    operand later b (allow, _) = \case
      Var x -> case Map.lookup (K x) b of
        Nothing -> lift (Left "a value is gone")
        Just (v, form) -> do
          t <- typeOf (K x)
          let again = K x `Set.member` later
              fits = empty t || allowed allow form
              copies = empty t || form `elem` [Cell, Constant]
          (v', form') <- if fits && (not again || copies) then pure (v, form) else stored t v
          use t (K x) again v' form'
      Const l t -> case Map.lookup (C l) b of
        Just (v, form) -> use t (C l) (C l `Set.member` later) v form
        Nothing -> do
          v <- var
          line (Op l [] [(Nothing, [v])])
          if allowConst allow
            then pure (b, v, Constant)
            else stored t v >>= \(v', form) -> use t (C l) (C l `Set.member` later) v' form
      Struct t vs -> do
        (b', xs, forms) <- several later b [((whole, t), v) | v <- vs]
        v <- var
        op "struct_construct" [ArgType t] xs [v]
        settle b' t v (Parts forms)
      Variant t i x -> do
        (b', y, _) <- operand later b (whole, t) x
        v <- var
        op "enum_init" [ArgType t, ArgValue i] [y] [v]
        settle b' t v Deferred
      Junk -> lift (Left "an empty local is used")
      where
        settle b' t v form0
          | empty t || allowDeferred allow = pure (b', v, form0)
          | otherwise = (\(v', form) -> (b', v', form)) <$> stored t v
        use t k again v form
          | again = do
              x <- var
              y <- var
              op "dup" [ArgType t] [v] [x, y]
              pure (Map.insert k (x, form) b, y, form)
          | otherwise = pure (Map.delete k b, v, form)
    stored t v = do
      x <- var
      op "store_temp" [ArgType t] [v] [x]
      pure (x, Cell)
    several later b = \case
      [] -> pure (b, [], [])
      (q, v) : more -> do
        (b', x, form) <- operand (Set.union later (keys (map snd more))) b q v
        (b'', xs, forms) <- several later b' more
        pure (b'', x : xs, form : forms)

    -- `unused` is about how much gas the branches on the way here have paid for others.
    node :: Set.Set String -> Int -> Bound -> Marked -> Emit ()
    node twice unused b m
      | worthy m
      , (t, free) <- text m
      , t `Set.member` twice =
          share t free (inside m) 0 b
      | Same' i names' n <- body m
      , not (ending m)
      , free <- [x | K x <- Set.toList (needs n)] =
          share ("place " <> show i) [Map.findWithDefault x x names' | x <- free] (free, n) unused b
      | otherwise = inner twice unused b m
    -- What stands at a shared place, with the names of its free values there.
    inside m = (snd (text m), m)

    share t free (formal, m) unused b = do
      tys <- traverse (typeOf . K) free
      (b', xs0, _) <- several Set.empty b [((if gas ty then Allow False False False else whole, ty), Var x) | (x, ty) <- zip free tys]
      xs <- traverse (\(x, ty) -> if gas ty && unused > worth then var >>= \y -> op "redeposit_gas" [] [x] [y] >> pure y else pure x) (zip xs0 tys)
      _ <- trim Set.empty b'
      known <- gets (Map.lookup t . blocks)
      (l, ys) <- case known of
        Just r -> pure r
        Nothing -> do
          l <- label
          ys <- traverse (const var) free
          let r = (l, zip ys tys)
          modify (\o -> o {blocks = Map.insert t r (blocks o), waiting = waiting o <> [(l, Map.fromList [(K x, (y, Cell)) | (x, y) <- zip formal ys], m)]})
          pure r
      mapM_ (\(x, (y, ty)) -> op "store_temp" [ArgType ty] [x] [y]) (zip xs ys)
      jump <- lib (LongId "jump" [])
      line (Op jump [] [(Just l, [])])

    gas t = typeLong p t == Just (LongId "GasBuiltin" [])

    inner twice unused b m = case body m of
      Same' _ names' n -> trim (needs m) b >>= \_ -> inner twice unused (Map.fromList [(k, x) | k <- Set.toList (needs n), Just x <- [Map.lookup (renamed names' k) b]]) n
      -- What was kept goes after the next operation that is not a conversion. The checker takes a drop as soon as it can, which is
      -- before the old program has come to the repeat.
      Keep' n -> inner twice unused b n
      Done' vs -> do
        (b', xs, _) <- several Set.empty b [((whole, TypeId 0), v) | v <- vs]
        _ <- trim Set.empty b'
        ys <- traverse (\(x, t) -> fst <$> stored t x) (zip xs (fnRetTypes f))
        line (Ret ys)
      Do' l vs falls brs -> do
        let refund = (longGeneric <$> libfuncLong p l) == Just "redeposit_gas"
        Signature qs outs <- lift (maybe (Left "no signature") Right (Map.lookup l (signatures sigs)))
        let after = Set.unions [foldr (Set.delete . K) (needs n) xs | (xs, _, n) <- brs]
        (b', given) <- foldM (\(c, acc) (q, v, more) -> (\(c', x, form) -> (c', acc <> [(x, form)])) <$> operand (Set.union after (keys more)) c q v) (b, []) [(q, v, drop i vs) | (i, q, v) <- zip3 [1 ..] qs vs]
        when refund (mapM_ (\t -> var >>= \v -> op "struct_construct" [ArgType t] [] [v] >> op "struct_deconstruct" [ArgType t] [v] []) unit)
        let single = length brs == 1
            light = maybe False ((`elem` conversions) . longGeneric) (libfuncLong p l)
            dearest = maximum [c + price n | (_, c, n) <- brs]
        targets <- traverse (\k -> if single || k == falls then pure Nothing else Just <$> label) [0 .. length brs - 1]
        named <- traverse (\(xs, _, _) -> traverse (const var) xs) brs
        line (Op l (map fst given) (zip targets named))
        let order = [falls] <> filter (/= falls) [0 .. length brs - 1]
            branch k = do
              let (xs, c, n) = brs !! k
                  forms = [case form of Of i -> maybe Cell (part j . snd) (nth i given); _ -> form | (j, (form, _)) <- zip [0 ..] (snd (outs !! k))]
                  b'' = Map.union (Map.fromList [(K x, (y, form)) | (x, y, form) <- zip3 xs (named !! k) forms]) b'
              mapM_ (line . At) (targets !! k)
              unless single (op "branch_align" [] [] [])
              (if light then pure b'' else trim (needs n) b'') >>= \q -> node twice (if refund then 0 else min many (unused + dearest - c - price n)) q n
        mapM_ branch (if single then [0] else order)
    -- The checker lets the new program pass an extra refund at once, and then lacks one for a later refund of the old
    -- program. It takes a struct apart only when the old program can no longer go on alone. An empty one costs nothing.
    unit = take 1 [tdId d | d <- progTypes p, LongId "Struct" [ArgUserType _] <- [tdLong d]]
    -- A refund costs a store.
    worth = 100
    part j = \case
      Parts forms -> maybe Cell id (nth j forms)
      form -> form
    nth i xs = case drop i xs of x : _ -> Just x; [] -> Nothing

    resolve ls = do
      let here = Map.fromList (go (0 :: Int) ls)
          go _ [] = []
          go i (At l : more) = (l, i) : go i more
          go i (_ : more) = go (i + 1) more
          target = \case
            Nothing -> Right Fallthrough
            Just l -> maybe (Left "a lost label") (Right . ToStatement) (Map.lookup l here)
      concat <$> traverse
        ( \case
            At _ -> Right []
            Ret xs -> Right [Return xs]
            Op l xs brs -> (\bs -> [Invoke (Invocation l xs bs)]) <$> traverse (\(to, ys) -> (`BranchInfo` ys) <$> target to) brs
        )
        ls

-- | Unfold the functions that no other function calls, or the given ones among them, where that is possible.
unfold :: Signatures -> Prices -> Maybe (Set.Set FunctionId) -> Int -> Program -> Either String (Program, [Unfolded], [(FunctionId, String)])
unfold sigs prices only limit p0 = do
  bodies <- splitBodies p0
  let called = Set.fromList [g | LibfuncDecl _ (LongId "function_call" [ArgUserFunc g]) <- progLibfuncs p0]
      step (p, out, done, refused) b
        | fnId f `Set.member` called || maybe False (Set.notMember (fnId f)) only = (p, out <> [b], done, refused)
        | otherwise = case made of
            Left why -> (p, out <> [b], done, refused <> [(fnId f, why)])
            Right (q, ss) -> (q, out <> [b {bodyStatements = ss}], done <> [Unfolded (fnId f) (length (bodyStatements b)) (length ss)], refused)
        where
          f = bodyFunction b
          made = do
            (n, types, xs) <- grow p0 sigs limit f
            emit p sigs prices types xs f n
      (p1, bodies', done0, refused0) = foldl step (p0, [], [], []) bodies
  pure ((assemble p1 bodies') {progNames = progNames p0}, done0, refused0)
