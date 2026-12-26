{-# LANGUAGE OverloadedStrings #-}

-- | Calls with known results. If the arguments of a direct call are constants, apart from builtin
-- cursors, and the callee only computes, its results are computed here and the call becomes
-- constants. This module only proposes. @hc certify NEW --original OLD@ or @hc-check
-- sierra-improves@ follows the old call itself (@Improve.Walk@ in the Lean specification).
module HairyCairo.Opt.Known
  ( Folded (..)
  , knownCalls
  ) where

import Control.Monad (foldM, guard)
import Data.Bits (xor, (.&.), (.|.))
import Data.List (foldl', sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust)
import qualified Data.Sequence as Seq
import HairyCairo.Opt.Sierra
import HairyCairo.Sierra.Program

-- | A replaced call: the statement in the old program, the caller and the callee.
data Folded = Folded {foldedAt :: !Int, foldedIn :: !FunctionId, foldedOf :: !FunctionId}
  deriving stock (Eq, Show)

-- | A known value. Parameters of a callee without one keep their position.
data Val
  = Word !Integer
  | Struct ![Val]
  | Variant !Int !Val
  | Same !Int
  deriving stock (Eq, Show)

type Env = Map.Map VarId Val

closed :: Val -> Bool
closed = \case
  Word _ -> True
  Struct vs -> all closed vs
  Variant _ v -> closed v
  Same _ -> False

-- | What the rewrite reads of a program, by number.
data Tables = Tables
  { libs :: !(Map.Map LibfuncId LongId)
  , types :: !(Map.Map TypeId LongId)
  , functions :: !(Map.Map FunctionId Function)
  }

tables :: Program -> Tables
tables p =
  Tables
    (Map.fromList [(ldId d, ldLong d) | d <- progLibfuncs p])
    (Map.fromList [(tdId d, tdLong d) | d <- progTypes p])
    (Map.fromList [(fnId f, f) | f <- progFunctions p])

-- | Replace every such call that is reached with known arguments.
knownCalls :: Program -> Either String (Program, [Folded])
knownCalls p0 = do
  bodies <- splitBodies p0
  let t = tables p0
      step (p, out, done) b =
        let able i vs = case at b i of
              Invoke inv -> isJust (replace t b (maxVar b + 1) (drop (i + 1) (bodyStatements b)) p inv vs)
              _ -> False
            sites = Map.filterWithKey able (found p0 t b)
            (soft, body) = soften t (Map.keys sites) p (bodyStatements b)
            (p', ss) = foldl' rewrite (soft, []) (zip [0 ..] body)
            rewrite (old, acc) (i, s) = case (Map.lookup i sites, s) of
              (Just vs, Invoke inv) | Just (new, made) <- replace t b (maxVar b + 1 + 64 * toInteger (length acc)) (drop (i + 1) body) old inv vs -> (new, acc <> [made])
              _ -> (old, acc <> [[s]])
            starts = scanl (+) 0 (map length ss)
         in ( p'
            , b {bodyStatements = map (retarget starts) (concat ss)} : out
            , [Folded (fnEntry (bodyFunction b) + i) (fnId (bodyFunction b)) f | i <- Map.keys sites, Just f <- [calleeOf t (at b i)]] <> done
            )
      (q, bs, folds) = foldl' step (p0, [], []) bodies
  -- A class file has no names, so new declarations get none either.
  pure ((assemble q (reverse bs)) {progNames = progNames p0}, sortOn foldedAt folds)
  where
    at b i = bodyStatements b !! i
    retarget starts = \case
      Return vs -> Return vs
      Invoke (Invocation l as brs) ->
        Invoke (Invocation l as [BranchInfo (case x of ToStatement n -> ToStatement (starts !! n); Fallthrough -> Fallthrough) rs | BranchInfo x rs <- brs])

calleeOf :: Tables -> Statement -> Maybe FunctionId
calleeOf t = \case
  Invoke (Invocation l _ _) | Just (LongId "function_call" [ArgUserFunc f]) <- Map.lookup l (libs t) -> Just f
  _ -> Nothing

-- | The calls of a function with known results, by statement.
found :: Program -> Tables -> Body -> Map.Map Int [Val]
found p t b = Map.fromList [(i, vs) | (i, s) <- zip [0 ..] (bodyStatements b), Just env <- [Map.lookup i states], Just vs <- [results env s]]
  where
    code = Seq.fromList (bodyStatements b)
    states = settle (Map.singleton 0 Map.empty) [0]
    results env s = do
      f <- calleeOf t s >>= (`Map.lookup` functions t)
      Invoke (Invocation _ as _) <- Just s
      let args = [fromMaybe (Same k) (Map.lookup a env) | (k, a) <- zip [0 ..] as]
      -- An unknown argument may only pass through, as builtin cursors do.
      (cost, vs) <- run p t 4000 (fnEntry f) (Map.fromList (zip (map fst (fnParams f)) args)) []
      guard (cost > 1 && all (\v -> closed v || isSame v) vs)
      guard (length [() | Same _ <- vs] == length [() | Same _ <- args])
      pure vs
    isSame = \case Same _ -> True; _ -> False
    settle st [] = st
    settle st (i : todo) = case (Seq.lookup i code, Map.lookup i st) of
      (Just (Invoke (Invocation l as brs)), Just env) ->
        let rest = foldr Map.delete env as
            outs = do
              vs <- traverse (`Map.lookup` env) as
              (_, k, ys) <- operation t l vs
              pure (k, ys)
            next (k, BranchInfo target xs) =
              let base = foldr Map.delete rest xs
                  env' = case outs of
                    Just (k', ys) | k == k', length ys == length xs -> Map.union (Map.fromList (zip xs ys)) base
                    _ -> base
               in (nextStatement i target, env')
            visit (s, q) (j, new) = case Map.lookup j s of
              Nothing -> (Map.insert j new s, j : q)
              Just old
                | both == old -> (s, q)
                | otherwise -> (Map.insert j both s, j : q)
                where
                  both = Map.mapMaybe id (Map.intersectionWith (\x y -> if x == y then Just x else Nothing) old new)
         in uncurry settle (foldl' visit (st, todo) (map next (zip [0 ..] brs)))
      _ -> settle st todo

-- | Run a function on known values. The number counts operations that cost something.
run :: Program -> Tables -> Int -> Int -> Env -> [(Int, Env, [VarId])] -> Maybe (Int, [Val])
run p t = go 0
  where
    go :: Int -> Int -> Int -> Env -> [(Int, Env, [VarId])] -> Maybe (Int, [Val])
    go _ 0 _ _ _ = Nothing
    go cost fuel i env stack = case statementAt p i of
      Nothing -> Nothing
      Just (Return as) -> do
        vs <- traverse (`Map.lookup` env) as
        case stack of
          [] -> Just (cost, vs)
          (j, saved, xs) : rest -> go cost (fuel - 1) j (bind xs vs saved) rest
      Just s@(Invoke (Invocation l as brs)) -> do
        vs <- traverse (`Map.lookup` env) as
        let rest = foldr Map.delete env as
        case (calleeOf t s, brs) of
          (Just f, [BranchInfo target xs]) -> do
            g <- Map.lookup f (functions t)
            go cost (fuel - 1) (fnEntry g) (Map.fromList (zip (map fst (fnParams g)) vs)) ((nextStatement i target, rest, xs) : stack)
          (Just _, _) -> Nothing
          (Nothing, _) -> do
            (paid, k, ys) <- operation t l vs
            BranchInfo target xs : _ <- Just (drop k brs)
            guard (length xs == length ys)
            go (cost + paid) (fuel - 1) (nextStatement i target) (bind xs ys rest) stack
    bind xs vs env = Map.union (Map.fromList (zip xs vs)) env

word128 :: Integer
word128 = 2 ^ (128 :: Int)

-- | An operation on known values: whether it costs something, its branch and its results.
operation :: Tables -> LibfuncId -> [Val] -> Maybe (Int, Int, [Val])
operation t l vs = do
  LongId name as <- Map.lookup l (libs t)
  case (name, vs) of
    ("const_as_immediate", []) | [ArgType c] <- as -> free . pure <$> constant c
    (_, [v]) | name `elem` moves -> Just (free [v])
    ("store_local", [_, v]) -> Just (free [v])
    ("dup", [v]) -> Just (free [v, v])
    ("snapshot_take", [v]) -> Just (free [v, v])
    ("drop", [_]) -> Just (free [])
    (_, []) | name `elem` ["branch_align", "jump", "disable_ap_tracking", "enable_ap_tracking", "revoke_ap_tracking"] -> Just (free [])
    ("struct_construct", _) -> Just (free [Struct vs])
    ("struct_deconstruct", [Struct xs]) -> Just (free xs)
    ("enum_init", [v]) | [_, ArgValue i] <- as -> Just (free [Variant (fromInteger i) v])
    ("enum_match_v2", [Variant i v]) -> Just (1, i, [v])
    ("bool_not_impl", [Variant i v]) | i < 2 -> Just (1, 0, [Variant (1 - i) v])
    ("u128_guarantee_mul", [Word a, Word b]) -> Just (1, 0, [Word (a * b `div` word128), Word (a * b `mod` word128), Struct []])
    ("u128_mul_guarantee_verify", [rc, Struct []]) -> Just (1, 0, [rc])
    ("u128_overflowing_add", [rc, Word a, Word b]) ->
      let s = a + b in Just (1, if s < word128 then 0 else 1, [rc, Word (s `mod` word128)])
    ("u128_overflowing_sub", [rc, Word a, Word b]) ->
      Just (1, if a >= b then 0 else 1, [rc, Word ((a - b) `mod` word128)])
    ("u128_is_zero", [Word a]) -> Just (if a == 0 then (1, 0, []) else (1, 1, [Word a]))
    ("bitwise", [bw, Word a, Word b]) -> Just (1, 0, [bw, Word (a .&. b), Word (xor a b), Word (a .|. b)])
    (_, [rc, Word a, Word b]) | name `elem` divisions, b > 0 -> Just (1, 0, [rc, Word (a `div` b), Word (a `mod` b)])
    _ -> Nothing
  where
    free ys = (0, 0, ys)
    moves = ["store_temp", "rename", "unwrap_non_zero", "upcast", "u8_to_felt252", "u16_to_felt252", "u32_to_felt252", "u64_to_felt252", "u128_to_felt252"]
    divisions = ["u8_safe_divmod", "u16_safe_divmod", "u32_safe_divmod", "u64_safe_divmod", "u128_safe_divmod"]
    constant c = do
      LongId "Const" (ArgType inner : as) <- Map.lookup c (types t)
      LongId kind _ <- Map.lookup inner (types t)
      case (kind, as) of
        (_, [ArgValue n]) | n >= 0 -> Just (Word n)
        ("NonZero", [ArgType x]) -> constant x
        ("Struct", _) -> Struct <$> traverse (\case ArgType x -> constant x; _ -> Nothing) as
        _ -> Nothing

-- | Constants in place of a call, before the statements @after@. New variables start at @fresh@.
replace :: Tables -> Body -> Integer -> [Statement] -> Program -> Invocation -> [Val] -> Maybe (Program, [Statement])
replace t b fresh after p0 (Invocation l as brs) vs = do
  [BranchInfo Fallthrough xs] <- Just brs
  LongId "function_call" [ArgUserFunc f] <- Map.lookup l (libs t)
  g <- Map.lookup f (functions t)
  let passed = [(k, x) | (Same k, x) <- zip vs xs]
      params = fnParamTypes g
      simple lib ys rs = Invoke (Invocation lib ys [BranchInfo Fallthrough rs])
      lone p name ty = ensureLibfunc (LongId name [ArgType ty]) p
      -- Results of a call are adjacent on the stack. A cursor has to go there again only if a
      -- return or a join may rely on it.
      move = if settled t (map snd passed) after then "rename" else "store_temp"
      make (p, out, n) (v, x, ty) = case v of
        Same k -> do
          a <- nth k as
          let (p', lib) = lone p move ty
          pure (p', out <> [simple lib [a] [x]], n)
        _ -> do
          (p', ss, y, n') <- build t p n ty v
          let (p'', lib) = lone p' "store_temp" ty
          pure (p'', out <> ss <> [simple lib [y] [x]], n')
      drops p (k, a) = do
        ty <- nth k params
        let (p', lib) = lone p "drop" ty
        pure (p', simple lib [a] [])
      each f' p ys = foldM (\(q, out) y -> (\(q', s) -> (q', out <> [s])) <$> f' q y) (p, []) ys
  (p1, dropped) <- each drops p0 [(k, a) | (k, a) <- zip [0 ..] as, k `notElem` map fst passed]
  (p2, made, end) <- foldM make (p1, [], fresh) (zip3 vs xs (fnRetTypes g))
  guard (end - fresh <= 64 && fnId (bodyFunction b) /= f)
  pure (p2, dropped <> made)
  where
    nth k ys = case drop k ys of y : _ -> Just y; [] -> Nothing

-- | The variables are used before the next branch, jump or return.
settled :: Tables -> [VarId] -> [Statement] -> Bool
settled _ [] _ = True
settled t xs (Invoke (Invocation l as [BranchInfo Fallthrough ys]) : rest)
  | Just (LongId "rename" _) <- Map.lookup l (libs t), any (`elem` xs) as = settled t (ys <> filter (`notElem` as) xs) rest
  | otherwise = settled t (filter (`notElem` as) xs) rest
settled _ _ _ = False

-- | Statements that make a value of a type, and its variable.
build :: Tables -> Program -> Integer -> TypeId -> Val -> Maybe (Program, [Statement], VarId, Integer)
build t p n ty v = do
  LongId kind as <- Map.lookup ty (types t)
  case (kind, v) of
    ("Struct", Struct vs) -> do
      let members = [x | ArgType x <- as]
      guard (length members == length vs)
      (p', ss, ys, n') <- foldM part (p, [], [], n) (zip members vs)
      finish p' ss n' (LongId "struct_construct" [ArgType ty]) ys
    ("Enum", Variant i x) -> do
      inner : _ <- Just (drop i [y | ArgType y <- as])
      (p', ss, y, n') <- build t p n inner x
      finish p' ss n' (LongId "enum_init" [ArgType ty, ArgValue (toInteger i)]) [y]
    (_, Word w) | kind `elem` ["u8", "u16", "u32", "u64", "u128", "felt252"] -> do
      let (p', c) = ensureType (LongId "Const" [ArgType ty, ArgValue w]) (TypeInfo False False False False) p
      finish p' [] n (LongId "const_as_immediate" [ArgType c]) []
    _ -> Nothing
  where
    part (q, ss, ys, m) (x, u) = do
      (q', ss', y, m') <- build t q m x u
      pure (q', ss <> ss', ys <> [y], m')
    finish q ss m long ys =
      let (q', lib) = ensureLibfunc long q
          x = VarId m
       in Just (q', ss <> [Invoke (Invocation lib ys [BranchInfo Fallthrough [x]])], x, m + 1)

-- | Values that were stored only for the replaced calls need no cell: these stores become renames.
soften :: Tables -> [Int] -> Program -> [Statement] -> (Program, [Statement])
soften t calls p ss = foldl' one (p, ss) (concatMap stores calls)
  where
    joins = [n | Invoke (Invocation _ _ brs) <- ss, BranchInfo (ToStatement n) _ <- brs]
    stores i = case drop i ss of
      Invoke (Invocation _ as _) : _ -> before as (i - 1) i
      _ -> []
    before as j above
      | j < 0 || above `elem` joins = []
      | otherwise = case ss !! j of
          Invoke (Invocation l [_] [BranchInfo Fallthrough [x]])
            | x `elem` as, Just (LongId "store_temp" [ArgType ty]) <- Map.lookup l (libs t) -> (j, ty) : before as (j - 1) j
          Invoke (Invocation _ _ [BranchInfo Fallthrough _]) -> before as (j - 1) j
          _ -> []
    one (q, out) (j, ty) =
      let (q', lib) = ensureLibfunc (LongId "rename" [ArgType ty]) q
       in (q', [case s of Invoke inv | k == j -> Invoke inv {invLibfunc = lib}; _ -> s | (k, s) <- zip [0 ..] out])
