-- | Integer lowering uses checked Sierra operations, including explicit
-- verification of every wide-multiply and division guarantee. Literal
-- conversions use exact integers and the signed interval of their target.
module HairyCairo.Front.Lower.Numeric
  ( numeric, unitStep, literalDivisor, literalTry, jumpTable, equal, zeroCase, cast, convert, divmodValue, verify, mul128
  , literalNonZeroFelt, multiplicationHelpers
  ) where

import Control.Monad (foldM, unless, zipWithM)
import Data.List (findIndex)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic (FrontError)
import HairyCairo.Front.Lower.Builder
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Types
import HairyCairo.Sierra.Registry (primeP)

u128, u256, u512, guarantee :: Ty
u128 = uint 128
u256 = uint 256
u512 = uint 512
guarantee = Named "U128MulGuarantee"

-- Only a literal with a nonzero field residue can bypass TryInto and
-- unwrap. A multiple of the modulus must retain the ordinary failure path.
literalNonZeroFelt :: Ty -> Expr -> Maybe Integer
literalNonZeroFelt target (Expr src _ (ELit n))
  | src == felt, target == nonzero felt, residue /= 0 = Just residue
  where residue = n `mod` primeP
literalNonZeroFelt _ _ = Nothing

-- The outer Maybe says whether this operation folds, and the inner Maybe
-- is the result of TryInto. Only single-cell checked conversions whose
-- libfunc can disappear participate. In particular u128s_from_felt252 and
-- bytes31_try_from_felt252 still execute even for literal inputs.
literalTry :: Ty -> Expr -> Maybe (Maybe Integer)
literalTry target (Expr src _ (ELit n))
  | src == felt, target `elem` [Named "ClassHash",Named "ContractAddress"] =
      fit (0, 2 ^ (251 :: Int) - 1)
  | numericSource, numericTarget, Just bounds <- integerRange target = fit bounds
  where
    numericSource = src == felt || case integerWidth src of
      Just (_,w) -> w <= 128
      Nothing -> False
    numericTarget = case integerWidth target of
      Just (_,w) -> w <= 128 && (src /= felt || target /= u128)
      Nothing -> (target == Named "bytes31" || nameOf target == "BoundedInt") && src /= felt
    fit (lo,hi) =
      let residue = n `mod` primeP
          value | src /= felt = n
                | residue >= primeP + lo = residue - primeP
                | otherwise = residue
      in Just (if lo <= value && value <= hi then Just value else Nothing)
literalTry _ _ = Nothing

-- Match a dense prefix of literals by index. The threshold includes the
-- out-of-range arm and differs for a full-width felt252 range check. Keep
-- outliers in source order and never inspect arms past a catch-all.
jumpTable :: Ty -> [MatchArmC] -> Maybe ([Expr], [MatchArmC])
jumpTable t arms
  | t == felt = table 10
  | Just (_,w) <- integerWidth t, w <= 128 = table 8
  | nameOf t == "BoundedInt", Just (0,hi) <- integerRange t, toInteger count <= hi+1 = table 8
  | otherwise = Nothing
  where
    isLiteral (MatchArmC (PLit _) _) = True
    isLiteral _ = False
    (numbers,rest) = span isLiteral arms
    values = Map.fromList [(n,e) | MatchArmC (PLit n) e <- numbers]
    prefix = takeWhile (\(expected,(n,_)) -> n == expected)
             (zip [0..] (Map.toAscList (Map.filterWithKey (\k _ -> k >= 0) values)))
    count = length prefix
    table threshold
      | count + 1 >= threshold && count <= 32767 =
          let outsidePrefix = [arm | arm@(MatchArmC (PLit n) _) <- numbers, n < 0 || n >= toInteger count]
          in Just (map (snd . snd) prefix, outsidePrefix <> rest)
      | otherwise = Nothing

-- The endpoint is the only possible overflow when adding or subtracting
-- one. A trim branch leaves a checked bounded value on the success edge.
-- Its narrower range justifies the final upcast without any RangeCheck.
checkedStep :: Text -> Ty -> (Integer,Integer) -> LVar -> Build LVar -> (LVar -> Build LVar) -> Build LVar
checkedStep op t (lo,hi) x failed ok = do
  immediate <- constantOf x
  let up = op == "add"
      before = if up then bounded lo (hi - 1) else bounded (lo + 1) hi
      after = if up then bounded (lo + 1) hi else bounded lo (hi - 1)
      trim = if up then "bounded_int_trim_max" else "bounded_int_trim_min"
      step values = do
        [v] <- pure values
        k <- literalValue (bounded 1 1) 1
        y <- one (Op ("bounded_int_" <> op) [Type before,Type (bounded 1 1)]) [v,k] after
        one (Op "upcast" [Type after,Type t]) [y] t >>= ok
  case immediate of
    Just (TyCon (QualName ["Const"]) [GType u,GConst (ConstInt n)])
      | u == t, lo <= n, n <= hi
      , let advanced = if up then n+1 else n-1
      , lo <= advanced, advanced <= hi -> literalValue t advanced >>= ok
    _ -> split [] (typed trim t) [x] [([],const failed), ([before],step)]

step128 :: Text -> LVar -> Build LVar -> (LVar -> Build LVar) -> Build LVar
step128 op = checkedStep op u128 (0, 2 ^ (128 :: Int) - 1)

unitStep :: Text -> [Expr] -> Maybe (Expr, LVar -> Build LVar)
unitStep op [x,Expr t _ (ELit 1)]
  | op `elem` ["add","sub"], exprTy x == t
  , Just (signed,w) <- integerWidth t, w <= 128
  , Just bounds <- integerRange t =
      let msg = nameOf t <> "_" <> op <> if signed && op == "sub" then " Underflow" else " Overflow"
      in Just (x, \v -> checkedStep op t bounds v (panic msg) pure)
  | op `elem` ["add","sub"], exprTy x == t, t == u256 =
      Just (x, \v -> do
        [lo,hi] <- deconstruct v
        let failed = panic ("u256_" <> op <> " Overflow")
            carry h = do
              l <- literalValue u128 (if op == "add" then 0 else 2 ^ (128 :: Int) - 1)
              construct u256 [l,h]
        step128 op lo (step128 op hi failed carry) (\l -> construct u256 [l,hi]))
unitStep _ _ = Nothing

-- A positive, in-range source literal can be emitted as NonZero directly.
-- Retain the zero check and its panic for runtime or zero-valued divisors.
literalDivisor :: Text -> [Expr] -> Maybe (Expr, LVar -> Build LVar)
literalDivisor op [x, Expr t _ (ELit n)]
  | op `elem` ["div","mod"], t == exprTy x
  , Just (False,w) <- integerWidth t, w <= 256, n > 0, n < 2 ^ w =
      Just (x, \v -> do
        d <- literalValue (nonzero t) n
        (q,r) <- divmodValue v d
        pure (if op == "div" then q else r))
literalDivisor _ _ = Nothing

zeroCase :: LVar -> Build LVar -> (LVar -> Build LVar) -> Build LVar
zeroCase x zero non = do
  t <- varType x
  let op = case nameOf t of
        "BoundedInt" -> typed "bounded_int_is_zero" t
        "EcPoint" -> plain "ec_point_is_zero"
        _ | Just (True,_) <- integerWidth t -> typed "bounded_int_is_zero" t
        n -> plain (n <> "_is_zero")
  split [] op [x] [([], const zero), ([nonzero t], \vs -> do [v] <- pure vs; non v)]

binaryOp :: Text -> Ty -> LVar -> LVar -> Build LVar
binaryOp n t x y = one (plain n) [x,y] t

invert :: LVar -> Build LVar
invert b = one (plain "bool_not_impl") [b] bool

equal :: LVar -> LVar -> Build LVar
equal a b = do
  t <- varType a
  ds <- typesOf
  let compareAs target = do
        x <- cast "into" target a
        y <- cast "into" target b
        equal x y
      difference op = do
        x <- binaryOp op t a b
        zeroCase x (boolValue True) (const (boolValue False))
  case t of
    Named "felt252" -> difference "felt252_sub"
    Named "qm31" -> difference "qm31_sub"
    Named "bool" -> binaryOp "bool_xor_impl" bool a b >>= invert
    App "NonZero" item -> compareAs item
    Named name | name `elem` ["bytes31", "ClassHash", "ContractAddress"] -> compareAs felt
    TyCon (QualName ["BoundedInt"]) _ -> compareAs felt
    _ | Just _ <- members ds t -> do
          xs <- deconstruct a
          ys <- deconstruct b
          comparisons <- zipWithM equal xs ys
          case comparisons of
            [] -> boolValue True
            z : zs -> foldM (binaryOp "bool_and_impl" bool) z zs
      | Just variants' <- variants ds t ->
          enumCase a [\x -> enumCase b [\y -> if i == j then equal x y else boolValue False
                                       | j <- [0 .. length variants' - 1]]
                     | i <- [0 .. length variants' - 1]]
      | Just _ <- integerWidth t ->
          split [] (plain (nameOf t <> "_eq")) [a,b] [([], const (boolValue False)), ([], const (boolValue True))]
      | otherwise -> refuse ("equality for " <> tyName t)

less :: LVar -> LVar -> Build LVar
less a b = do
  t <- varType a
  case integerWidth t of
    _ | t == Named "ContractAddress" -> do
      let asWord v = cast "into" felt v >>= cast "into" u256
      x <- asWord a
      y <- asWord b
      less x y
    Just (False,256) -> do
      [lo1,hi1] <- deconstruct a
      [lo2,hi2] <- deconstruct b
      same <- equal hi1 hi2
      branchBool same (less lo1 lo2) (less hi1 hi2)
    Just (signed,w) | w <= 128 -> do
      let op = nameOf t <> (if signed then "_diff" else "_overflowing_sub")
          resultTy = uint w
      split [rc] (plain op) [a,b] [([resultTy], const (boolValue False)), ([resultTy], const (boolValue True))]
    _ -> refuse ("ordering for " <> tyName t)

-- | Casting passes success and failure continuations explicitly. In
-- particular a failed TryInto produces None, not an unconditional panic.
cast :: Text -> Ty -> LVar -> Build LVar
cast op ret v = case (op,ret) of
  ("try_into", App "Option" target) -> convert target v (enum ret 0) (unitValue >>= enum ret 1)
  ("try_into", _) -> failAt "TryInto result is not an option"
  (_, Named "EthAddress") -> do
    src <- varType v
    unless (src == ret || (src == u256 && op == "into"))
      (invalid "E2311: conversion to EthAddress from a felt requires try_into")
    convert ret v pure (invalid "invalid EthAddress conversion")
  _ -> convert ret v pure (invalid "fallible conversion requires try_into")

convert :: Ty -> LVar -> (LVar -> Build LVar) -> Build LVar -> Build LVar
convert target v ok no = do
  src <- varType v
  let direct op = one (plain op) [v] target >>= ok
      narrow op = split [rc] op [v]
        [([target], \xs -> do [x] <- pure xs; ok x), ([], const no)]
      toFelt = one (plain (nameOf src <> "_to_felt252")) [v] felt
      widen = one (Op "upcast" [Type src,Type target]) [v] target >>= ok
      addresses = [("StorageAddress","storage_address"),("ContractAddress","contract_address"),("ClassHash","class_hash")]
      signedWidth x = case integerWidth x of Just (True,_) -> True; _ -> False
  case (src,target) of
    _ | src == target -> ok v
    -- The storage path's generic argument is a marker. The hash state is
    -- carried intact when switching views, including Mutable<T> to T.
    (TyCon family [GType _],TyCon other [GType _])
      | family == other && family == QualName ["core","starknet","storage","StoragePath"] ->
          deconstruct v >>= construct target >>= ok
    (App "NonZero" t, _) | t == target -> one (typed "unwrap_non_zero" t) [v] t >>= ok
    (_,App "NonZero" t) | t == src -> zeroCase v no ok
    (_,Named "qm31") | src == m31 -> direct "qm31_from_m31"
    (Named "bool", Named "felt252") -> direct "bool_to_felt252"
    (Named "EthAddress", Named "felt252") -> do
      [value] <- deconstruct v
      ok value
    -- A felt must fit in the 160-bit range. All single-limb values fit.
    -- In the other branch only the high limb needs a comparison.
    (Named "felt252", Named "EthAddress") -> do
      let accepted = construct target [v] >>= ok
      split [rc] (plain "u128s_from_felt252") [v]
        [ ([u128], const accepted)
        , ([u128,u128], \xs -> do
            [hi,_] <- pure xs
            bound <- literalValue u128 (2 ^ (32 :: Int))
            fits <- less hi bound
            branchBool fits accepted no) ]
    -- The u256 conversion deliberately retains the least significant
    -- twenty bytes, including when the original word exceeds the field.
    (Named "u256", Named "EthAddress") -> do
      [lo,hi] <- deconstruct v
      bound <- literalValue (nonzero u128) (2 ^ (32 :: Int))
      (_,top) <- divmodValue hi bound
      h <- one (plain "u128_to_felt252") [top] felt
      l <- one (plain "u128_to_felt252") [lo] felt
      radix <- literalValue felt (2 ^ (128 :: Int))
      high <- binaryOp "felt252_mul" felt h radix
      value <- binaryOp "felt252_add" felt high l
      construct target [value] >>= ok
    (Named "bytes31", Named "felt252") -> direct "bytes31_to_felt252"
    (Named "felt252", Named "bytes31") -> narrow (plain "bytes31_try_from_felt252")
    (Named "felt252", Named "u128") -> split [rc] (plain "u128s_from_felt252") [v]
      [([u128], \xs -> do [x] <- pure xs; ok x), ([u128,u128], const no)]
    (Named "felt252", Named "u256") -> do
      limbs <- splitResults [rc] (plain "u128s_from_felt252") [v]
        [ ([u128], \xs -> do [lo] <- pure xs; z <- literalValue u128 0; pure [lo,z])
        , ([u128,u128], \xs -> do [hi,lo] <- pure xs; pure [lo,hi])]
      construct u256 limbs >>= ok
    (Named "u256", Named "felt252") -> do
      [lo,hi] <- deconstruct v
      -- P = highBound * 2^128 + 1. A high limb equal to the bound
      -- admits exactly the zero low limb. Check both before entering
      -- the field so neither P nor an overflowing word can wrap to 0.
      let base = 2 ^ (128 :: Int)
      highBound <- literalValue u128 (primeP `div` base)
      let within capture = split [] (plain "u128_eq") [hi,highBound]
            [ ([],const (capture True))
            , ([],const (zeroCase lo (capture True) (const (capture False)))) ]
          joinLimbs = do
            h <- one (plain "u128_to_felt252") [hi] felt
            l <- one (plain "u128_to_felt252") [lo] felt
            radix <- literalValue felt base
            top <- binaryOp "felt252_mul" felt h radix
            binaryOp "felt252_add" felt top l >>= ok
      split [rc] (plain "u128_overflowing_sub") [highBound,hi]
        [ ([u128],const (splitCondition within joinLimbs no))
        , ([u128],const no) ]
    (Named "u256", _) | Just _ <- integerWidth target -> do
      [lo,hi] <- deconstruct v
      zeroCase hi (convert target lo ok no) (const no)
    (_,Named "u256") | Just (False,w) <- integerWidth src, w <= 128 ->
      convert u128 v (\lo -> do z <- literalValue u128 0; construct u256 [lo,z] >>= ok) no
    (Named "felt252", Named n) | Just prefix <- lookup n addresses -> narrow (plain (prefix <> "_try_from_felt252"))
    (Named n, Named "felt252") | Just prefix <- lookup n addresses -> direct (prefix <> "_to_felt252")
    (Named "felt252", _) | Just _ <- integerWidth target -> narrow (plain (nameOf target <> "_try_from_felt252"))
    (_,Named "felt252") | Just _ <- integerWidth src -> toFelt >>= ok
    _ | Just (lo,hi) <- integerRange src, Just (lo',hi') <- integerRange target ->
          if lo' <= lo && hi <= hi' then widen
          else if signedWidth src /= signedWidth target then toFelt >>= \x -> convert target x ok no
          else narrow (Op "downcast" [Type src, Type target])
      | otherwise -> refuse ("conversion " <> tyName src <> " -> " <> tyName target)

verify :: LVar -> Build ()
verify token = do
  [] <- effect [rc] (plain "u128_mul_guarantee_verify") [token] []
  pure ()

-- Cairo discharges the outstanding product guarantees in reverse output
-- order, independently on each arm. Each step threads the RangeCheck
-- pointer returned by its predecessor through the ordinary effect builder.
verifyProducts :: [LVar] -> Build ()
verifyProducts = mapM_ verify . reverse

divmodValue :: LVar -> LVar -> Build (LVar, LVar)
divmodValue a nz = do
  t <- varType a
  let (op,remTy,count) = case t of
        Named "u256" -> ("u256_safe_divmod", u256, 1)
        Named "u512" -> ("u512_safe_divmod_by_u256", u256, 5)
        _ -> (nameOf t <> "_safe_divmod", t, 0)
  q : r : tokens <- effect [rc] (plain op) [a,nz] ([t,remTy] <> replicate count guarantee)
  verifyProducts tokens
  pure (q,r)

-- | Low limb first, as in the public u256 struct. The raw Sierra
-- u128_guarantee_mul libfunc returns high, low, guarantee.
mul128 :: LVar -> LVar -> Build (LVar,LVar)
mul128 a b = do
  [hi,lo,token] <- invoke (plain "u128_guarantee_mul") [a,b] [u128,u128,guarantee]
  verify token
  pure (lo,hi)

-- | Return a word and its overflow flag. Signed instructions distinguish
-- underflow (branch 1) and overflow (branch 2).
withOverflow :: Text -> LVar -> LVar -> (Int -> LVar -> Build LVar) -> Build LVar
withOverflow op a b k = do
  t <- varType a
  case integerWidth t of
    Just (signed,w) | w <= 128 -> do
      let lib = nameOf t <> "_overflowing_" <> op <> (if signed then "_impl" else "")
      split [rc] (plain lib) [a,b]
        [([t], \xs -> do [x] <- pure xs; k i x) | i <- if signed then [0,1,2] else [0,1]]
    _ -> refuse ("overflowing " <> op <> " for " <> tyName t)

-- The outgoing carry is a single bit. Summing the carry bits with
-- bounded_int_add avoids unnecessary u128 range checks in a wide product.
add128 :: LVar -> LVar -> Build (LVar,LVar)
add128 a b = do
  let bit = bounded 0 1
  pair <- withOverflow "add" a b $ \i x -> do
    carry <- literalValue bit (toInteger i)
    construct (TyTuple [u128,bit]) [x,carry]
  [x,c] <- deconstruct pair
  pure (x,c)

carrySum :: LVar -> [LVar] -> Build LVar
carrySum first rest = do
  let extend (v,n) next = do
        let add = Op "bounded_int_add" [Type (bounded 0 n),Type (bounded 0 1)]
        combined <- one add [v,next] (bounded 0 (n+1))
        pure (combined,n+1)
  (value,count) <- foldM extend (first,1) rest
  one (Op "upcast" [Type (bounded 0 count),Type u128]) [value] u128

wrapWord :: Text -> LVar -> LVar -> Build LVar
wrapWord op a b = withOverflow op a b (const pure)

wideMul :: LVar -> LVar -> Build LVar
wideMul a b = do
  t <- varType a
  case integerWidth t of
    Just (False,256) -> do
      [a0,a1] <- deconstruct a
      [b0,b1] <- deconstruct b
      (w0,h00) <- mul128 a0 b0
      (l01,h01) <- mul128 a0 b1
      (l10,h10) <- mul128 a1 b0
      (l11,h11) <- mul128 a1 b1
      (s,c0) <- add128 h00 l01
      (w1,c1) <- add128 s l10
      (p,c2) <- add128 h01 h10
      (q,c3) <- add128 p l11
      carry <- carrySum c0 [c1]
      (w2,c4) <- add128 q carry
      top <- carrySum c2 [c3,c4]
      w3 <- wrapWord "add" h11 top
      construct u512 [w0,w1,w2,w3]
    Just (False,128) -> do
      (lo,hi) <- mul128 a b
      construct u256 [lo,hi]
    Just (signed,w) | w < 128 ->
      binaryOp (nameOf t <> "_wide_mul") ((if signed then sint else uint) (2*w)) a b
    _ -> refuse ("wide multiplication for " <> tyName t)

data Mode = Checked | Wrapping | Overflowing | Panicking
  deriving stock (Eq)

checked :: Mode -> Text -> Ty -> Int -> LVar -> Build LVar
checked how op ty overflow value = case how of
  Wrapping -> pure value
  Overflowing -> do
    flag <- boolValue (overflow /= 0)
    construct (TyTuple [ty,bool]) [value,flag]
  Checked | overflow == 0 -> enum (option ty) 0 value
          | otherwise -> unitValue >>= enum (option ty) 1
  Panicking | overflow == 0 -> pure value
            | otherwise -> do
                let under = case integerWidth ty of Just (True,_) -> overflow == 1; _ -> False
                panic (nameOf ty <> "_" <> op <> if under then " Underflow" else " Overflow")

-- Metered checked arithmetic keeps the two limbs in Cairo's order. The
-- high overflow bit crosses the low-limb operation, and a carry of one
-- uses the endpoint test instead of another charged range check.
meteredLimbAdd :: Mode -> Text -> LVar -> LVar -> Build LVar
meteredLimbAdd how op a b = do
  [a0,a1] <- deconstruct a
  [b0,b1] <- deconstruct b
  initial <- withOverflow op a1 b1 $ \i high -> do
    flag <- boolValue (i /= 0)
    construct (TyTuple [u128,bool]) [high,flag]
  [high,flag] <- deconstruct initial
  let overflow = checked how op u256 1 a
      combine failed = do
        limbs <- withOverflow op a0 b0 $ \i lo -> do
          hi <- if i == 0 then pure high else step128 op high failed pure
          construct (TyTuple [u128,u128]) [lo,hi]
        values <- deconstruct limbs
        branchBool flag failed (construct u256 values >>= checked how op u256 0)
  if how == Checked then withFallback combine overflow else combine overflow

-- Unsigned addition and subtraction propagate a carry or borrow only
-- when the low limb crosses its endpoint. For checked operations the
-- result is already known on high-limb overflow. Wrapping and overflowing
-- operations must still compute the returned low 256 bits.
limbAdd :: Mode -> Text -> LVar -> LVar -> Build LVar
limbAdd how op a b = do
  [a0,a1] <- deconstruct a
  [b0,b1] <- deconstruct b
  let finishWord flag lo hi = construct u256 [lo,hi] >>= checked how op u256 flag
  withOverflow op a1 b1 $ \highFlag high ->
    if highFlag /= 0 && how `elem` [Checked,Panicking]
      then checked how op u256 highFlag a
      else withOverflow op a0 b0 $ \carry lo ->
        if carry == 0
          then finishWord highFlag lo high
          else do
            k <- literalValue u128 1
            withOverflow op high k $ \carryFlag hi -> finishWord (max highFlag carryFlag) lo hi

-- Both pinned corelibs keep u256_overflowing_mul as a shared function.
-- Its call charge, both ordered comparisons, and the final carry branch
-- affect metered execution even though its result fits three limbs.
productName :: QualName
productName = QualName ["core","integer","u256_overflowing_mul"]

productType :: Ty
productType = TyTuple [u256,bool]

multiplicationHelpers :: Bool -> Program -> [LFunction] -> Either FrontError [LFunction]
multiplicationHelpers metered prog fs
  | metered && any needsProduct fs = do
      let x = VarId 0
          y = VarId 1
          params = [Param x u256 False,Param y u256 False]
          body = Expr productType unknownSpan (EIntrinsic "overflowing_mul" [] [])
          declaration = FnDecl productName [] [] params [] Map.empty productType [rc] True InlineNever body
      (helper,_) <- lowerFn metered prog declaration $ do
        a <- getVar x
        b <- getVar y
        overflowingProduct a b
      pure [helper]
  | otherwise = pure []
  where
    needsProduct f = or [q == productName | LBlock ss _ <- Map.elems (lfnBlocks f),
                            Invoke (Op "function_call" [UserFn q]) _ _ <- ss]

callProduct :: Mode -> LVar -> LVar -> Build LVar
callProduct how a b = do
  [pair] <- effect [rc] (Op "function_call" [UserFn productName]) [a,b] [productType]
  if how == Overflowing then pure pair else do
    [word,flag] <- deconstruct pair
    if how == Wrapping then pure word
      else branchBool flag (checked how "mul" u256 1 word) (checked how "mul" u256 0 word)

-- The high half of either cross-product is already out of range.
-- Otherwise the high-high term contributes iff both operands' upper
-- limbs are positive. The comparisons 0 < high use the underflow arms
-- of 0 - high, retaining the two RangeCheck cells in the worst case.
overflowingProduct :: LVar -> LVar -> Build LVar
overflowingProduct a b = do
  [a0,a1] <- deconstruct a
  [b0,b1] <- deconstruct b
  (lo,c) <- mul128 a0 b0
  (p,hp) <- mul128 a0 b1
  (q,hq) <- mul128 a1 b0
  let no = boolValue False
      yes = boolValue True
      highHigh = do
        zero <- literalValue u128 0
        withOverflow "sub" zero a1 $ \i _ ->
          if i == 0 then no else withOverflow "sub" zero b1 $ \j _ -> boolValue (j /= 0)
      cross lost = zeroCase hp (do
        clear <- zeroCase hq yes (const no)
        nonzeroHigh <- invert clear
        branchBool nonzeroHigh lost highHigh) (const lost)
  first <- withOverflow "add" c p $ \overflow x -> do
    flag <- if overflow == 0 then withFallback cross yes else yes
    construct (TyTuple [u128,bool]) [x,flag]
  [mid,early] <- deconstruct first
  withOverflow "add" mid q $ \overflow hi -> do
    flag <- if overflow == 0 then pure early else yes
    word <- construct u256 [lo,hi]
    construct productType [word,flag] >>= finish

-- Modulo 2^256 only three 128-bit products contribute. Overflow occurs
-- exactly when the omitted high-high product, a cross-product's high
-- limb, or a carry out of the second limb is nonzero. Keep every
-- multiplication guarantee on the original path.
limbMul :: Mode -> LVar -> LVar -> Build LVar
limbMul how a b = do
  [a0,a1] <- deconstruct a
  [b0,b1] <- deconstruct b
  (lo,c) <- mul128 a0 b0
  (p,hp) <- mul128 a0 b1
  (q,hq) <- mul128 a1 b0
  if how == Wrapping then do
    hi <- wrapWord "add" c p >>= \s -> wrapWord "add" s q
    construct u256 [lo,hi]
  else do
    let no = boolValue False
        yes = boolValue True
        both = zeroCase a1 no (const (zeroCase b1 no (const yes)))
        lost = zeroCase hp (zeroCase hq both (const yes)) (const yes)
        pair = TyTuple [u128,bool]
    first <- withOverflow "add" c p $ \overflow x -> do
      flag <- if overflow == 0 then lost else yes
      construct pair [x,flag]
    [mid,early] <- deconstruct first
    second <- withOverflow "add" mid q $ \overflow x -> do
      flag <- if overflow == 0 then pure early else yes
      construct pair [x,flag]
    [hi,flag] <- deconstruct second
    word <- construct u256 [lo,hi]
    if how == Overflowing
      then construct (TyTuple [u256,bool]) [word,flag]
      else branchBool flag (checked how "mul" u256 1 word) (checked how "mul" u256 0 word)

arith :: Mode -> Text -> LVar -> LVar -> Build LVar
arith how op a b = do
  t <- varType a
  let done = checked how op t
      assertHighZero x hi = zeroCase hi (done 0 x) (const (done 1 x))
  case t of
    Named "felt252" | how == Panicking && op `elem` ["add","sub","mul"] -> binaryOp ("felt252_" <> op) felt a b
    Named "u256" | op `elem` ["add","sub"] -> do
      metered <- isMetered
      if metered && how `elem` [Panicking, Checked] then meteredLimbAdd how op a b else limbAdd how op a b
    Named "u256" | op == "mul" -> do
      metered <- isMetered
      if metered then callProduct how a b else limbMul how a b
    Named "i128" | op == "mul", how == Panicking -> do
      (ma,na) <- magnitude a
      (mb,nb) <- magnitude b
      negative <- binaryOp "bool_xor_impl" bool na nb
      (lo,hi) <- mul128 ma mb
      let failure = panic "i128_mul Overflow"
      zeroCase hi (signedWord t lo negative failure) (const failure)
    Named "u128" | op == "mul" -> do
      (lo,hi) <- mul128 a b
      one (plain "u128_to_felt252") [hi] felt >>= assertHighZero lo
    _ | op `elem` ["add","sub"] -> withOverflow op a b done
      | op == "mul", Just (signed,w) <- integerWidth t, w < 128 -> do
          wide <- wideMul a b
          case how of
            Panicking -> convert t wide (done 0) (panic (nameOf t <> "_mul Overflow"))
            Checked -> convert t wide (done 0) (unitValue >>= enum (option t) 1)
            _ | signed -> refuse "signed wrapping multiplication"
              | otherwise -> do
                  -- Split a 2w-bit product at 2^w. With a singleton divisor,
                  -- Sierra bounds both outputs by 2^w - 1, so the low limb
                  -- needs no fallible conversion or synthetic panic edge.
                  let radix = 2 ^ w
                      divisor = bounded radix radix
                      limb = bounded 0 (radix - 1)
                      splitWord = Op "bounded_int_div_rem" [Type (uint (2*w)),Type divisor]
                      widen v = one (Op "upcast" [Type limb,Type t]) [v] t
                  modulus <- literalValue (nonzero divisor) radix
                  [q,r] <- effect [rc] splitWord [wide,modulus] [limb,limb]
                  lo <- widen r
                  if how == Wrapping then pure lo else widen q >>= assertHighZero lo
      | otherwise -> refuse (op <> " for " <> tyName t)

bits :: Text -> LVar -> LVar -> Build LVar
bits op a b = do
  t <- varType a
  case t of
    Named "bool" -> binaryOp ("bool_" <> op <> "_impl") bool a b
    Named "u256" -> do
      xs <- deconstruct a
      ys <- deconstruct b
      zipWithM (bits op) xs ys >>= construct t
    _ | Just (False,w) <- integerWidth t, w <= 128 -> do
          let lib = if w == 128 then "bitwise" else nameOf t <> "_bitwise"
          outs <- effect [Named "Bitwise"] (plain lib) [a,b] [t,t,t]
          case findIndex (== op) ["and","xor","or"] of
            Just i -> pure (outs !! i)
            Nothing -> failAt "bad bitwise operation"
      | otherwise -> refuse ("bitwise " <> tyName t)

numeric :: Text -> Ty -> [LVar] -> Build LVar
numeric op t xs = case (op,xs) of
  (_, [a,b]) | op `elem` ["bounded_int_add","bounded_int_sub","bounded_int_mul"] -> do
    lhs <- varType a
    rhs <- varType b
    unless (boundedResult op lhs rhs == Just t) (invalid "wrong result range for bounded arithmetic")
    one (Op op [Type lhs,Type rhs]) [a,b] t
  ("eq",[a,b]) -> equal a b
  ("ne",[a,b]) -> equal a b >>= invert
  ("byte_index_inc",[index]) ->
    checkedStep "add" (bounded 0 30) (0,30) index (unitValue >>= enum t 1) (enum t 0)
  ("byte_append_info",[total]) -> do
    -- A nonempty word of at most 31 bytes joins 0..30 pending bytes.
    -- The sum either fits or spills exactly one full 31-byte word.
    let small = bounded 1 30
        large = bounded 31 61
        index = bounded 0 30
    split [rc] (Op "bounded_int_constrain" [Type (bounded 1 61),Value 31]) [total]
      [ ([small],\vs -> one (Op "upcast" [Type small,Type index]) vs index >>= enum t 0)
      , ([large],\vs -> do
           k <- literalValue (bounded 31 31) 31
           one (Op "bounded_int_sub" [Type large,Type (bounded 31 31)]) (vs <> [k]) index >>= enum t 1) ]
  ("byte_nonempty_index",[index]) ->
    split [] (typed "bounded_int_trim_min" (bounded 0 30)) [index]
      [ ([],const (unitValue >>= enum t 1))
      , ([bounded 1 30],\vs -> do [nz] <- pure vs; enum t 0 nz) ]
  ("byte_length_sub_offset",[len,offset]) -> do
    -- ByteSpan::into_iter on an empty data span. The offset can trim
    -- the pending word, but must never wrap an unsigned subtraction.
    let width = bounded 0 31
        diff = bounded (-30) 31
    delta <- one (Op "bounded_int_sub" [Type width,Type (bounded 0 30)]) [len,offset] diff
    split [rc] (Op "bounded_int_constrain" [Type diff,Value 0]) [delta]
      [ ([bounded (-30) (-1)],const (unitValue >>= enum t 1))
      , ([width],\vs -> do [size] <- pure vs; enum t 0 size)]
  ("byte_length_dec",[len]) ->
    let nz = bounded 1 31
    in split [] (typed "bounded_int_trim_min" (bounded 0 31)) [len]
         [ ([],const (unitValue >>= enum t 1))
         , ([nz], \vs -> do
             [nonempty] <- pure vs
             k <- literalValue (bounded 1 1) 1
             index <- one (Op "bounded_int_sub" [Type nz,Type (bounded 1 1)]) [nonempty,k] (bounded 0 30)
             enum t 0 index)]
  ("byte_count",[full,partial]) -> do
    -- The two bounded operations do not overflow even when the final
    -- length would fail its usize conversion.
    let maximumFull = (2 ^ (32 :: Int) - 1) * 31
        len = bounded 0 maximumFull
        size = bounded 0 (maximumFull + 30)
    width <- literalValue (bounded 31 31) 31
    whole <- one (Op "bounded_int_mul" [Type usize,Type (bounded 31 31)]) [full,width] len
    total <- one (Op "bounded_int_add" [Type (bounded 0 30),Type len]) [partial,whole] size
    convert usize total pure (panic "Option::unwrap failed.")
  ("lt",[a,b]) -> less a b
  ("gt",[a,b]) -> less b a
  ("ge",[a,b]) -> less a b >>= invert
  ("le",[a,b]) -> less b a >>= invert
  ("not",[a]) -> invert a
  ("is_zero",[a]) -> zeroCase a (boolValue True) (const (boolValue False))
  ("is_zero_result",[a]) -> zeroCase a (unitValue >>= enum t 0) (enum t 1)
  ("neg",[a]) -> do
    zero <- literalValue t 0
    if t == felt then binaryOp "felt252_sub" t zero a else
      withOverflow "sub" zero a (\i x -> if i == 0 then pure x else panic (nameOf t <> "_neg Underflow"))
  ("bit_not",[a]) | t == u256 -> do
    limbs <- deconstruct a
    traverse (numeric "bit_not" u128 . pure) limbs >>= construct t
  ("bit_not",[a]) | Just (False,w) <- integerWidth t, w <= 128 -> do
    -- MAX - x is always in the original unsigned range. Both the mask
    -- and the result carry their range as a BoundedInt, avoiding an
    -- unnecessary overflow branch and implicit RangeCheck.
    let hi = 2 ^ w - 1
        unitMask = bounded hi hi
        domain = bounded 0 hi
    mask <- literalValue unitMask hi
    bits' <- one (Op "bounded_int_sub" [Type unitMask, Type t]) [mask,a] domain
    one (Op "upcast" [Type domain, Type t]) [bits'] t
  ("felt252_div",[a,b]) -> binaryOp "felt252_div" felt a b
  ("sqrt",[a]) -> do
    ty <- varType a
    [x] <- effect [rc] (plain (nameOf ty <> "_sqrt")) [a] [t]
    pure x
  ("wide_mul",[a,b]) -> wideMul a b
  (_, [a]) | op `elem` ["into","try_into","upcast"] -> cast op t a
  (_, [a,b]) | op `elem` ["and","or","xor"] -> bits op a b
  ("inv_mod",[a,n]) -> inverse a n (enum t 0) (unitValue >>= enum t 1)
  ("mul_mod_n",[a,b,n]) -> do
    word <- wideMul a b
    snd <$> divmodValue word n
  ("bounded_int_div_rem",[a,b]) | TyTuple outputs' <- t -> do
    lhs <- varType a
    App "NonZero" rhs <- varType b
    let operation = Op "bounded_int_div_rem" [Type lhs,Type rhs]
    effect [rc] operation [a,b] outputs' >>= construct t
  ("div_mod_n",[a,b,n]) -> inverse b n (\inv -> do
    word <- one (typed "unwrap_non_zero" u256) [inv] u256
    product' <- wideMul a word
    (_,r) <- divmodValue product' n
    enum t 0 r) (unitValue >>= enum t 1)
  ("div_rem",[a,b]) | TyTuple [w,_] <- t, Just (True,_) <- integerWidth w -> do
    rhs <- one (typed "unwrap_non_zero" w) [b] w
    (q,r) <- signedDivision w a rhs
    construct t [q,r]
  (_, [a,b]) | op `elem` ["div_rem","u512_div"] -> do
    (q,r) <- divmodValue a b
    construct t [q,r]
  (_, [a,b]) | op `elem` ["div","mod"], Just (True,_) <- integerWidth t -> do
    (q,r) <- signedDivision t a b
    pure (if op == "div" then q else r)
  (_, [a,b]) | op `elem` ["div","mod"] -> do
    unless (case integerWidth t of Just (False,_) -> True; _ -> False) (refuse ("division for " <> tyName t))
    nz <- zeroCase b (panic "Division by 0") pure
    (q,r) <- divmodValue a nz
    pure (if op == "div" then q else r)
  (_, [a,b]) | op `elem` ["add","sub","mul"] -> arith Panicking op a b
  (_, [a,b]) | Just n <- T.stripPrefix "overflowing_" op -> arith Overflowing n a b
  (_, [a,b]) | Just n <- T.stripPrefix "result_overflowing_" op -> withOverflow n a b (enum t)
  (_, [a,b]) | Just n <- T.stripPrefix "wrapping_" op -> arith Wrapping n a b
  (_, [a,b]) | Just n <- T.stripPrefix "checked_" op -> arith Checked n a b
  _ -> refuse ("operation " <> op <> " returning " <> tyName t)

-- Take the unsigned magnitude using an ordered difference. Unlike signed
-- negation this is defined for MIN, including the i128 boundary.
magnitude :: LVar -> Build (LVar,LVar)
magnitude v = do
  t <- varType v
  Just (True,w) <- pure (integerWidth t)
  z <- literalValue t 0
  negative <- less v z
  let diff a b = split [rc] (plain (nameOf t <> "_diff")) [a,b]
        [([uint w], \xs -> do [u] <- pure xs; pure u),([uint w], \xs -> do [u] <- pure xs; pure u)]
  absolute <- branchBool negative (diff z v) (diff v z)
  pure (absolute,negative)

signedWord :: Ty -> LVar -> LVar -> Build LVar -> Build LVar
signedWord t v negative failure = do
  u <- varType v
  f <- one (plain (nameOf u <> "_to_felt252")) [v] felt
  raw <- branchBool negative (literalValue felt 0 >>= (\z -> binaryOp "felt252_sub" felt z f)) (pure f)
  convert t raw pure failure

signedDivision :: Ty -> LVar -> LVar -> Build (LVar,LVar)
signedDivision t a b = do
  (ma,na) <- magnitude a
  (mb,nb) <- magnitude b
  negative <- binaryOp "bool_xor_impl" bool na nb
  nz <- zeroCase mb (panic "Division by 0") pure
  (quotient,remainder) <- divmodValue ma nz
  let overflow = panic "attempt to divide with overflow"
  q <- signedWord t quotient negative overflow
  r <- signedWord t remainder na overflow
  pure (q,r)

inverse :: LVar -> LVar -> (LVar -> Build LVar) -> Build LVar -> Build LVar
inverse a n ok no = split [rc] (plain "u256_guarantee_inv_mod_n") [a,n]
  [ (nonzero u256 : replicate 8 guarantee, \vs -> do
       value : tokens <- pure vs
       verifyProducts tokens
       ok value)
  , (replicate 2 guarantee, \tokens -> verifyProducts tokens >> no)
  ]
