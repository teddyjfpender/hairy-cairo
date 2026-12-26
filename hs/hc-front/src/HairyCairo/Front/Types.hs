{-# LANGUAGE PatternSynonyms #-}

-- | Semantic types and their corelib identities. Sierra may erase a snapshot
-- of a structurally duplicatable type. Cairo's Copy and Drop traits still
-- govern the source program, even when two layouts coincide.
module HairyCairo.Front.Types
  ( pattern Named, pattern App, pattern App2, pattern IndexEnum, pattern Callable
  , pattern Coupon, coupon, couponTargets
  , nameText, lastName, tyName, genericName, instantiate, nameOf
  , uint, sint, m31, u96, bounded, circuitType, integerWidth, integerRange, boundedResult, unit, felt, bool, never, usize, rc, gas
  , array, box, option, result, nonzero, panicData, panicResult, builtinCosts
  , members, variants, shape, typedArgs, substitute, freeTypes, mapArgsM
  , copyable, droppable, destructible, dictValue, hasTrait, derivedTrait, sierraCopy, sierraDrop, peel
  , execution, infoType, curveName
  , decimal, shortString, shortStringBytes, unknownSpan
  ) where

import Control.Monad (foldM)
import Data.ByteString qualified as BS
import Data.List (find)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as Utf8
import HairyCairo.Front.Core
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Sierra.Registry (primeP)

pattern Named :: Text -> Ty
pattern Named n = TyCon (QualName [n]) []

pattern App :: Text -> Ty -> Ty
pattern App n x = TyCon (QualName [n]) [GType x]

pattern App2 :: Text -> Ty -> Ty -> Ty
pattern App2 n x y = TyCon (QualName [n]) [GType x, GType y]

-- Function identity is part of the type. Retain generic arguments as
-- ordinary type arguments so unification can infer them from a ticket.
-- The private prefix is not a legal Cairo identifier.
pattern Coupon :: [Text] -> [GenericArgC] -> Ty
pattern Coupon path args = TyCon (QualName ("$coupon" : path)) args

coupon :: QualName -> [GenericArgC] -> Ty
coupon (QualName path) = Coupon path

-- A concrete field can carry a ticket without exposing its identity in
-- the enclosing type arguments. Visit each instantiated user declaration
-- once. Nested Wrap<Wrap<T>> can contain tickets for two distinct bodies.
-- Stop at the layout depth limit enforced by Sierra.internType.
couponTargets :: Map QualName TypeDecl -> Ty -> [(QualName,[GenericArgC])]
couponTargets ds initial = go Set.empty [(0 :: Int, initial)]
  where
    go _ [] = []
    go seen ((depth,t):rest)
      | depth > 256 = go seen rest
      | otherwise =
          let visit known children = go known (map (depth + 1,) children <> rest)
          in case t of
            Coupon path args -> (QualName path,args) : go seen rest
            TyCon q args
              | Set.member t seen -> go seen rest
              | Map.member q ds, Just (_,fs) <- shape ds t ->
                  visit (Set.insert t seen) (map snd fs)
              | otherwise -> visit seen (typedArgs args)
            TyTuple fields -> visit seen fields
            TySnapshot inner -> visit seen [inner]
            TyFixedArray inner _ -> visit seen [inner]
            TyClosure _ ts -> visit seen ts
            TyVar _ -> go seen rest

-- The lifted function's signature travels with the environment. Only the
-- captured values occupy Sierra cells, including for an empty environment.
pattern Callable :: QualName -> [Ty] -> Ty -> [Ty] -> Ty
pattern Callable q inputs output captures = TyClosure q [TyTuple inputs, output, TyTuple captures]

-- Private representation of the unit-payload enum used for jump tables.
pattern IndexEnum :: Integer -> Ty
pattern IndexEnum size = TyCon (QualName ["$index"]) [GConst (ConstInt size)]

unknownSpan :: Span
unknownSpan = Span 0 0

decimal :: Show a => a -> Text
decimal = T.pack . show

nameText :: QualName -> Text
nameText (QualName ns) = T.intercalate "::" ns

lastName :: QualName -> Text
lastName (QualName ns) = case reverse ns of
  x : _ -> x
  _ -> ""

nameOf :: Ty -> Text
nameOf (Coupon _ _) = "Coupon"
nameOf (TyCon n _) = lastName n
nameOf _ = ""

-- | Full debug names matter for user type hashes and for the runner's
-- recognition of panic results. Corelib integer names differ from Sierra ids.
tyName :: Ty -> Text
tyName = \case
  Coupon path args -> nameText (instantiate (QualName path) args) <> "::Coupon"
  IndexEnum k -> "index_enum_type<" <> decimal k <> ">"
  TyCon (QualName ["$parameter", n]) [] -> n
  TyTuple ts -> "(" <> T.intercalate ", " (map tyName ts) <> (if length ts == 1 then "," else "") <> ")"
  TySnapshot t -> "@" <> tyName t
  TyFixedArray t k -> "[" <> tyName t <> "; " <> decimal k <> "]"
  TyCon q as -> qualified q <> genericName as
  TyClosure n _ -> nameText n
  TyVar (TyVarId n) -> "?" <> decimal n
  where
    qualified (QualName [n])
      | n `elem` ["u384","CircuitElement","CircuitInput","CircuitModulus","AddInputResult","AddModGate","SubModGate","MulModGate","InverseGate"] = "core::circuit::" <> n
      | Just _ <- integerWidth (Named n) = "core::integer::" <> n
      | otherwise = "core::" <> maybe "" (<> "::") (lookup n modules) <> n
    qualified n = nameText n
    modules =
      [ ("Formatter", "fmt"), ("Error", "fmt"), ("Array", "array"), ("Span", "array"), ("Box", "box"), ("Nullable", "nullable")
      , ("NonZero", "zeroable"), ("Result", "result"), ("Option", "option")
      , ("Panic", "panics"), ("PanicResult", "panics"), ("LoopResult", "internal")
      , ("bytes31", "bytes_31"), ("ByteArray", "byte_array")
      , ("ByteArrayIter","byte_array"), ("ByteSpanIter","byte_array"), ("ShortString","byte_array")
      , ("Range", "ops::range"), ("RangeInclusive", "ops::range")
      , ("RangeIterator", "ops::range"), ("RangeInclusiveIterator", "ops::range")
      , ("ArrayIter","array"), ("SpanIter","array"), ("OptionIter","option")
      , ("Map","iter::adapters::map"), ("Filter","iter::adapters::filter")
      , ("Take","iter::adapters::take"), ("Enumerate","iter::adapters::enumerate")
      , ("Zip","iter::adapters::zip"), ("Chain","iter::adapters::chain")
      , ("Peekable","iter::adapters::peekable")
      , ("IntRange", "ops::range::internal"), ("BoundedInt", "internal::bounded_int"), ("Felt252Dict", "dict")
      , ("Felt252DictEntry", "dict"), ("SquashedFelt252Dict", "dict")
      , ("EcPoint", "ec"), ("EcState", "ec"), ("qm31", "qm31")
      , ("ContractAddress", "starknet::contract_address"), ("ClassHash", "starknet::class_hash")
      , ("EthAddress", "starknet::eth_address")
      , ("Call", "starknet::account")
      , ("Secp256k1Point", "starknet::secp256k1"), ("Secp256r1Point","starknet::secp256r1")
      , ("StorageAddress", "starknet::storage_access"), ("StorageBaseAddress", "starknet::storage_access")
      ]

genericName :: [GenericArgC] -> Text
genericName [] = ""
genericName as = "::<" <> T.intercalate ", " (map arg as) <> ">"
  where
    arg (GType t) = tyName t
    arg (GConst (ConstInt i)) = decimal i
    arg (GConst (ConstBool b)) = if b then "true" else "false"
    arg (GImpl q xs) = nameText q <> genericName xs
    arg (GImplVar (ImplVarId k)) = "impl" <> decimal k

instantiate :: QualName -> [GenericArgC] -> QualName
instantiate name [] = name
instantiate name args = QualName [nameText name <> genericName args]

unit, felt, bool, never, usize, rc, gas :: Ty
unit = TyTuple []
felt = Named "felt252"
bool = Named "bool"
never = Named "never"
usize = uint 32
rc = Named "RangeCheck"
gas = Named "GasBuiltin"

-- With gas disabled the extern table becomes a zero-field struct.
builtinCosts :: Bool -> Ty
builtinCosts True = Named "BuiltinCosts"
builtinCosts False = TyCon (QualName ["core","gas","BuiltinCosts"]) []

bounded :: Integer -> Integer -> Ty
bounded lo hi = TyCon (QualName ["BoundedInt"]) [GConst (ConstInt lo), GConst (ConstInt hi)]

m31, u96 :: Ty
m31 = bounded 0 2147483646
u96 = bounded 0 (2 ^ (96 :: Int) - 1)

-- Non-storable type-level circuit descriptions. The corresponding value
-- expression is instead a zero-size, copyable CircuitElement wrapper.
circuitType :: Ty -> Bool
circuitType (TyTuple ts) = any circuitType ts
circuitType t = nameOf t `elem` ["Circuit","CircuitInput","AddModGate","SubModGate","MulModGate","InverseGate"]

uint, sint :: Int -> Ty
uint n = Named ("u" <> decimal n)
sint n = Named ("i" <> decimal n)

integerWidth :: Ty -> Maybe (Bool, Int)
integerWidth t = find (\(signed, n) -> t == (if signed then sint else uint) n)
  ([(False, k) | k <- [8, 16, 32, 64, 128, 256, 512]] <> [(True, k) | k <- [8, 16, 32, 64, 128]])

integerRange :: Ty -> Maybe (Integer, Integer)
integerRange t
  | t == felt = Just (1 - primeP, primeP - 1)
  | t == Named "bytes31" = Just (0, 2 ^ (248 :: Int) - 1)
  | TyCon (QualName ["BoundedInt"]) [GConst (ConstInt lo), GConst (ConstInt hi)] <- t = Just (lo, hi)
  | otherwise = case integerWidth t of
      Just (True, n) -> Just (-(2 ^ (n - 1)), 2 ^ (n - 1) - 1)
      Just (False, n) -> Just (0, 2 ^ n - 1)
      Nothing -> Nothing

-- Range rule for the nonnegative bounded sum/product used by corelib.
-- The result is represented by a single field element, with no wrap.
-- A wider integer, unrestricted field element or signed operand needs a
-- different proof and is intentionally excluded from this internal path.
boundedResult :: Text -> Ty -> Ty -> Maybe Ty
boundedResult op a b = do
  let interval t
        | nameOf t == "BoundedInt" = integerRange t
        | Just (False,w) <- integerWidth t, w <= 128 = integerRange t
        | otherwise = Nothing
  (lo,hi) <- interval a
  (low,high) <- interval b
  (start,end) <- case op of
    "bounded_int_add" -> Just (lo+low,hi+high)
    "bounded_int_sub" | lo >= high -> Just (lo-high,hi-low)
    "bounded_int_mul" -> Just (lo*low,hi*high)
    _ -> Nothing
  if lo >= 0 && low >= 0 && lo <= hi && low <= high
    && hi < primeP && high < primeP && end < primeP
    then Just (bounded start end) else Nothing

array, box, option, nonzero :: Ty -> Ty
array = App "Array"
box = App "Box"
option = App "Option"
nonzero = App "NonZero"

result :: Ty -> Ty -> Ty
result = App2 "Result"

panicData :: Ty
panicData = TyTuple [Named "Panic", array felt]

panicResult :: [Ty] -> Ty
panicResult = App "PanicResult" . TyTuple

peel :: Ty -> Ty
peel (TySnapshot t) = t
peel t = t

typedArgs :: [GenericArgC] -> [Ty]
typedArgs xs = [t | GType t <- xs]

mapArgsM :: Monad m => (Ty -> m Ty) -> [GenericArgC] -> m [GenericArgC]
mapArgsM f = traverse $ \case
  GType t -> GType <$> f t
  GImpl n as -> GImpl n <$> mapArgsM f as
  other -> pure other

substitute :: Map TyVarId Ty -> Ty -> Ty
substitute env = go
  where
    go t@(TyVar v) = Map.findWithDefault t v env
    go (TyCon n as) = TyCon n (map arg as)
    go (TyTuple ts) = TyTuple (map go ts)
    go (TySnapshot t) = TySnapshot (go t)
    go (TyFixedArray t k) = TyFixedArray (go t) k
    go (TyClosure n ts) = TyClosure n (map go ts)
    arg (GType t) = GType (go t)
    arg (GImpl n as) = GImpl n (map arg as)
    arg a = a

freeTypes :: Ty -> Set TyVarId
freeTypes = \case
  TyVar v -> Set.singleton v
  TyCon _ as -> foldMap freeArg as
  TyTuple ts -> foldMap freeTypes ts
  TySnapshot t -> freeTypes t
  TyFixedArray t _ -> freeTypes t
  TyClosure _ ts -> foldMap freeTypes ts
  where
    -- A coupon can carry a concrete impl witness parameterised by an
    -- inference variable. Include it in both the occurs and closure checks.
    freeArg (GType t) = freeTypes t
    freeArg (GImpl _ args) = foldMap freeArg args
    freeArg _ = Set.empty

-- | Concrete fields of structs and enums, including the selected corelib
-- definitions. Generic user declarations use capture-free numeric type ids.
shape :: Map QualName TypeDecl -> Ty -> Maybe (Bool, [(Text, Ty)])
shape types = \case
  IndexEnum k | k >= 2 && k <= 32767 -> Just (True, fields (replicate (fromInteger k) unit))
  TyTuple ts -> Just (False, fields ts)
  Callable _ _ _ captures -> Just (False, fields captures)
  TyFixedArray t n | n >= 0 && n <= 32767 -> Just (False, fields (replicate (fromInteger n) t))
  TySnapshot t -> fmap (map (fmap TySnapshot)) <$> shape types t
  TyCon (QualName ["core","gas","BuiltinCosts"]) [] -> Just (False, [])
  TyCon (QualName ["core","starknet","storage","storage_base","StorageBase"]) [_] ->
    Just (False, [("__base_address__",felt)])
  TyCon (QualName ["core","starknet","storage","storage_base","FlattenedStorage"]) [_] ->
    Just (False, [])
  TyCon (QualName ["core","starknet","storage","StoragePath"]) [_] ->
    Just (False, [("__hash_state__",TyCon (QualName ["core","pedersen","HashState"]) [])])
  TyCon (QualName ["core","starknet","storage","PendingStoragePath"]) [_] ->
    Just (False, [("__hash_state__",TyCon (QualName ["core","pedersen","HashState"]) []),("__pending_key__",felt)])
  TyCon (QualName ["core","pedersen","HashState"]) [] -> Just (False, [("state",felt)])
  Named "u256" -> Just (False, [("low", uint 128), ("high", uint 128)])
  Named "u384" -> Just (False, [("limb" <> decimal k, u96) | k <- [0 .. 3 :: Int]])
  App "CircuitElement" _ -> Just (False, [])
  App "AddInputResult" c -> Just (True, [("Done", App "CircuitData" c),("More", App "CircuitInputAccumulator" c)])
  Named "u512" -> Just (False, [("limb" <> decimal k, uint 128) | k <- [0 .. 3 :: Int]])
  Named "bool" -> Just (True, [("False", unit), ("True", unit)])
  App "PedersenState" t -> Just (False, [("value", t)])
  Named "PoseidonState" -> Just (False, [("s0", felt),("s1",felt),("s2",felt),("odd",bool)])
  Named "Error" -> Just (False, [])
  Named "Formatter" -> Just (False, [("buffer", Named "ByteArray")])
  Named "EthAddress" -> Just (False, [("address", felt)])
  Named "Call" -> Just (False, [("to",Named "ContractAddress"),("selector",felt),("calldata",App "Span" felt)])
  Named "Panic" -> Just (False, [])
  App "PanicResult" t -> Just (True, [("Ok", t), ("Err", panicData)])
  App "FromNullableResult" t -> Just (True, [("Null", unit), ("NotNull", box t)])
  App "IsZeroResult" t -> Just (True, [("Zero", unit), ("NonZero", nonzero t)])
  App "Option" t -> Just (True, [("Some", t), ("None", unit)])
  App2 "Result" t u -> Just (True, [("Ok", t), ("Err", u)])
  App2 "LoopResult" t u -> Just (True, [("Break", t), ("Return", u)])
  App "Span" t -> Just (False, [("snapshot", TySnapshot (array t))])
  App n t | n `elem` ["Range","RangeInclusive"] -> Just (False, [("start",t),("end",t)])
  App "RangeIterator" t -> Just (False, [("cur",t),("end",t)])
  App "RangeInclusiveIterator" t -> Just (False, [("cur",t),("end",t),("exhausted",bool)])
  App "ArrayIter" t -> Just (False, [("array",array t)])
  App "SpanIter" t -> Just (False, [("span",App "Span" t)])
  Named "ByteArrayIter" -> Just (False, [("inner",Named "ByteSpanIter")])
  Named "ByteSpanIter" -> Just (False, [("data_iter",App "SpanIter" (Named "bytes31"))
                                    , ("current_word",Named "ShortString"), ("remainder",Named "ShortString")])
  Named "ShortString" -> Just (False, [("data",felt),("len",bounded 0 31)])
  App "OptionIter" t -> Just (False, [("inner",option t)])
  App "Take" t -> Just (False, [("iter",t),("n",usize)])
  App "Enumerate" t -> Just (False, [("iter",t),("count",usize)])
  App2 "Map" t f -> Just (False, [("iter",t),("f",f)])
  App2 "Filter" t f -> Just (False, [("iter",t),("predicate",f)])
  App2 "Zip" x y -> Just (False, [("a",x),("b",y)])
  App2 "Peekable" t item -> Just (False, [("iter",t),("peeked",option (option item))])
  App2 "Chain" x y -> Just (True, [("Both",TyTuple [x,y]),("Second",y)])
  Named "ByteArray" -> Just (False, [("data", array (Named "bytes31")), ("pending_word", felt), ("pending_word_len", bounded 0 30)])
  t | Just fields' <- executionFields t -> Just (False, fields')
  TyCon q as ->
    let specialize vs ms = map (fmap (substitute (Map.fromList (zip vs (typedArgs as))))) ms
    in case Map.lookup q types of
      Just (StructDecl _ vs ms) -> Just (False, specialize vs ms)
      Just (EnumDecl _ vs ms) -> Just (True, specialize vs ms)
      _ -> Nothing
  _ -> Nothing
  where
    fields ts = zip (map decimal [0 :: Int ..]) ts

members, variants :: Map QualName TypeDecl -> Ty -> Maybe [Ty]
members ds t = do
  (False, xs) <- shape ds t
  pure (map snd xs)
variants ds t = do
  (True, xs) <- shape ds t
  pure (map snd xs)

-- | Cairo requires a corresponding impl even where the Sierra layout could
-- be duplicated or discarded. Generic derives also require the field traits.
hasTrait :: Program -> Text -> Ty -> Bool
hasTrait p = meets (progTypes p) (Just p) True

-- A trait solver enumerates explicit impls separately at the root. An
-- explicit impl on a child can still discharge a derived parent's bound.
derivedTrait :: Program -> Text -> Ty -> Bool
derivedTrait p = meets (progTypes p) (Just p) False

copyable, droppable :: Program -> Ty -> Bool
copyable p = hasTrait p "Copy"
droppable p = hasTrait p "Drop"

-- Dictionary cells are restricted to corelib's zero-initializable payloads.
-- Nullable makes the empty state available even for a non-Copy inner value.
dictValue :: Ty -> Bool
dictValue (App "Nullable" _) = True
dictValue (Named n) = n `elem` ["felt252","bool","u8","u16","u32","u64","u128"]
dictValue _ = False

-- Dictionaries and outstanding entries require effectful cleanup. They
-- never acquire a Drop witness just because cleanup is available.
destructible :: Program -> Ty -> Bool
destructible p (App family item)
  | family `elem` ["Felt252Dict","Felt252DictEntry"] = dictValue item && droppable p item
destructible p t = droppable p t

sierraCopy, sierraDrop :: Map QualName TypeDecl -> Ty -> Bool
sierraCopy ds = meets ds Nothing False "Copy"
sierraDrop ds = meets ds Nothing False "Drop"

-- | A type can contain itself behind a Box or an Array. Copy and Drop then hold
-- if all other fields have them, so @around@ keeps the questions that led here
-- through fields alone. An explicit impl with a bound on itself stays refused.
meets :: Map QualName TypeDecl -> Maybe Program -> Bool -> Text -> Ty -> Bool
meets ds program = go Set.empty Set.empty
  where
    go around seen explicit tr t
      | (tr,t) `Set.member` around = tr `elem` ["Copy", "Drop"]
      | (tr,t) `Set.member` seen || Set.size seen >= 64 = False
      | otherwise =
          let deeper = Set.insert (tr,t)
              nested = go Set.empty (deeper seen) True
              rec = go (deeper around) (deeper seen) True tr
              fieldsOK = maybe True (all (rec . snd) . snd) (shape ds t)
              matches (Marker trait target constraints) =
                tr == trait && case matchMarker target t of
                  Nothing -> False
                  Just args -> all (\(name,ty) -> nested name (substitute args ty)) constraints
           in case t of
              -- A ticket is zero-sized and droppable in Sierra. Cairo's
              -- source type still needs a declared Drop implementation.
              Coupon _ _ -> tr == "Drop" && case program of
                Nothing -> True
                Just p -> explicit && length (filter matches (progMarkers p)) == 1
              TySnapshot x -> tr `elem` ["Copy", "Drop"] || (tr == "PartialEq" && rec x)
              TyCon (QualName ("core":"starknet":"storage":ns)) _ | Just _ <- program ->
                ns `elem` [["storage_base","StorageBase"],["StoragePath"],["PendingStoragePath"],["StoragePointer"],["StoragePointer0Offset"],
                            ["storage_base","FlattenedStorage"]] && tr `elem` ["Copy","Drop"]
              App "Array" x -> tr `elem` ["Drop","PartialEq"] && rec x
              App "Box" x -> rec x
              App "Nullable" x -> rec x
              App "NonZero" x -> rec x
              App family x | Just _ <- program, family `elem` ["Range","RangeInclusive","RangeIterator"] ->
                tr `elem` ["Drop","PartialEq"] && rec x
              App "RangeInclusiveIterator" x | Just _ <- program -> tr == "Drop" && rec x
              App "IntRange" _ | Just _ <- program -> tr `elem` ["Copy","Drop"]
              App "SpanIter" _ | Just _ <- program -> tr `elem` ["Copy","Drop"]
              TyCon (QualName [family]) _ | Just _ <- program
                , family `elem` ["ArrayIter","OptionIter","ByteArrayIter","ByteSpanIter","Take","Enumerate","Map","Filter","Zip","Chain","Peekable"] ->
                    tr == "Drop" && fieldsOK
              Callable _ _ _ captured -> tr `elem` ["Copy","Drop"] && all rec captured
              App "Uninitialized" _ -> tr == "Drop"
              App "Felt252Dict" _ -> False
              App "Felt252DictEntry" _ -> False
              App "SquashedFelt252Dict" _ -> tr == "Drop"
              TyCon (QualName ["BoundedIntGuarantee"]) _ -> False
              _ | nameOf t `elem` ["CircuitInputAccumulator","CircuitPartialOutputs","CircuitData"] -> tr == "Drop"
                | nameOf t `elem` ["U96Guarantee","U96LimbsLtGuarantee","CircuitFailureGuarantee"] || circuitType t -> False
              Named "Error" | Just _ <- program -> tr == "Drop"
              Named "Call" | Just _ <- program -> tr `elem` ["Copy","Drop"]
              TyCon (QualName ("core":"starknet":"info":_)) [] | Just _ <- program, Just _ <- executionFields t ->
                tr `elem` ["Copy","Drop"]
              Named "GasReserve" -> tr == "Drop"
              Named n | n `elem` ["RangeCheck","RangeCheck96","Bitwise","GasBuiltin","System","Pedersen","Poseidon","EcOp","SegmentArena","AddMod","MulMod","U128MulGuarantee"] -> False
              TyCon q _ | Just p <- program, Just ts <- Map.lookup q (progDerives p) ->
                let derived = tr `Set.member` ts && fieldsOK
                    candidates = if explicit then filter matches (progMarkers p) else []
                 in case candidates of
                   [] -> derived
                   [_] -> not derived
                   _ -> False
              _ | Just (_, fields) <- shape ds t -> all (rec . snd) fields
                | otherwise -> tr `elem` ["Copy", "Drop", "PartialEq"]

-- Unify a declaration pattern with a fixed type without instantiating
-- anything on the queried side. Repeated variables must agree.
matchMarker :: Ty -> Ty -> Maybe (Map TyVarId Ty)
matchMarker target actual = match Map.empty (target,actual)
  where
    match bindings (TyVar v,t) = case Map.lookup v bindings of
      Nothing -> Just (Map.insert v t bindings)
      Just previous | previous == t -> Just bindings
      _ -> Nothing
    match bindings (TyCon left xs,TyCon right ys)
      | left == right && length xs == length ys = foldM argument bindings (zip xs ys)
    match bindings (TyTuple xs,TyTuple ys)
      | length xs == length ys = foldM match bindings (zip xs ys)
    match bindings (TySnapshot x,TySnapshot y) = match bindings (x,y)
    match bindings (TyFixedArray x k,TyFixedArray y j) | k == j = match bindings (x,y)
    match bindings (x,y) | x == y = Just bindings
    match _ _ = Nothing
    argument bindings (GType x,GType y) = match bindings (x,y)
    argument bindings (x,y) | x == y = Just bindings
    argument _ _ = Nothing

shortStringBytes :: BS.ByteString -> Integer
shortStringBytes = BS.foldl' (\acc x -> 256 * acc + toInteger x) 0

shortString :: Text -> Integer
shortString = shortStringBytes . Utf8.encodeUtf8

-- The runner identifies these syscall records by their full user type hash.
infoType :: Int -> Text -> Ty
infoType version name = TyCon (QualName (["core","starknet","info"] <>
  ["v" <> decimal version | version > 1] <> [name])) []

execution :: Int -> Ty
execution version = box (infoType version "ExecutionInfo")

executionFields :: Ty -> Maybe [(Text,Ty)]
executionFields t
  | t == infoType 1 "BlockInfo" =
      Just [("block_number", uint 64), ("block_timestamp", uint 64), ("sequencer_address", addr)]
  | t == infoType 2 "ResourceBounds" =
      Just [("resource", felt), ("max_amount", uint 64), ("max_price_per_unit", uint 128)]
  | Just version <- find (\v -> t == infoType v "ExecutionInfo") [1..3] = Just
      [ ("block_info",box (infoType 1 "BlockInfo")), ("tx_info",box (infoType version "TxInfo"))
      , ("caller_address",addr), ("contract_address",addr), ("entry_point_selector",felt)]
  | Just version <- find (\v -> t == infoType v "TxInfo") [1..3] = Just $
      [ ("version",felt), ("account_contract_address",addr), ("max_fee",uint 128)
      , ("signature",felts), ("transaction_hash",felt), ("chain_id",felt), ("nonce",felt)]
      <> (if version == 1 then [] else
        [ ("resource_bounds", App "Span" (infoType 2 "ResourceBounds")), ("tip",uint 128)
        , ("paymaster_data",felts), ("nonce_data_availability_mode",uint 32)
        , ("fee_data_availability_mode",uint 32), ("account_deployment_data",felts)])
      <> [("proof_facts",felts) | version == 3]
  | otherwise = Nothing
  where
    felts = App "Span" felt
    addr = Named "ContractAddress"

curveName :: Ty -> Maybe Text
curveName = \case
  Named "Secp256k1Point" -> Just "secp256k1"
  Named "Secp256r1Point" -> Just "secp256r1"
  _ -> Nothing
