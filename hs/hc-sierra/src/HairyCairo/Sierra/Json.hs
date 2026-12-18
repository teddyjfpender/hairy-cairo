{-# LANGUAGE OverloadedStrings #-}

-- | A reader for upstream's versioned Sierra JSON (@VersionedProgram@, version 1), the format
-- @hc-oracle@ pins as @program.sierra.json@.
module HairyCairo.Sierra.Json
  ( decodeProgram
  , readProgramFile
  ) where

import Data.Aeson (Object, Value (..), eitherDecodeStrict', withArray, withObject, (.:), (.:?))
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KeyMap
import Data.Aeson.Types (Parser, parseEither, parseJSON)
import Data.Bits (shiftL, (.|.))
import qualified Data.ByteString as BS
import Data.Foldable (toList)
import qualified Data.Map.Strict as Map
import Data.Maybe (mapMaybe)
import Data.Word (Word32, Word64)
import qualified Data.Sequence as Seq
import HairyCairo.Sierra.Program

-- | Reads and decodes a @program.sierra.json@ file.
readProgramFile :: FilePath -> IO (Either String Program)
readProgramFile path = decodeProgram <$> BS.readFile path

-- | Decodes versioned Sierra JSON.
decodeProgram :: BS.ByteString -> Either String Program
decodeProgram bytes = eitherDecodeStrict' bytes >>= parseEither program

-- | A numeric id and its debug name.
rawId :: Value -> Parser (Integer, Maybe String)
rawId = withObject "Id" $ \o -> (,) <$> (toInteger <$> (o .: "id" :: Parser Word64)) <*> o .:? "debug_name"

number :: Value -> Parser Integer
number = fmap fst . rawId

-- | Upstream serialises @BigInt@ as @[sign, [u32 digits, little endian]]@.
bigInt :: Value -> Parser Integer
bigInt = withArray "BigInt" $ \arr -> case toList arr of
  [s, ds] -> do
    sign <- parseJSON s :: Parser Integer
    digits <- parseJSON ds :: Parser [Word32]
    let magnitude = fromDigits digits
    case sign of
      -1 -> pure (negate magnitude)
      0 -> pure 0
      1 -> pure magnitude
      _ -> fail "BigInt sign must be -1, 0 or 1"
  _ -> fail "BigInt must be [sign, digits]"

fromDigits :: [Word32] -> Integer
fromDigits = foldr (\d acc -> (acc `shiftL` 32) .|. toInteger d) 0

single :: Object -> Parser (String, Value)
single o = case KeyMap.toList o of
  [(k, v)] -> pure (Key.toString k, v)
  _ -> fail "expected an object with exactly one key"

genericArg :: Value -> Parser GenericArg
genericArg = withObject "GenericArg" $ \o ->
  single o >>= \case
    ("Type", v) -> ArgType . TypeId <$> number v
    ("Value", v) -> ArgValue <$> bigInt v
    ("UserType", v) -> withObject "UserTypeId" (\u -> ArgUserType . UserTypeId . fromDigits <$> u .: "id") v
    ("UserFunc", v) -> ArgUserFunc . FunctionId <$> number v
    ("Libfunc", v) -> ArgLibfunc . LibfuncId <$> number v
    (k, _) -> fail ("unknown generic argument " <> k)

longId :: Value -> Parser LongId
longId = withObject "LongId" $ \o -> LongId <$> o .: "generic_id" <*> (o .: "generic_args" >>= traverse genericArg)

typeInfo :: Value -> Parser TypeInfo
typeInfo = withObject "DeclaredTypeInfo" $ \o ->
  TypeInfo <$> o .: "storable" <*> o .: "droppable" <*> o .: "duplicatable" <*> o .: "zero_sized"

data Named k = Named k (Maybe String)

typeDecl :: Value -> Parser (TypeDecl, Named TypeId)
typeDecl = withObject "TypeDeclaration" $ \o -> do
  (n, name) <- o .: "id" >>= rawId
  long <- o .: "long_id" >>= longId
  info <- o .:? "declared_type_info" >>= traverse typeInfo
  pure (TypeDecl (TypeId n) long info, Named (TypeId n) name)

libfuncDecl :: Value -> Parser (LibfuncDecl, Named LibfuncId)
libfuncDecl = withObject "LibfuncDeclaration" $ \o -> do
  (n, name) <- o .: "id" >>= rawId
  long <- o .: "long_id" >>= longId
  pure (LibfuncDecl (LibfuncId n) long, Named (LibfuncId n) name)

var :: Value -> Parser VarId
var = fmap VarId . number

branchTarget :: Value -> Parser BranchTarget
branchTarget = \case
  String "Fallthrough" -> pure Fallthrough
  Object o ->
    single o >>= \case
      ("Statement", v) -> ToStatement <$> parseJSON v
      (k, _) -> fail ("unknown branch target " <> k)
  _ -> fail "unknown branch target"

branchInfo :: Value -> Parser BranchInfo
branchInfo = withObject "BranchInfo" $ \o ->
  BranchInfo <$> (o .: "target" >>= branchTarget) <*> (o .: "results" >>= traverse var)

statement :: Value -> Parser Statement
statement = withObject "Statement" $ \o ->
  single o >>= \case
    ("Invocation", v) ->
      withObject
        "Invocation"
        ( \i ->
            fmap Invoke $
              Invocation
                <$> (LibfuncId <$> (i .: "libfunc_id" >>= number))
                <*> (i .: "args" >>= traverse var)
                <*> (i .: "branches" >>= traverse branchInfo)
        )
        v
    ("Return", v) -> Return <$> (parseJSON v >>= traverse var)
    (k, _) -> fail ("unknown statement kind " <> k)

function :: Value -> Parser (Function, Named FunctionId)
function = withObject "Function" $ \o -> do
  (n, name) <- o .: "id" >>= rawId
  sig <- o .: "signature"
  params <- sig .: "param_types" >>= traverse (fmap TypeId . number)
  rets <- sig .: "ret_types" >>= traverse (fmap TypeId . number)
  ps <- o .: "params" >>= traverse param
  entry <- o .: "entry_point"
  pure (Function (FunctionId n) params rets ps entry, Named (FunctionId n) name)
  where
    param = withObject "Param" $ \p -> (,) <$> (p .: "id" >>= var) <*> (TypeId <$> (p .: "ty" >>= number))

names :: Ord k => [Named k] -> Map.Map k String
names = Map.fromList . mapMaybe (\(Named k n) -> (k,) <$> n)

-- Names used only for printing and for encoding Sierra again. Restrict the
-- search to program fields, so extra metadata cannot rename instructions.
extraNames :: Value -> Parser ([Named UserTypeId], [Named VarId])
extraNames = \case
  Object o -> do
    us <- case KeyMap.lookup "UserType" o of
      Just (Object u) -> do
        h <- fromDigits <$> u .: "id"
        n <- u .:? "debug_name"
        pure [Named (UserTypeId h) n]
      _ -> pure []
    let variable v = do
          (i, n) <- rawId v
          pure (Named (VarId i) n)
        refs key = case KeyMap.lookup key o of
          Just (Array vs) -> traverse variable (toList vs)
          _ -> pure []
    vs <- concat <$> traverse refs ["args", "Return", "results"]
    ps <- case KeyMap.lookup "params" o of
      Just (Array arr) -> traverse (withObject "param" (\p -> p .: "id" >>= variable)) (toList arr)
      _ -> pure []
    rest <- foldMapMNames (KeyMap.elems o)
    pure ((us, vs <> ps) <> rest)
  Array a -> foldMapMNames (toList a)
  _ -> pure mempty
  where
    foldMapMNames = fmap (foldr (<>) mempty) . traverse extraNames

program :: Value -> Parser Program
program = withObject "VersionedProgram" $ \o -> do
  version <- o .: "version" :: Parser Integer
  if version /= 1 then fail ("unsupported Sierra JSON version " <> show version) else pure ()
  types <- o .: "type_declarations" >>= traverse typeDecl
  libfuncs <- o .: "libfunc_declarations" >>= traverse libfuncDecl
  stmts <- o .: "statements" >>= traverse statement
  funcs <- o .: "funcs" >>= traverse function
  (us, vs) <- extraNames (Object (KeyMap.filterWithKey (\k _ -> k `elem` ["type_declarations", "libfunc_declarations", "statements", "funcs"]) o))
  pure
    Program
      { progTypes = map fst types
      , progLibfuncs = map fst libfuncs
      , progStatements = Seq.fromList stmts
      , progFunctions = map fst funcs
      , progNames = Names (names (map snd types)) (names (map snd libfuncs)) (names (map snd funcs)) (names us) (names vs)
      }
