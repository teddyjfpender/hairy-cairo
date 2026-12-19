{-# LANGUAGE OverloadedStrings #-}

-- | A reader for upstream's versioned Sierra JSON (@VersionedProgram@, version 1), the format
-- @hc-oracle@ pins as @program.sierra.json@.
module HairyCairo.Sierra.Json
  ( decodeProgram
  , encodeProgram
  , writeProgramFile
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
import HairyCairo.Sierra.Encode (encodeProgram, writeProgramFile)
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
    digits <- parseJSON ds >>= canonicalDigits
    let magnitude = fromDigits digits
    case (sign, null digits) of
      (-1, False) -> pure (negate magnitude)
      (0, True) -> pure 0
      (1, False) -> pure magnitude
      _ -> fail "noncanonical BigInt sign"
  _ -> fail "BigInt must be [sign, digits]"

canonicalDigits :: [Word32] -> Parser [Word32]
canonicalDigits ds = case reverse ds of
  0 : _ -> fail "redundant high limb"
  _ -> pure ds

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
    ("UserType", v) -> withObject "UserTypeId" (\u -> ArgUserType . UserTypeId . fromDigits <$> (u .: "id" >>= canonicalDigits)) v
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

-- Collect references only in the Sierra schema. Unrelated extension fields
-- and annotations must not rename instructions or user types. A declaration,
-- when named, takes precedence over references.
extraNames :: Object -> Parser Names
extraNames o = do
  ts <- o .: "type_declarations" :: Parser [Object]
  ls <- o .: "libfunc_declarations"
  ss <- o .: "statements"
  fs <- o .: "funcs" :: Parser [Object]
  as <- concat <$> traverse (\d -> d .: "long_id" >>= (.: "generic_args")) (ts <> ls)
  sigs <- traverse (.: "signature") fs
  paramTys <- concat <$> traverse (.: "param_types") sigs
  retTys <- concat <$> traverse (.: "ret_types") sigs
  ps <- concat <$> traverse (.: "params") fs
  pt <- traverse (.: "ty") ps
  pv <- traverse (.: "id") ps
  let invs = mapMaybe (KeyMap.lookup "Invocation") ss
  is <- traverse (withObject "Invocation" pure) invs
  args <- concat <$> traverse (.: "args") is
  branches <- concat <$> traverse (.: "branches") is
  results <- concat <$> traverse (.: "results") branches
  returns <- concat <$> traverse parseJSON (mapMaybe (KeyMap.lookup "Return") ss)
  libIds <- traverse (.: "libfunc_id") is
  let refs k = mapMaybe (KeyMap.lookup k) as
      readRef ctor v = do
        (i, n) <- rawId v
        pure (Named (ctor i) n)
      user = withObject "UserType" $ \u -> Named <$> (UserTypeId . fromDigits <$> u .: "id") <*> u .:? "debug_name"
  Names
    <$> (names <$> traverse (readRef TypeId) (refs "Type" <> paramTys <> retTys <> pt))
    <*> (names <$> traverse (readRef LibfuncId) (refs "Libfunc" <> libIds))
    <*> (names <$> traverse (readRef FunctionId) (refs "UserFunc"))
    <*> (names <$> traverse user (refs "UserType"))
    <*> (names <$> traverse (readRef VarId) (pv <> args <> results <> returns))

program :: Value -> Parser Program
program = withObject "VersionedProgram" $ \o -> do
  version <- o .: "version" :: Parser Integer
  if version /= 1 then fail ("unsupported Sierra JSON version " <> show version) else pure ()
  types <- o .: "type_declarations" >>= traverse typeDecl
  libfuncs <- o .: "libfunc_declarations" >>= traverse libfuncDecl
  stmts <- o .: "statements" >>= traverse statement
  funcs <- o .: "funcs" >>= traverse function
  extra <- extraNames o
  pure
    Program
      { progTypes = map fst types
      , progLibfuncs = map fst libfuncs
      , progStatements = Seq.fromList stmts
      , progFunctions = map fst funcs
      , progNames =
          extra
            { namesTypes = names (map snd types) <> namesTypes extra
            , namesLibfuncs = names (map snd libfuncs) <> namesLibfuncs extra
            , namesFunctions = names (map snd funcs) <> namesFunctions extra
            }
      }
