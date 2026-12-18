{-# LANGUAGE OverloadedStrings #-}

-- | Encode Sierra v1 in the field order and indentation used by the pinned
-- VersionedProgram. The byte representation matters for gas metadata. Keep
-- debug names on all references, including user types such as PanicResult.
module HairyCairo.Sierra.Encode (encodeProgram, writeProgramFile) where

import Data.Aeson (ToJSON, encode)
import Data.Bits (shiftR, (.&.))
import qualified Data.ByteString as BS
import Data.ByteString.Builder (Builder, byteString, integerDec, lazyByteString, toLazyByteString)
import qualified Data.ByteString.Lazy as BL
import Data.Foldable (toList)
import qualified Data.Map.Strict as Map
import HairyCairo.Sierra.Program

type Doc = Int -> Builder

-- Only the fixed field names below use literal builders. All variable
-- strings, including debug names, are escaped by the JSON encoder.
object :: [(Builder, Doc)] -> Doc
object fields = group "{" "}" [\i -> "\"" <> key <> "\": " <> val i | (key, val) <- fields]

array :: (a -> Doc) -> [a] -> Doc
array f = group "[" "]" . map f

group :: Builder -> Builder -> [Doc] -> Doc
group left right [] _ = left <> right
group left right (x : xs) n =
  left <> line m <> x m <> foldMap (\y -> "," <> line m <> y m) xs <> line n <> right
  where
    m = n + 2
    line k = "\n" <> byteString (BS.replicate k 32)

scalar :: ToJSON a => a -> Doc
scalar x _ = lazyByteString (encode x)

number :: Integer -> Doc
number x _ = integerDec x

-- BigUint is a little-endian sequence of u32 limbs, including [] for 0.
limbs :: Integer -> Doc
limbs = array number . digits . abs
  where
    digits 0 = []
    digits n = (n .&. 0xffffffff) : digits (shiftR n 32)

-- | Versioned, stripped Sierra JSON, with a final newline.
encodeProgram :: Program -> BS.ByteString
encodeProgram p = BL.toStrict (toLazyByteString (doc 0 <> "\n"))
  where
    names = progNames p
    doc =
      object
        [ ("version", number 1)
        , ("type_declarations", array typeDecl (progTypes p))
        , ("libfunc_declarations", array libfuncDecl (progLibfuncs p))
        , ("statements", array statement (toList (progStatements p)))
        , ("funcs", array function (progFunctions p))
        ]
    named n name = object [("id", n), ("debug_name", scalar name)]
    ty t@(TypeId n) = named (number n) (Map.lookup t (namesTypes names))
    lib l@(LibfuncId n) = named (number n) (Map.lookup l (namesLibfuncs names))
    fun f@(FunctionId n) = named (number n) (Map.lookup f (namesFunctions names))
    var v@(VarId n) = named (number n) (Map.lookup v (namesVars names))
    arg = \case
      ArgType t -> object [("Type", ty t)]
      ArgValue n -> object [("Value", array id [number (signum n), limbs n])]
      ArgUserType u@(UserTypeId n) -> object [("UserType", named (limbs n) (Map.lookup u (namesUserTypes names)))]
      ArgUserFunc f -> object [("UserFunc", fun f)]
      ArgLibfunc l -> object [("Libfunc", lib l)]
    longId (LongId g as) = object [("generic_id", scalar g), ("generic_args", array arg as)]
    typeDecl (TypeDecl t long info) =
      object $
        [("id", ty t), ("long_id", longId long)]
          <> maybe [] (\i -> [("declared_type_info", typeInfo i)]) info
    typeInfo (TypeInfo s d u z) =
      object [("storable", scalar s), ("droppable", scalar d), ("duplicatable", scalar u), ("zero_sized", scalar z)]
    libfuncDecl (LibfuncDecl l long) = object [("id", lib l), ("long_id", longId long)]
    target Fallthrough = const "\"Fallthrough\""
    target (ToStatement n) = object [("Statement", scalar n)]
    branch (BranchInfo t rs) = object [("target", target t), ("results", array var rs)]
    statement (Return vs) = object [("Return", array var vs)]
    statement (Invoke (Invocation l as bs)) = object [("Invocation", invocation)]
      where
        invocation = object [("libfunc_id", lib l), ("args", array var as), ("branches", array branch bs)]
    function (Function f ps rs params entry) =
      object
        [ ("id", fun f)
        , ("signature", object [("param_types", array ty ps), ("ret_types", array ty rs)])
        , ("params", array (\(v, t) -> object [("id", var v), ("ty", ty t)]) params)
        , ("entry_point", scalar entry)
        ]

-- | Write a versioned Sierra artifact.
writeProgramFile :: FilePath -> Program -> IO ()
writeProgramFile path = BS.writeFile path . encodeProgram
