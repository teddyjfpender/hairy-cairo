{-# LANGUAGE OverloadedStrings #-}

-- | Sierra program editing for the O1 pilot: an encoder back to upstream's versioned Sierra JSON
-- (the inverse of "HairyCairo.Sierra.Json"), per-function bodies with local branch targets, and
-- declaration of the types and libfuncs a rewrite needs.
--
-- Every rewrite in hc-opt works on 'Body' values: one function's statements with branch targets
-- relative to the function's entry. 'splitBodies' refuses a program whose functions are not
-- contiguous, self-contained statement ranges (upstream's generator always emits them so).
module HairyCairo.Opt.Sierra
  ( -- * JSON
    UserTypeNames
  , userTypeNames
  , encodeProgram
  , writeProgramFile

    -- * Bodies
  , Body (..)
  , splitBodies
  , assemble

    -- * Declarations
  , libfuncLong
  , libfuncGeneric
  , typeLong
  , ensureLibfunc
  , ensureType
  , findType
  , typeDisplay
  , maxVar
  ) where

import Data.Aeson (Value (..), object, toJSON, (.=))
import qualified Data.Aeson as Aeson
import qualified Data.Aeson.KeyMap as KeyMap
import Data.Bits (shiftR, (.&.))
import qualified Data.ByteString.Lazy as BL
import Data.Foldable (toList)
import Data.List (find, intercalate, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Sequence as Seq
import qualified Data.Text as Text
import HairyCairo.Sierra.Program

-- | Debug names of user types (the reader in "HairyCairo.Sierra.Json" keeps only their ids).
-- Upstream's runner recognises @PanicResult@ by this name, so the encoder must restore it.
type UserTypeNames = Map.Map Integer String

-- | Collects every user type's debug name from a versioned Sierra JSON value.
userTypeNames :: Value -> UserTypeNames
userTypeNames = \case
  Object o ->
    let here = case KeyMap.lookup "UserType" o of
          Just (Object u)
            | Just (Array ds) <- KeyMap.lookup "id" u
            , Just (String name) <- KeyMap.lookup "debug_name" u ->
                Map.singleton (fromDigitValues (toList ds)) (show' name)
          _ -> Map.empty
     in Map.unions (here : map userTypeNames (KeyMap.elems o))
  Array xs -> Map.unions (map userTypeNames (toList xs))
  _ -> Map.empty
  where
    fromDigitValues = foldr (\d acc -> acc * 4294967296 + digitOf d) 0
    digitOf = \case
      Number n -> truncate n
      _ -> 0
    show' = Text.unpack

-- | Upstream's @BigInt@ serialisation: @[sign, [u32 digits, little endian]]@.
bigInt :: Integer -> Value
bigInt n = toJSON [toJSON (signum n), toJSON (digits (abs n))]

digits :: Integer -> [Integer]
digits 0 = []
digits n = (n .&. 0xffffffff) : digits (n `shiftR` 32)

named :: Integer -> Maybe String -> Value
named n name = object ["id" .= n, "debug_name" .= name]

typeRef :: Program -> TypeId -> Value
typeRef p t@(TypeId n) = named n (Map.lookup t (namesTypes (progNames p)))

libfuncRef :: Program -> LibfuncId -> Value
libfuncRef p l@(LibfuncId n) = named n (Map.lookup l (namesLibfuncs (progNames p)))

functionRef :: Program -> FunctionId -> Value
functionRef p f@(FunctionId n) = named n (Map.lookup f (namesFunctions (progNames p)))

varRef :: VarId -> Value
varRef (VarId n) = named n Nothing

genericArg :: UserTypeNames -> Program -> GenericArg -> Value
genericArg uts p = \case
  ArgType t -> object ["Type" .= typeRef p t]
  ArgValue v -> object ["Value" .= bigInt v]
  ArgUserType (UserTypeId n) -> object ["UserType" .= object ["id" .= digits n, "debug_name" .= Map.lookup n uts]]
  ArgUserFunc f -> object ["UserFunc" .= functionRef p f]
  ArgLibfunc l -> object ["Libfunc" .= libfuncRef p l]

longId :: UserTypeNames -> Program -> LongId -> Value
longId uts p (LongId g as) = object ["generic_id" .= g, "generic_args" .= map (genericArg uts p) as]

statementJson :: Program -> Statement -> Value
statementJson p = \case
  Return vs -> object ["Return" .= map varRef vs]
  Invoke (Invocation l as bs) ->
    object
      [ "Invocation"
          .= object
            [ "libfunc_id" .= libfuncRef p l
            , "args" .= map varRef as
            , "branches" .= map branch bs
            ]
      ]
  where
    branch (BranchInfo t rs) = object ["target" .= target t, "results" .= map varRef rs]
    target = \case
      Fallthrough -> String "Fallthrough"
      ToStatement n -> object ["Statement" .= n]

-- | The versioned Sierra JSON upstream reads (@VersionedProgram@ v1, no debug info).
encodeProgram :: UserTypeNames -> Program -> Value
encodeProgram uts p =
  object
    [ "version" .= (1 :: Int)
    , "type_declarations" .= map typeDecl (progTypes p)
    , "libfunc_declarations" .= map libfuncDecl (progLibfuncs p)
    , "statements" .= map (statementJson p) (toList (progStatements p))
    , "funcs" .= map function (progFunctions p)
    ]
  where
    typeDecl (TypeDecl t long info) =
      object $
        ["id" .= typeRef p t, "long_id" .= longId uts p long]
          <> maybe [] (\i -> ["declared_type_info" .= typeInfo i]) info
    typeInfo (TypeInfo s d u z) =
      object ["storable" .= s, "droppable" .= d, "duplicatable" .= u, "zero_sized" .= z]
    libfuncDecl (LibfuncDecl l long) = object ["id" .= libfuncRef p l, "long_id" .= longId uts p long]
    function (Function f ps rs params entry) =
      object
        [ "id" .= functionRef p f
        , "signature" .= object ["param_types" .= map (typeRef p) ps, "ret_types" .= map (typeRef p) rs]
        , "params" .= [object ["id" .= varRef v, "ty" .= typeRef p t] | (v, t) <- params]
        , "entry_point" .= entry
        ]

-- | Writes a program as versioned Sierra JSON.
writeProgramFile :: UserTypeNames -> FilePath -> Program -> IO ()
writeProgramFile uts path = BL.writeFile path . (<> "\n") . Aeson.encode . encodeProgram uts

-- | One function's statements; branch targets are local (0 is the entry).
data Body = Body
  { bodyFunction :: !Function
  , bodyStatements :: ![Statement]
  }
  deriving stock (Eq, Show)

-- | Splits a program into function bodies in statement order. Fails unless every function is a
-- contiguous range from its entry to the next entry and every branch stays inside its range.
splitBodies :: Program -> Either String [Body]
splitBodies p = do
  let fs = sortOn fnEntry (progFunctions p)
      stmts = toList (progStatements p)
      ends = map fnEntry (drop 1 fs) <> [length stmts]
  case fs of
    f : _ | fnEntry f /= 0 -> Left "statement 0 belongs to no function"
    _ -> pure ()
  traverse (body stmts) (zip fs ends)
  where
    body stmts (f, end) = do
      let start = fnEntry f
          local = take (end - start) (drop start stmts)
      ss <- traverse (localise start end) local
      pure (Body f ss)
    localise start end = \case
      Return vs -> pure (Return vs)
      Invoke (Invocation l as bs) -> Invoke . Invocation l as <$> traverse (branch start end) bs
    branch start end (BranchInfo t rs) = case t of
      Fallthrough -> pure (BranchInfo Fallthrough rs)
      ToStatement n
        | n >= start && n < end -> pure (BranchInfo (ToStatement (n - start)) rs)
        | otherwise -> Left ("branch to " <> show n <> " leaves its function")

-- | Reassembles bodies (in the given order) into the program, updating entry points.
assemble :: Program -> [Body] -> Program
assemble p bodies =
  p
    { progStatements = Seq.fromList (concat placed)
    , progFunctions = map relocate (progFunctions p)
    }
  where
    starts = scanl (+) 0 (map (length . bodyStatements) bodies)
    entries = Map.fromList [(fnId (bodyFunction b), s) | (b, s) <- zip bodies starts]
    placed = [map (globalise s) (bodyStatements b) | (b, s) <- zip bodies starts]
    globalise s = \case
      Return vs -> Return vs
      Invoke (Invocation l as bs) -> Invoke (Invocation l as (map (shift s) bs))
    shift s (BranchInfo t rs) = BranchInfo (case t of Fallthrough -> Fallthrough; ToStatement n -> ToStatement (n + s)) rs
    relocate f = f {fnEntry = Map.findWithDefault (fnEntry f) (fnId f) entries}

-- | A libfunc's long id.
libfuncLong :: Program -> LibfuncId -> Maybe LongId
libfuncLong p l = ldLong <$> find ((== l) . ldId) (progLibfuncs p)

-- | A libfunc's generic id ("" when undeclared).
libfuncGeneric :: Program -> LibfuncId -> String
libfuncGeneric p = maybe "" longGeneric . libfuncLong p

-- | A type's long id.
typeLong :: Program -> TypeId -> Maybe LongId
typeLong p t = tdLong <$> find ((== t) . tdId) (progTypes p)

-- | The type declared with this long id, if any.
findType :: Program -> LongId -> Maybe TypeId
findType p long = tdId <$> find ((== long) . tdLong) (progTypes p)

-- | A readable rendering of a type (its debug name, or its long id).
typeDisplay :: Program -> TypeId -> String
typeDisplay p t = fromMaybe (maybe (typeName p t) (longDisplay p) (typeLong p t)) (Map.lookup t (namesTypes (progNames p)))

longDisplay :: Program -> LongId -> String
longDisplay _ (LongId g []) = g
longDisplay p (LongId g as) = g <> "<" <> intercalate ", " (map arg as) <> ">"
  where
    arg = \case
      ArgType t -> typeDisplay p t
      ArgValue v -> show v
      ArgUserType (UserTypeId n) -> "ut@" <> show n
      ArgUserFunc f -> "user@" <> functionName p f
      ArgLibfunc l -> libfuncName p l

-- | The libfunc declared with this long id, declaring it (with a fresh id) if absent.
ensureLibfunc :: LongId -> Program -> (Program, LibfuncId)
ensureLibfunc long p = case find ((== long) . ldLong) (progLibfuncs p) of
  Just d -> (p, ldId d)
  Nothing ->
    let new = LibfuncId (1 + maximum (0 : [n | LibfuncDecl (LibfuncId n) _ <- progLibfuncs p]))
        names = progNames p
     in ( p
            { progLibfuncs = progLibfuncs p <> [LibfuncDecl new long]
            , progNames = names {namesLibfuncs = Map.insert new (longDisplay p long) (namesLibfuncs names)}
            }
        , new
        )

-- | The type declared with this long id, declaring it (with a fresh id and the given declared
-- type info, which upstream re-derives and compares) if absent.
ensureType :: LongId -> TypeInfo -> Program -> (Program, TypeId)
ensureType long info p = case findType p long of
  Just t -> (p, t)
  Nothing ->
    let new = TypeId (1 + maximum (0 : [n | TypeDecl (TypeId n) _ _ <- progTypes p]))
        names = progNames p
     in ( p
            { progTypes = progTypes p <> [TypeDecl new long (Just info)]
            , progNames = names {namesTypes = Map.insert new (longDisplay p long) (namesTypes names)}
            }
        , new
        )

-- | The largest variable id a body mentions (parameters included).
maxVar :: Body -> Integer
maxVar (Body f ss) = maximum (0 : [n | (VarId n, _) <- fnParams f] <> concatMap vars ss)
  where
    vars = \case
      Return vs -> [n | VarId n <- vs]
      Invoke (Invocation _ as bs) -> [n | VarId n <- as <> concatMap biResults bs]
