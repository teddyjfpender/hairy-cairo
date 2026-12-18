{-# LANGUAGE OverloadedStrings #-}

-- | Per-function bodies with local branch targets and declaration editing.
--
-- Every rewrite in hc-opt works on 'Body' values: one function's statements with branch targets
-- relative to the function's entry. 'splitBodies' refuses a program whose functions are not
-- contiguous, self-contained statement ranges (upstream's generator always emits them so).
module HairyCairo.Opt.Sierra
  ( Body (..)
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

import Data.Foldable (toList)
import Data.List (find, intercalate, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Sequence as Seq
import HairyCairo.Sierra.Program

-- | Function-local statements with entry-relative targets.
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
