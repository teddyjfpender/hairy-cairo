-- | Type and libfunc specialisation: what each concrete type is, how many cells it occupies, and
-- each concrete libfunc's signature, price and code, from @libfuncs/operations.sierra-ops@.
-- A program that uses a libfunc without a description is rejected with that libfunc's name: see
-- 'Unsupported'.
module HairyCairo.Sierra.Registry
  ( module HairyCairo.Sierra.Core
  , supportedGenericLibfuncs
  , usesSierraExtensions
  , buildRegistry
  , buildRegistryWith
  ) where

import Control.Monad (foldM)
import Data.List (find)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import qualified HairyCairo.Sierra.Circuit as C
import HairyCairo.Sierra.Core
import HairyCairo.Sierra.Describe (specialise, tagOf)
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Syntax (Descriptions (..), descriptions)

-- | The generic libfunc ids this compiler implements, in the form they appear in @libfuncs/@.
supportedGenericLibfuncs :: Set String
supportedGenericLibfuncs = either (const Set.empty) (\ds -> Map.keysSet (dsOperations ds) Set.\\ dsExtensions ds) descriptions

-- | Extensions are outside the pinned inventory. They have their own compatibility tests and
-- cannot inherit existing certificate claims for similarly named operations.
usesSierraExtensions :: Program -> Bool
usesSierraExtensions = any ((`Set.member` either (const Set.empty) dsExtensions descriptions) . longGeneric . ldLong) . progLibfuncs

-- | Builds the registry from the shipped descriptions.
buildRegistry :: Program -> Either RegistryError Registry
buildRegistry p = either (Left . SpecializationError "operations") (`buildRegistryWith` p) descriptions

-- | Builds the registry, rejecting the first unsupported libfunc (in declaration order), then
-- the first unsupported type.
buildRegistryWith :: Descriptions -> Program -> Either RegistryError Registry
buildRegistryWith ds p = do
  case find (\d -> longGeneric (ldLong d) `Set.notMember` Map.keysSet (dsOperations ds)) (progLibfuncs p) of
    Just d -> Left (Unsupported (longGeneric (ldLong d)) (libfuncName p (ldId d)))
    Nothing -> pure ()
  types <- foldM addType Map.empty (progTypes p)
  let byLong = Map.fromList [(tdLong d, tdId d) | d <- progTypes p]
      functions = Map.fromList [(fnId f, f) | f <- progFunctions p]
      partial = Registry types byLong Map.empty functions
  -- Check the original integer, before lowering any Const to field cells.
  mapM_ (checkConstant partial) (Map.toList types)
  layouts <- either (Left . SpecializationError "Circuit") Right (C.circuitLayouts (tagOf ds "tuple") p)
  libfuncs <-
    Map.fromList
      <$> traverse (\d -> (ldId d,) <$> specialise ds layouts partial (libfuncName p (ldId d)) (ldLong d)) (progLibfuncs p)
  pure partial {regLibfuncs = libfuncs}
  where
    checkConstant r (ty, entry) = case teCore entry of
      TyConst inner args -> case teCore <$> lookupType r inner of
        Just t@(TyUint _) -> checkInt t args
        Just t@(TySint _) -> checkInt t args
        Just TyBytes31 -> checkInt TyBytes31 args
        Just (TyBuiltin name) | name == "ClassHash" || name == "ContractAddress" ->
          case args of
            [ArgValue c] | 0 <= c && c < addressLimit -> pure ()
            _ -> reject "constant outside type range"
        Just (TyNonZero expected) | Just TyFelt252 <- teCore <$> lookupType r expected ->
          case args of
            [ArgType c] | Just (TyConst actual [ArgValue v]) <- teCore <$> lookupType r c
                        , actual == expected && v `mod` primeP /= 0 -> pure ()
            _ -> reject "invalid NonZero felt252 constant"
        _ -> pure ()
      _ -> pure ()
      where
        reject = Left . SpecializationError (typeName p ty)
        checkInt t args = either reject (const (pure ())) (integerConstant t args)
    addType acc d = do
      core <- coreType (typeName p (tdId d)) (tdLong d)
      info <- maybe (Left (SpecializationError (typeName p (tdId d)) "missing declared_type_info")) Right (tdInfo d)
      let size = sizeOf acc core info
      pure (Map.insert (tdId d) (TypeEntry core info size) acc)
