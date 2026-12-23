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

import Control.Monad (foldM, when)
import Data.List (find)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import qualified HairyCairo.Sierra.Circuit as C
import HairyCairo.Sierra.Core
import HairyCairo.Sierra.Declared (declaredProperties)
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
  when (Map.size byLong /= length (progTypes p)) (Left (SpecializationError "types" "type declared twice"))
  let functions = Map.fromList [(fnId f, f) | f <- progFunctions p]
      partial = Registry types byLong Map.empty functions
  layouts <- either (Left . SpecializationError "Circuit") Right (C.circuitLayouts (tagOf ds "tuple") p)
  libfuncs <-
    Map.fromList
      <$> traverse (\d -> (ldId d,) <$> specialise ds layouts partial (libfuncName p (ldId d)) (ldLong d)) (progLibfuncs p)
  pure partial {regLibfuncs = libfuncs}
  where
    properties = declaredProperties (tagOf ds "u256", tagOf ds "u512")
      (Map.fromList [(tdId d, (tdLong d, info)) | d <- progTypes p, Just info <- [tdInfo d]])
    addType acc d = do
      core <- coreType (typeName p (tdId d)) (tdLong d)
      info <- maybe (reject d "missing declared_type_info") pure (tdInfo d)
      expected <- either (reject d) pure (properties (tdLong d))
      when (expected /= info) (reject d "the declared properties are not those of the type")
      when (Map.member (tdId d) acc) (reject d "type declared twice")
      let size = sizeOf acc core info
      pure (Map.insert (tdId d) (TypeEntry core info size) acc)
    reject d = Left . SpecializationError (typeName p (tdId d))
