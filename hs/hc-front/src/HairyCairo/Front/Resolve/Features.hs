-- | Scarb feature selection for a local package. Resolve default and named
-- feature dependencies separately from Cairo's experimental compiler flags.
module HairyCairo.Front.Resolve.Features
  ( Request
  , defaults
  , dependencyRequest
  , selectFeatures
  ) where

import Control.Applicative ((<|>))
import Control.Monad (forM, unless, when)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Resolve.Manifest

-- Multiple parents selecting the same local dependency enable the union
-- of their features. Disabling defaults on one edge only affects that edge.
data Request = Request Bool (Set Text)
  deriving stock (Eq)

instance Semigroup Request where
  Request a xs <> Request b ys = Request (a || b) (xs <> ys)

defaults :: Request
defaults = Request True Set.empty

featureList :: Value -> Load [Text]
featureList (Array names) = forM names $ \case
  Quoted name | not (T.null name) -> pure name
  _ -> problem "expected a nonempty feature name"
featureList _ = problem "expected an array of feature names"

dependencyRequest :: Manifest -> Manifest -> Load Request
dependencyRequest local workspace = do
  include <- case lookup ["default-features"] local <|> lookup ["default-features"] workspace of
    Nothing -> pure True
    Just (Scalar "true") -> pure True
    Just (Scalar "false") -> pure False
    _ -> problem "expected a boolean for default-features"
  let features options = maybe (pure []) featureList (lookup ["features"] options)
  selected <- (<>) <$> features local <*> features workspace
  pure (Request include (Set.fromList selected))

data Reference = Local Text | Forward Text Text

-- | Validate every declaration, including inactive features, then close
-- the selected set over local references and forward dependency requests.
selectFeatures :: Request -> Manifest -> Map Text (FilePath, Request)
               -> Load (Set Text, Map Text (FilePath, Request))
selectFeatures (Request include selected) fields dependencies = do
  let declarations = entries "features" fields
      names = Set.fromList [key | ([key], _) <- declarations]
      roots = if include && Set.member "default" names then Set.insert "default" selected else selected
      check from name = case T.splitOn "/" name of
        [key] -> do
          when (key == from) (problem ("feature depends on itself: " <> from))
          unless (Set.member key names) (problem ("unknown local feature " <> key))
          pure (Local key)
        [dep, key] | not (T.null key) -> do
          unless (Map.member dep dependencies) (problem ("unknown dependency in feature " <> name))
          pure (Forward dep key)
        _ -> problem ("malformed feature reference " <> name)
  case Set.lookupMin (roots Set.\\ names) of
    Just absent -> problem ("unknown requested feature " <> absent)
    Nothing -> pure ()
  edges <- fmap Map.fromList $ forM declarations $ \case
    ([key], values) -> (key,) <$> (featureList values >>= traverse (check key))
    _ -> problem "invalid feature declaration"
  let visit seen pending paths = case Set.minView pending of
        Nothing -> (seen, paths)
        Just (key, rest)
          | Set.member key seen -> visit seen rest paths
          | otherwise ->
              let refs = Map.findWithDefault [] key edges
                  more = Set.fromList [n | Local n <- refs]
                  forward (Forward dep name) =
                    Map.adjust (\(p, req) -> (p, req <> Request False (Set.singleton name))) dep
                  forward (Local _) = id
               in visit (Set.insert key seen) (rest <> more) (foldr forward paths refs)
  pure (visit Set.empty roots dependencies)
