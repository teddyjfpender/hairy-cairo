-- | Load the pinned standard-library declaration index once for a batch of
-- compilations. This reads Cairo source, with no upstream compiler dependency.
module HairyCairo.Front.Resolve.Corelib
  ( loadCorelib
  , loadCorelibAt
  , loadCorelibWithSources
  , corelibPath
  ) where

import Data.Bifunctor (first)
import Data.Set qualified as Set
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Expand.Attributes (enabled)
import HairyCairo.Front.Expand.Macros (prepare)
import HairyCairo.Front.Parser (SyntaxError (..))
import HairyCairo.Front.Resolve (Index, collectLibrary)
import HairyCairo.Front.Resolve.Project (projectSources)
import HairyCairo.Front.Syntax.Crate
import System.Directory (getHomeDirectory)
import System.Environment (lookupEnv)
import System.FilePath ((</>))

-- | Same convention as tools/fetch_corelib.py and the pinned Rust oracle.
corelibPath :: IO FilePath
corelibPath = lookupEnv "HC_CORELIB" >>= \case
  Just path -> pure path
  Nothing -> do
    home <- getHomeDirectory
    pure (home </> ".cache" </> "hairy-cairo" </> "cairo-2.19.6" </> "corelib" </> "src")

loadCorelib :: Bool -> IO (Either FrontError Index)
loadCorelib metered = corelibPath >>= loadCorelibAt metered

loadCorelibAt :: Bool -> FilePath -> IO (Either FrontError Index)
loadCorelibAt metered path = fmap (fmap snd) (loadIndexed metered path)

-- | Keep all input paths with the declaration index. In particular, a CLI
-- should not overwrite a loaded core module with its output.
loadCorelibWithSources :: Bool -> IO (Either FrontError ([FilePath], Index))
loadCorelibWithSources metered = corelibPath >>= loadIndexed metered

loadIndexed :: Bool -> FilePath -> IO (Either FrontError ([FilePath], Index))
loadIndexed metered path = do
  source <- loadCrateWith (either (const True) id . enabled metered) path
  pure $ do
    crate <- first diagnostic source
    -- Features declared in the pinned corelib's project manifest. Expand
    -- item macros (notably the numeric impl family) before collecting names.
    let features = Set.fromList ["associated_item_constraints", "coupons", "negative_impls", "user_defined_inline_macros"]
        library = crate {cratePackage = Just (Package "core" "2025_12" True), crateFeatures = features}
    (_, prepared) <- first diagnostic (prepare metered library)
    (projectSources crate,) <$> collectLibrary prepared
  where
    diagnostic (SyntaxError code location message) = FrontError code location message
