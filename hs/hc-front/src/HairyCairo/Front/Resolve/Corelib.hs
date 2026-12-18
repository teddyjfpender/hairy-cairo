-- | Load the pinned standard-library declaration index once for a batch of
-- compilations. This reads Cairo source, with no upstream compiler dependency.
module HairyCairo.Front.Resolve.Corelib
  ( loadCorelib
  , loadCorelibAt
  , corelibPath
  ) where

import Data.Bifunctor (first)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Expand.Attributes (configure, enabled)
import HairyCairo.Front.Parser (SyntaxError (..))
import HairyCairo.Front.Resolve (Index, collectLibrary)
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
loadCorelibAt metered path = do
  source <- loadCrateWith (either (const True) id . enabled metered) path
  pure $ do
    crate <- first diagnostic (source >>= configure metered)
    collectLibrary crate {cratePackage = Just (Package "core" "2025_12" True)}
  where
    diagnostic (SyntaxError code location message) = FrontError code location message
