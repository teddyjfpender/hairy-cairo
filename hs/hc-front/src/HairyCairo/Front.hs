-- | Independent Cairo source to Sierra pipeline. The public native entry
-- points never execute an upstream compiler, read pinned Sierra, or consult
-- corpus fixtures. The gas flag selects the metered recursive ABI.
module HairyCairo.Front
  ( FrontError (..), parseCairo, compileCairo, compileCairoWithSources, compileCairoWithEstimator, compileSource, compileCrate
  , checkCrate, compileWithCorelib, renderFrontError, unsupported
  , CairoTarget (..), defaultCairoTarget, parseCairoFor, compileSourceFor, compileCairoFor, compileCairoWithEstimatorFor
  , compileCairoRecordedFor, Reading (..), strictly, Recorded, lirDocuments, exportedFunctions
  , Pass, passNames, Costs (..), Options (..), defaultOptions
  ) where

import Data.Bifunctor (first)
import Data.Text (Text)
import HairyCairo.Front.Core qualified as Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Expand (expandWith)
import HairyCairo.Front.Lir (Recorded (..), exportedFunctions, lirDocuments)
import HairyCairo.Front.Lower (Costs (..), Options (..), Pass, defaultOptions, lowerFor, passNames)
import HairyCairo.Front.Mono (monomorphise, monomorphiseWarned)
import HairyCairo.Front.Parser (SyntaxError (..), parseCairo, parseCairoFor)
import HairyCairo.Front.Resolve (Index, collect, collectWithCorelib)
import HairyCairo.Front.Resolve.Corelib (loadCorelibWithSourcesFor)
import HairyCairo.Front.Resolve.Project (loadProjectFor, projectSources, withEdition)
import HairyCairo.Front.Sierra (generate, generateRecorded)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax.Crate (Crate (crateTarget), sourceCrate)
import HairyCairo.Sierra.Program (Program)
import HairyCairo.Sierra.Target (CairoTarget (..), defaultCairoTarget)
import System.Environment (lookupEnv)

fromSyntax :: SyntaxError -> FrontError
fromSyntax (SyntaxError code sp msg) = FrontError code sp msg

checkCrate :: Crate Span -> Either FrontError Core.Program
checkCrate = checkWith True

checkWith :: Bool -> Crate Span -> Either FrontError Core.Program
checkWith gas crate = first fromSyntax (expandWith gas crate) >>= collect >>= monomorphise

compileCrate :: Crate Span -> Bool -> Either FrontError Program
compileCrate crate gas = checkWith gas crate >>= lowerFor Nothing defaultOptions gas >>= generate

compileSource :: Text -> Bool -> Either FrontError Program
compileSource = compileSourceFor defaultCairoTarget

compileSourceFor :: CairoTarget -> Text -> Bool -> Either FrontError Program
compileSourceFor target source gas = do
  tree <- first fromSyntax (parseCairoFor target source)
  compileCrate (sourceCrate "program.cairo" source tree) {crateTarget = target} gas

compileCairo :: FilePath -> Bool -> IO (Either FrontError Program)
compileCairo = compileCairoFor defaultCairoTarget

compileCairoFor :: CairoTarget -> FilePath -> Bool -> IO (Either FrontError Program)
compileCairoFor target path gas = fmap snd <$> compileCairoWithEstimatorFor target Nothing path gas

-- | Return the actual source and manifest inputs as well as the program.
-- The CLI protects every loaded module and dependency from output collisions.
compileCairoWithSources :: FilePath -> Bool -> IO (Either FrontError ([FilePath],Program))
compileCairoWithSources = compileCairoWithEstimator Nothing

-- | When supplied, the callback returns CASM word counts in Sierra function
-- order. The pure entry points keep the general function if no estimator is set.
compileCairoWithEstimator :: Maybe (Program -> Maybe [Int]) -> FilePath -> Bool
                          -> IO (Either FrontError ([FilePath],Program))
compileCairoWithEstimator = compileCairoWithEstimatorFor defaultCairoTarget

compileCairoWithEstimatorFor :: CairoTarget -> Maybe (Program -> Maybe [Int]) -> FilePath -> Bool
                             -> IO (Either FrontError ([FilePath],Program))
compileCairoWithEstimatorFor target estimator path gas =
  fmap (\(paths,p,_,_) -> (paths,p)) <$> compileCairoRecordedFor target estimator defaultOptions strictly path gas

-- | How to read the source.
data Reading = Reading
  { allowWarnings :: Bool
  , fileEdition :: Maybe Text -- ^ for a file without a manifest
  }

-- | The defaults of the official command for a single file.
strictly :: Reading
strictly = Reading False Nothing

-- | Preserve the verified post-placement blocks and the numbering from
-- this very emission. An optional witness never re-lowers a source file.
-- The last part of the result has the warnings.
compileCairoRecordedFor :: CairoTarget -> Maybe (Program -> Maybe [Int]) -> Options -> Reading -> FilePath -> Bool
                        -> IO (Either FrontError ([FilePath],Program,Recorded,[FrontError]))
compileCairoRecordedFor target estimator options reading path gas = do
  tree <- loadProjectFor target gas path
  library <- lookupEnv "HC_CORELIB" >>= \case
    Nothing -> pure (Right Nothing)
    Just _ -> fmap Just <$> loadCorelibWithSourcesFor target gas
  pure $ do
    crate <- first fromSyntax (tree >>= maybe pure withEdition (fileEdition reading))
    core <- library
    expanded <- first fromSyntax (expandWith gas crate)
    table <- maybe collect (collectWithCorelib . snd) core expanded
    let cost estimate = either (const Nothing) estimate . generate
    (typedProgram,warnings) <- if allowWarnings reading then monomorphiseWarned table else (,[]) <$> monomorphise table
    lowered <- lowerFor (cost <$> estimator) options gas typedProgram
    (prog,layout) <- generateRecorded lowered
    pure (projectSources crate <> maybe [] fst core,prog,Recorded target gas (Core.progRoots typedProgram) lowered layout prog,warnings)

-- | Reuse a pre-indexed corelib across a batch of crates.
compileWithCorelib :: Index -> Crate Span -> Bool -> Either FrontError Program
compileWithCorelib idx crate gas = do
  expanded <- first fromSyntax (expandWith gas crate)
  collectWithCorelib idx expanded >>= monomorphise >>= lowerFor Nothing defaultOptions gas >>= generate
