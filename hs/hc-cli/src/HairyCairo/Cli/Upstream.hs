-- | Explicit upstream front end for projects outside the native subset.
-- Only Sierra crosses the process boundary. The backend remains independent.
module HairyCairo.Cli.Upstream (compileUpstream) where

import Control.Exception (IOException, displayException, try)
import qualified Data.ByteString as BS
import qualified Data.Text as Text
import qualified Data.Text.Encoding as Text
import System.Directory (findExecutable, makeAbsolute)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)

findOracle :: IO FilePath
findOracle = lookupEnv "HC_ORACLE" >>= \case
  Just exe -> pure exe
  Nothing -> findExecutable "hc-oracle" >>= \case
    Just exe -> pure exe
    Nothing -> pure "rs/target/release/hc-oracle"

-- | Compile one file or a cairo_project.toml directory. An explicit source
-- argument following -- is data even if the path begins with a hyphen.
compileUpstream :: FilePath -> Bool -> IO (Either String BS.ByteString)
compileUpstream path gas = do
  result <- try invoke
  pure $ case result of
    Left (e :: IOException) -> Left ("cannot run hc-oracle (set HC_ORACLE): " <> displayException e)
    Right r -> r
  where
    invoke = do
      exe <- findOracle
      source <- makeAbsolute path
      (status, version, err) <- readProcessWithExitCode exe ["version"] ""
      case status of
        ExitFailure _ -> pure (Left ("hc-oracle version failed: " <> err))
        ExitSuccess | lines version /= ["cairo-lang 2.19.6"] ->
          pure (Left ("expected cairo-lang 2.19.6 from hc-oracle, got " <> take 100 version))
        ExitSuccess -> do
          let args = ["compile", "-o", "-"] <> ["--no-gas" | not gas] <> ["--", source]
          (code, out, diag) <- readProcessWithExitCode exe args ""
          pure $ case code of
            ExitSuccess -> Right (Text.encodeUtf8 (Text.pack out))
            ExitFailure _ -> Left ("upstream compilation failed: " <> diag)
