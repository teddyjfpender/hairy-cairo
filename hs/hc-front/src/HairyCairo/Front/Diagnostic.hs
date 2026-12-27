-- | Frontend diagnostics. Id 0 in an implemented phase denotes a construct
-- outside that phase's subset. Other errors report invalid source or an
-- internal consistency failure and must not count as successful refusals.
module HairyCairo.Front.Diagnostic
  ( FrontError (..), renderFrontError, unsupported, warning, semError, lowError, outside
  ) where

import Control.Monad.Except (MonadError, throwError)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Syntax (Span (..))

data FrontError = FrontError Text Span Text
  deriving stock (Eq, Show)

renderFrontError :: FrontError -> String
renderFrontError (FrontError code (Span s e) msg) =
  T.unpack code <> " (bytes " <> show s <> "-" <> show e <> "): " <> T.unpack msg

unsupported :: FrontError -> Bool
unsupported (FrontError code _ _) = code `elem` ["FE-SEM-0", "FE-LOW-0"]

-- | The official compiler accepts a program with warnings on request, and
-- Scarb does so by default. The strict entry points refuse it.
warning :: Span -> Text -> FrontError
warning = FrontError "FE-SEM-1"

semError, lowError, outside :: MonadError FrontError m => Span -> Text -> m a
semError sp = throwError . FrontError "FE-SEM-1" sp
lowError sp = throwError . FrontError "FE-LOW-1" sp
outside sp = throwError . FrontError "FE-SEM-0" sp
