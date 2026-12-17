-- | What a run consumed. Field names match the JSON emitted by @rs/hc-core@.
module HairyCairo.Core.Resources
  ( ResourceReport (..)
  , emptyReport
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

-- | Resources of one run of one entry point.
data ResourceReport = ResourceReport
  { steps :: !Integer
  -- ^ VM steps, excluding the runner's entry header and footer.
  , memoryHoles :: !Integer
  -- ^ Memory cells allocated but never written.
  , builtins :: !(Map String Integer)
  -- ^ Builtin instances by builtin name.
  , bytecodeLen :: !Integer
  -- ^ Program length in felt252 words.
  }
  deriving stock (Eq, Show)

-- | A report of an empty run.
emptyReport :: ResourceReport
emptyReport = ResourceReport 0 0 Map.empty 0
