-- | The Cairo front end. Deliberately a placeholder: the roadmap certifies Sierra to CASM first,
-- then lowers upward (see @docs/spec/13-roadmap.md@). Until then Cairo is compiled by the oracle.
module HairyCairo.Front
  ( FrontError (..)
  , parseCairo
  ) where

-- | Why the front end could not produce Core.
data FrontError = NotYetImplemented
  deriving stock (Eq, Show)

-- | Parses Cairo source. Not implemented yet.
parseCairo :: String -> Either FrontError ()
parseCairo _ = Left NotYetImplemented
