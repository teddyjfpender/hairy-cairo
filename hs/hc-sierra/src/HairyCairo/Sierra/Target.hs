-- | Supported Cairo toolchains. Sierra program JSON contains no compiler
-- version, so artifacts record the target and every other version is refused.
module HairyCairo.Sierra.Target
  ( CairoTarget (..)
  , defaultCairoTarget
  , parseTarget
  , targetVersion
  , targetMarker
  ) where

-- | The compiler version also selects the Sierra libfunc vocabulary.
data CairoTarget = Cairo222
  deriving stock (Eq, Ord, Enum, Bounded, Show)

defaultCairoTarget :: CairoTarget
defaultCairoTarget = Cairo222

-- | Parse canonical versions only. Never silently select a newer patch.
parseTarget :: String -> Maybe CairoTarget
parseTarget version = lookup version [(targetVersion t, t) | t <- [minBound .. maxBound]]

targetVersion :: CairoTarget -> String
targetVersion Cairo222 = "2.22.0"

-- | Upstream identity recorded in gas metadata and v1 certificates.
targetMarker :: CairoTarget -> String
targetMarker target = "cairo-lang-" <> targetVersion target
