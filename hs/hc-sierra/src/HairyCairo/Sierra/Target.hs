-- | Supported Cairo toolchains. Sierra program JSON contains no compiler
-- version, so callers must retain an explicit target even for programs whose
-- declarations are valid under both versions.
module HairyCairo.Sierra.Target
  ( CairoTarget (..)
  , defaultCairoTarget
  , parseTarget
  , targetVersion
  , targetMarker
  ) where

-- | The compiler version also selects the Sierra libfunc vocabulary.
data CairoTarget = Cairo219 | Cairo222
  deriving stock (Eq, Ord, Enum, Bounded, Show)

defaultCairoTarget :: CairoTarget
defaultCairoTarget = Cairo219

-- | Parse canonical versions only. Never silently select a newer patch.
parseTarget :: String -> Maybe CairoTarget
parseTarget version = lookup version [(targetVersion t, t) | t <- [minBound .. maxBound]]

targetVersion :: CairoTarget -> String
targetVersion Cairo219 = "2.19.6"
targetVersion Cairo222 = "2.22.0"

-- | Upstream identity recorded in gas metadata and v1 certificates.
targetMarker :: CairoTarget -> String
targetMarker target = "cairo-lang-" <> targetVersion target
