{-# LANGUAGE TemplateHaskell #-}

-- | Includes a repository file at compile time.
module HairyCairo.Sierra.Embed
  ( embedText
  ) where

import Language.Haskell.TH (Exp, Q, litE, runIO, stringL)
import Language.Haskell.TH.Syntax (addDependentFile)

-- | The contents of an ASCII file, by its path from the package directory.
embedText :: FilePath -> Q Exp
embedText path = do
  addDependentFile path
  runIO (readFile path) >>= litE . stringL
