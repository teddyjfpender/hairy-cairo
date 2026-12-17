-- | The section structure of a Sierra program (spec: @spec/HairyCairoSpec/Sierra/Program.lean@).
module HairyCairo.Sierra.Program
  ( TypeDecl (..)
  , LibfuncDecl (..)
  , FunctionDecl (..)
  , Program (..)
  , emptyProgram
  ) where

-- | @type <id> = <long id>;@
data TypeDecl = TypeDecl
  { typeId :: !String
  , typeLongId :: !String
  }
  deriving stock (Eq, Show)

-- | @libfunc <id> = <generic id><args>;@
data LibfuncDecl = LibfuncDecl
  { libfuncId :: !String
  , genericLibfuncId :: !String
  -- ^ The key into @libfuncs/<generic id>/@.
  }
  deriving stock (Eq, Show)

-- | @<id>\@<entry>(<params>) -> (<rets>);@
data FunctionDecl = FunctionDecl
  { functionId :: !String
  , functionEntry :: !Int
  }
  deriving stock (Eq, Show)

-- | A Sierra program split into sections; statements kept verbatim for now.
data Program = Program
  { programTypes :: [TypeDecl]
  , programLibfuncs :: [LibfuncDecl]
  , programStatements :: [String]
  , programFunctions :: [FunctionDecl]
  }
  deriving stock (Eq, Show)

-- | The program with no declarations.
emptyProgram :: Program
emptyProgram = Program [] [] [] []
