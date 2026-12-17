-- | The section structure of the textual Sierra format, as the independent text reader sees it.
module HairyCairo.Sierra.Sections
  ( TypeDecl (..)
  , LibfuncDecl (..)
  , FunctionDecl (..)
  , Sections (..)
  , emptySections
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
data Sections = Sections
  { sectionTypes :: [TypeDecl]
  , sectionLibfuncs :: [LibfuncDecl]
  , sectionStatements :: [String]
  , sectionFunctions :: [FunctionDecl]
  }
  deriving stock (Eq, Show)

-- | The program with no declarations.
emptySections :: Sections
emptySections = Sections [] [] [] []
