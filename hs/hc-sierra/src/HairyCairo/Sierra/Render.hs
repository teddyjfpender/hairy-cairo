-- | Canonical Sierra text, including function-local branch labels. Format
-- reference: cairo-lang-sierra 2.19.6, src/fmt.rs.
module HairyCairo.Sierra.Render (renderProgram) where

import Data.Foldable (toList)
import Data.List (intercalate, mapAccumL)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HairyCairo.Sierra.Program

-- | Labels are numbered by destination address, independently of the order
-- of the branches that first reference them.
labelTable :: Program -> Map.Map Int String
labelTable p = Map.fromAscList (snd (mapAccumL assign ("NONE", 0 :: Int) ordered))
  where
    entries = Map.fromList [(fnEntry f, "F" <> show i) | (i, f) <- zip [0 :: Int ..] (progFunctions p)]
    ordered = Set.toAscList (Map.keysSet entries <> Set.fromList targets)
    targets = [pc | Invoke call <- toList (progStatements p), BranchInfo (ToStatement pc) _ <- invBranches call]
    assign (prefix, n) pc = case Map.lookup pc entries of
      Just label -> ((label, 0), (pc, label))
      Nothing -> ((prefix, n + 1), (pc, prefix <> "_B" <> show n))

-- | Print a complete program, ending each record with a newline.
renderProgram :: Program -> String
renderProgram p =
  unlines $
    map typeDecl (progTypes p) <> [""]
      <> map libDecl (progLibfuncs p) <> [""]
      <> concat (zipWith stmt [0 ..] (toList (progStatements p))) <> [""]
      <> map function (progFunctions p)
  where
    ns = progNames p
    labels = labelTable p
    name table ident n = Map.findWithDefault ("[" <> show n <> "]") ident table
    ty t@(TypeId n) = name (namesTypes ns) t n
    lf l@(LibfuncId n) = name (namesLibfuncs ns) l n
    fun f@(FunctionId n) = name (namesFunctions ns) f n
    var v@(VarId n) = name (namesVars ns) v n
    list f = intercalate ", " . map f
    arg = \case
      ArgType t -> ty t
      ArgValue v -> show v
      ArgUserType u@(UserTypeId n) -> "ut@" <> name (namesUserTypes ns) u n
      ArgLibfunc l -> "lib@" <> lf l
      ArgUserFunc f -> "user@" <> fun f
    long (LongId g []) = g
    long (LongId g as) = g <> "<" <> list arg as <> ">"
    bool b = if b then "true" else "false"
    info (TypeInfo s d u z) = " [storable: " <> bool s <> ", drop: " <> bool d
      <> ", dup: " <> bool u <> ", zero_sized: " <> bool z <> "]"
    typeDecl (TypeDecl t l i) = "type " <> ty t <> " = " <> long l <> maybe "" info i <> ";"
    libDecl (LibfuncDecl l d) = "libfunc " <> lf l <> " = " <> long d <> ";"
    stmt pc s = maybe [] (\label -> [label <> ":"]) (Map.lookup pc labels) <> [statement s <> ";"]
    statement = \case
      Return xs -> "return(" <> list var xs <> ")"
      Invoke (Invocation l xs bs) -> lf l <> "(" <> list var xs <> ")" <> branches bs
    branches [BranchInfo Fallthrough vs] = " -> (" <> list var vs <> ")"
    branches bs = " { " <> concatMap branch bs <> "}"
    branch (BranchInfo dest vs) = target dest <> "(" <> list var vs <> ") "
    target Fallthrough = "fallthrough"
    target (ToStatement pc) = labels Map.! pc
    param (v, t) = var v <> ": " <> ty t
    function f = fun (fnId f) <> "@" <> (labels Map.! fnEntry f) <> "(" <> list param (fnParams f)
      <> ") -> (" <> list ty (fnRetTypes f) <> ");"
