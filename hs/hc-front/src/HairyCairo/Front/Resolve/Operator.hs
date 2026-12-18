-- | Standard operator interfaces. The corelib index supplies their source
-- declarations when available. These compact signatures keep standalone
-- compilation subject to the same argument, reference and return checks.
module HairyCairo.Front.Resolve.Operator
  ( Op (..), Kind (..)
  , unary, binary, assignment, indexing, named
  , canonical, owner, interface, standard, byName, legacy, legacyMethod
  ) where

import Data.List (find)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (QualName (..))
import HairyCairo.Front.Syntax
import HairyCairo.Front.Types (lastName, unknownSpan)

data Kind = Unary | Arithmetic | Equality | Ordering | Assignment | IndexView | IndexMut
  deriving stock (Eq, Show)

data Op = Op
  { kind :: Kind
  , trait :: Text
  , method :: Text
  , intrinsic :: Text
  }
  deriving stock (Eq, Show)

unaryOps :: [(UnaryOp, Op)]
unaryOps =
  [ (UMinus, Op Unary "Neg" "neg" "neg")
  , (UNot, Op Unary "Not" "not" "not")
  , (UBitNot, Op Unary "BitNot" "bitnot" "bit_not")
  ]

binaryOps :: [(BinaryOp, Op)]
binaryOps =
  [ (BPlus, Op Arithmetic "Add" "add" "add")
  , (BMinus, Op Arithmetic "Sub" "sub" "sub")
  , (BMul, Op Arithmetic "Mul" "mul" "mul")
  , (BDiv, Op Arithmetic "Div" "div" "div")
  , (BMod, Op Arithmetic "Rem" "rem" "mod")
  , (BAnd, Op Arithmetic "BitAnd" "bitand" "and")
  , (BOr, Op Arithmetic "BitOr" "bitor" "or")
  , (BXor, Op Arithmetic "BitXor" "bitxor" "xor")
  , (BEqEq, Op Equality "PartialEq" "eq" "eq")
  , (BNeq, Op Equality "PartialEq" "ne" "ne")
  , (BLT, Op Ordering "PartialOrd" "lt" "lt")
  , (BGE, Op Ordering "PartialOrd" "ge" "ge")
  , (BGT, Op Ordering "PartialOrd" "gt" "gt")
  , (BLE, Op Ordering "PartialOrd" "le" "le")
  ]

assignmentOps :: [(BinaryOp, Op)]
assignmentOps =
  [ (BPlusEq, Op Assignment "AddAssign" "add_assign" "add")
  , (BMinusEq, Op Assignment "SubAssign" "sub_assign" "sub")
  , (BMulEq, Op Assignment "MulAssign" "mul_assign" "mul")
  , (BDivEq, Op Assignment "DivAssign" "div_assign" "div")
  , (BModEq, Op Assignment "RemAssign" "rem_assign" "mod")
  ]

indexing :: [Op]
indexing = [Op IndexView "IndexView" "index" "at", Op IndexMut "Index" "index" "at"]

unary :: UnaryOp -> Maybe Op
unary = (`lookup` unaryOps)

binary, assignment :: BinaryOp -> Maybe Op
binary = (`lookup` binaryOps)
assignment = (`lookup` assignmentOps)

operators :: [Op]
operators = map snd unaryOps <> map snd binaryOps <> map snd assignmentOps <> indexing

owner :: Op -> QualName
owner op = QualName (library <> [trait op])
  where
    library = case kind op of
      Assignment -> ["core", "ops", "arith"]
      IndexView -> ["core", "ops", "index"]
      IndexMut -> ["core", "ops", "index"]
      _ -> ["core", "traits"]

-- A local declaration named Add has a package-qualified name. It must
-- never satisfy the language operator merely by sharing its spelling.
canonical :: QualName -> QualName
canonical q@(QualName names) = case find ((== lastName q) . trait) operators of
  Nothing -> q
  Just op
    | names == [trait op], trait op `elem` prelude -> owner op
    | names == ["core", trait op], simple -> owner op
    | names == ["core", "ops", trait op], not simple -> owner op
    | otherwise -> q
    where
      simple = kind op `notElem` [Assignment, IndexMut, IndexView]
      prelude = ["Add", "Sub", "Mul", "Div", "Rem", "Neg", "Not", "PartialEq", "PartialOrd"]

standard :: QualName -> Bool
standard q = any ((== canonical q) . owner) operators

byName :: Text -> Maybe QualName
byName n = owner <$> find ((== n) . trait) operators

named :: QualName -> Maybe Op
named q@(QualName names) = find matches operators
  where
    parent = canonical (QualName (reverse (drop 1 (reverse names))))
    matches op = parent == owner op && method op == lastName q

-- The historical traits are still accepted behind feature gates. Keep
-- their declarations intact so explicit old calls and impl aliases keep
-- working. The witness solver applies the compatibility impls for syntax.
legacy :: QualName -> Maybe (Text, Op)
legacy (QualName ["core", "traits", name]) = previous name
legacy (QualName ["core", name]) = previous name
legacy _ = Nothing

previous :: Text -> Maybe (Text, Op)
previous name
  | Just op <- find ((== name) . trait) indexing = Just ("deprecated-index-traits", op)
  | Just base <- T.stripSuffix "Eq" name
  , Just op <- find ((== base <> "Assign") . trait) (map snd assignmentOps) =
      Just ("deprecated-op-assign-traits", op)
  | otherwise = Nothing

legacyMethod :: Op -> Text
legacyMethod op = case T.stripSuffix "_assign" (method op) of
  Just base -> base <> "_eq"
  Nothing -> method op

interface :: QualName -> Maybe (Item Span)
interface q = case selected of
  [] -> Nothing
  ops@(op : _) -> Just (ItemTrait sp [] VisPub (ident (lastName q))
    (Just (map (GPType sp . ident) (params op))) (Just (members op <> map signature ops)))
  where
    (old, selected) = case legacy q of
      Just (_, op) -> (True, [op])
      _ -> (False, filter ((== canonical q) . owner) operators)
    sp = unknownSpan
    ident = Ident sp
    path names = Path sp False [Segment sp (ident n) Nothing | n <- names]
    ty n = EPath (path [n])
    snap = EUnary sp UAt
    param mods n t = Param sp mods (ident n) (Just t)
    val = param []
    ref = param [ModRef]
    params op | old = if kind op == Assignment then ["T"] else ["C","I","V"]
    params op = case kind op of
      Assignment -> ["Lhs","Rhs"]
      IndexView -> ["C","I"]
      IndexMut -> ["C","I"]
      _ -> ["T"]
    members op = [TraitType sp [] (ident "Target") Nothing | not old, kind op `elem` [IndexView, IndexMut]]
    signature op =
      let t = ty "T"
          pair a = [val "lhs" a, val "rhs" a]
          boolean = Just (ty "bool")
          target = Just (if old then ty "V" else EPath (path ["Self","Target"]))
          (args, ret) = case kind op of
            Unary -> ([val "a" t], Just t)
            Arithmetic -> (pair t, Just t)
            Equality -> (pair (snap t), boolean)
            Ordering -> (pair t, boolean)
            Assignment | old -> ([ref "self" t, val "other" t], Nothing)
            Assignment -> ([ref "self" (ty "Lhs"), val "rhs" (ty "Rhs")], Nothing)
            IndexView -> ([val "self" (snap (ty "C")), val "index" (ty "I")], target)
            IndexMut -> ([ref "self" (ty "C"), val "index" (ty "I")], target)
          name = if old then legacyMethod op else method op
          header = FunctionDecl sp False (ident name) Nothing args ret Nothing False
       in TraitFunction sp [] header (defaultBody (method op))

    -- Delegating through Self preserves overrides, notably an implementation
    -- that supplies ge and inherits le. The caller evaluates operands first.
    defaultBody name =
      let call target args = EFunctionCall sp (path ["Self", target])
            [Arg sp [] (ArgUnnamed (ty x)) | x <- args]
          body e = Just (Block sp [SExpr sp [] e False])
          invert target = EUnary sp UNot (call target ["lhs", "rhs"])
      in case name of
        "ne" -> body (invert "eq")
        "ge" -> body (invert "lt")
        "gt" -> body (call "lt" ["rhs", "lhs"])
        "le" -> body (call "ge" ["rhs", "lhs"])
        _ -> Nothing
