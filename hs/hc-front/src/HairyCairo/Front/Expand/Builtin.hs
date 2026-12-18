-- | Compiler-provided expression macros. The reference contracts are in
-- cairo-lang-semantic/src/inline_macros and cairo-lang-starknet/src/inline_macros.
module HairyCairo.Front.Expand.Builtin (builtin) where

import Data.Bits ((.&.), (.|.), xor)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Construct
import HairyCairo.Front.Expand.Format (formatting)
import HairyCairo.Sierra.Target (CairoTarget)
import HairyCairo.Front.Parser (parseArgTokensFor, treeTokens)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Literal (decodeNumber, decodeString)
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program (UserTypeId (..))
import Numeric (showHex)

builtin :: CairoTarget -> Maybe Text -> Text -> Span -> Path Span -> TokenTree Span -> Expansion (Expr Span)
builtin version source prefix a macro tree = case pathIdents macro of
  ["array"] -> array a prefix <$> arguments DBrack
  ["get_dep_component"] -> arguments DParen >>= dependent False
  ["get_dep_component_mut"] -> arguments DParen >>= dependent True
  ["consteval_int"] -> integer a <$> (oneArgument >>= evaluate)
  ["selector"] -> oneArgument >>= \case
    EString _ word -> do
      name <- either (invalid a) Right (decodeString word)
      -- Both identifiers use Keccak-256 truncated to the low 250 bits.
      let UserTypeId value = userTypeId (T.unpack name)
      pure (ELiteral a ("0x" <> T.pack (showHex value "")))
    _ -> invalid a "selector! expects a string literal"
  [name] | name `elem` ["panic", "assert", "format", "print", "println", "write", "writeln"] ->
    arguments DParen >>= formatting source prefix a name
  names -> unsupported a ("unresolved inline macro " <> T.intercalate "::" names <> "!")
  where
    arguments expected = case tree of
      TTNode _ delim children | delim == expected -> parseArgTokensFor version (concatMap treeTokens children)
      _ -> invalid a "wrong delimiters for inline macro"
    oneArgument = arguments DParen >>= \case
      [Arg _ [] (ArgUnnamed value)] -> pure value
      _ -> invalid a "expected one unnamed argument"
    -- Converting between component states must go through the contract's
    -- HasComponent implementations. The temporary binds the caller's
    -- expression once, including for the mutable reference form.
    dependent mutable = \case
      [Arg _ mods (ArgUnnamed receiver), Arg _ [] (ArgUnnamed (EPath impl))]
        | mods == [ModRef | mutable] -> do
            let temp = prefix <> "contract"
                suffix = if mutable then "_mut" else ""
                parameter = if mutable then refArg else arg
                contract = call a ("HasComponent::get_contract" <> suffix) [parameter receiver]
                bound = local a [ModMut | mutable] temp Nothing contract
                member = Segment a (Ident a ("get_component" <> suffix)) Nothing
                getter = impl {pathSegments = pathSegments impl <> [member]}
            pure (block a [bound] (EFunctionCall a getter [parameter (variable a temp)]))
        | mutable -> invalid a "E2200: get_dep_component_mut! requires ref on its first argument"
      _ -> invalid a "E2200: expected a component state and an implementation path"

-- Arbitrary-precision signed integers. quot/rem truncate toward zero, including
-- for operands of opposite signs. Field arithmetic enters only after expansion.
evaluate :: Expr Span -> Expansion Integer
evaluate = \case
  ELiteral a word -> case decodeNumber word of
    Right (n, Nothing) -> pure n
    _ -> invalid a "consteval_int! requires unsuffixed integers"
  EParenthesized _ e -> evaluate e
  EUnary _ UMinus e -> negate <$> evaluate e
  EBinary a left op right -> do
    x <- evaluate left
    y <- evaluate right
    case op of
      BPlus -> pure (x + y)
      BMinus -> pure (x - y)
      BMul -> pure (x * y)
      BAnd -> pure (x .&. y)
      BOr -> pure (x .|. y)
      BXor -> pure (x `xor` y)
      BDiv | y /= 0 -> pure (x `quot` y)
      BMod | y /= 0 -> pure (x `rem` y)
      BDiv -> invalid a "division by zero in consteval_int!"
      BMod -> invalid a "remainder by zero in consteval_int!"
      _ -> invalid a "invalid integer operator in consteval_int!"
  e -> invalid (exprAnn e) "expected a constant integer expression"
