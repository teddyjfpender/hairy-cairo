-- | Export the exact configured, macro-expanded index used by the native
-- compiler. An index entry alone says nothing about lowering its body.
module Surface (printSurface) where

import Data.Aeson (Value, encode, object, (.=))
import Data.ByteString.Lazy qualified as LBS
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (QualName (..))
import HairyCairo.Front.Diagnostic (renderFrontError)
import HairyCairo.Front.Pretty (prettyItem)
import HairyCairo.Front.Resolve (Definition (..), Index (..), itemScope, resolve, traitItemName)
import HairyCairo.Front.Resolve.Corelib (loadCorelibFor)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Types (lastName, nameText)
import HairyCairo.Sierra.Target (CairoTarget, targetVersion)
import System.Exit (die)

printSurface :: CairoTarget -> Bool -> IO ()
printSurface target metered = do
  table <- loadCorelibFor target metered >>= either (die . renderFrontError) pure
  LBS.putStr (encode (object
    [ "target" .= targetVersion (indexTarget table)
    , "metered" .= metered
    , "definitions" .= concatMap (declarations table) (Map.toAscList (items table))
    , "imports" .= exports table
    ]) <> "\n")

-- Remove implementation statements before rendering. Preserve generic
-- parameters, witnesses, parameter modifiers, return types and attributes.
header :: Item Span -> Item Span
header = \case
  ItemFunction a attrs v fn (Block s _) -> ItemFunction a attrs v fn (Block s [])
  ItemModule a attrs v n _ -> ItemModule a attrs v n Nothing
  ItemImpl a attrs v n ps p _ -> ItemImpl a attrs v n ps p Nothing
  ItemTrait a attrs v n ps _ -> ItemTrait a attrs v n ps Nothing
  other -> other

kind :: Bool -> Item Span -> Text
kind member = \case
  ItemFunction {} -> if member then "impl-method" else "function"
  ItemConst {} -> if member then "impl-constant" else "constant"
  ItemTypeAlias {} -> if member then "impl-type" else "type-alias"
  ItemImplAlias {} -> if member then "impl-associated-impl" else "impl-alias"
  ItemImpl {} -> "impl"
  ItemTrait {} -> "trait"
  ItemModule {} -> "module"
  ItemExternType {} -> "extern-type"
  ItemExternFunction {} -> "extern-function"
  ItemStruct {} -> "struct"
  ItemEnum {} -> "enum"
  ItemMacroDeclaration {} -> "macro"
  ItemUse {} -> "use"
  ItemInlineMacro {} -> "inline-macro"

row :: Text -> Text -> Visibility -> Text -> Maybe Text -> Value
row path tag vis signature destination = object
  [ "path" .= path
  , "kind" .= tag
  , "public" .= (vis == VisPub)
  , "signature" .= signature
  , "target" .= destination
  ]

-- Use actual lexical scope and imports. Keep unresolved targets as null;
-- the inventory must not infer impl identity from an unqualified trait name.
destinationOf :: Index -> [Text] -> Span -> [Text] -> Maybe Text
destinationOf table scope sp ns = case resolve table scope sp ns of
  Right q | Map.member q (items table) -> Just (nameText q)
  -- Enum constructors and associated items resolve through their owner.
  -- They are not top-level index entries (e.g. prelude::Some).
  Right q | Just owner <- Map.lookup (QualName (itemScope q)) (items table)
          , nested (lastName q) (defItem owner) -> Just (nameText q)
  _ -> Nothing
  where
    nested name (ItemEnum _ _ _ _ _ vs) =
      any (\(Variant _ _ n _) -> name == identText n) vs
    nested name (ItemTrait _ _ _ _ _ (Just entries)) = any ((== name) . traitItemName) entries
    nested _ _ = False

declarations :: Index -> (QualName, Definition) -> [Value]
declarations table (q, Definition scope def vis) =
  row path (kind (itemScope q /= scope) def) vis (prettyItem (header def)) destination : members
  where
    path = nameText q
    destination = case def of
      ItemImpl _ _ _ _ _ p _ -> target p
      ItemImplAlias _ _ _ _ _ p -> target p
      _ -> Nothing
    target p = destinationOf table scope (pathAnn p) (pathIdents p)
    -- Impl methods are already in Index.items. Trait members are nested
    -- inside a trait node, including generated traits and default methods.
    members = case def of
      ItemEnum a attrs v n ps variants ->
        [ row (path <> "::" <> identText name) "variant" VisPub
            (prettyItem (ItemEnum a attrs v n ps [entry])) Nothing
        | entry@(Variant _ _ name _) <- variants ]
      ItemTrait a attrs v n ps (Just entries) ->
        [ row (path <> "::" <> traitItemName entry) tag VisPub
            (prettyItem (ItemTrait a attrs v n ps (Just [decl]))) Nothing
        | entry <- entries, let (tag,decl) = traitHeader entry ]
      _ -> []

traitHeader :: TraitItem Span -> (Text, TraitItem Span)
traitHeader entry = case entry of
  TraitFunction a attrs fn body ->
    ("trait-method", TraitFunction a attrs fn (fmap (\(Block s _) -> Block s []) body))
  TraitType {} -> ("associated-type",entry)
  TraitConst {} -> ("associated-constant",entry)
  TraitImpl {} -> ("associated-impl",entry)

exports :: Index -> [Value]
exports table =
  [ row (nameText q) "reexport" vis (T.intercalate "::" ns) (destinationOf table (itemScope q) sp ns)
  | (q,(sp,vis)) <- Map.toAscList (importSites table), vis == VisPub
  , Just ns <- [Map.lookup q (aliases table)]
  ] ++
  [ row (nameText (QualName scope) <> "::*") "glob" vis (T.intercalate "::" ns)
      (destinationOf table scope sp ns)
  | ((scope,ns),(sp,vis)) <- Map.toAscList (wildcardSites table), vis == VisPub
  ]
