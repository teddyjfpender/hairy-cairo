-- | The Debug implementations. The ones of the corelib types are Cairo source, and so is the one that
-- @derive(Debug)@ stands for. Both go through the ordinary trait search, so a member can
-- have an implementation that the user wrote.
module HairyCairo.Front.DeriveDebug (formatImpls, derivedDebug) where

import Data.Char (ord)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Parser (SyntaxError, parseCairo)
import HairyCairo.Front.Syntax

heading :: Text -> Text -> Text
heading params ty = "impl NAME" <> params <> " of core::fmt::Debug<" <> ty <> "> {\n    fn fmt(self: @" <> ty
  <> ", ref f: core::fmt::Formatter) -> core::result::Result<(), core::fmt::Error> {\n"

implementation :: Text -> Text -> Text -> [Text] -> Text
implementation name params ty body = T.unlines
  (T.replace "NAME" name (heading params ty) : map ("        " <>) body <> ["    }", "}"])

-- | Append a text. A word has 31 bytes at most.
put :: Text -> Text
put text = T.unwords
  [ "core::native::append_word(ref f.buffer, " <> decimal (T.foldl' (\n c -> 256 * n + ord' c) 0 part) <> ", "
      <> decimal (toInteger (T.length part)) <> ");"
  | part <- T.chunksOf 31 text ]
  where ord' = toInteger . ord

decimal :: Integer -> Text
decimal = T.pack . show

debug :: Text -> Text
debug value = "core::fmt::Debug::fmt(" <> value <> ", ref f)?;"

done :: Text
done = "core::result::Result::Ok(())"

-- | Debug and Display for the types of the corelib that are made of other types. The
-- texts are the ones that the corelib prints.
formatImpls :: Text
formatImpls = T.concat $
  [ display "DisplaySnapshot" "@T" ["core::fmt::Display::fmt(*self, ref f)"]
  , one "DebugSnapshot" "@T" [put "@", "core::fmt::Debug::fmt(*self, ref f)"]
  , one "DebugArray" "Array<T>" ["let view = self.span();", "core::fmt::Debug::fmt(@view, ref f)"]
  , one "DebugSpan" "Span<T>"
      [put "[", "core::native::debug_items(*self, ref f)?;", put "]", done]
  , one "DebugNonZero" "NonZero<T>" ["let value: T = (*self).into();", "core::fmt::Debug::fmt(@value, ref f)"]
  , display "DisplayNonZero" "NonZero<T>" ["let value: T = (*self).into();", "core::fmt::Display::fmt(@value, ref f)"]
  , one "DebugBox" "Box<T>" [put "&", "core::fmt::Debug::fmt(self.as_snapshot().unbox(), ref f)"]
  , one "DebugRange" "core::ops::Range<T>" [debug "@self.start", put "..", debug "@self.end", done]
  , one "DebugRangeInclusive" "core::ops::RangeInclusive<T>" [debug "@self.start", put "..=", debug "@self.end", done]
  , variants "DebugOption" "<T, +core::fmt::Debug<T>>" "Option<T>" "Option" ["Some", "None"]
  , variants "DebugResult" "<T, E, +core::fmt::Debug<T>, +core::fmt::Debug<E>>" "Result<T, E>" "Result" ["Ok", "Err"]
  , T.unlines
      [ "fn debug_fixed_array<T, +core::fmt::Debug<T>>(items: Span<T>, ref f: Formatter) -> Result<(), Error> {"
      , "    core::fmt::Debug::fmt(@items, ref f)"
      , "}"
      , "fn debug_items<T, +core::fmt::Debug<T>>(mut items: Span<T>, ref f: Formatter) -> Result<(), Error> {"
      , "    let Some(first) = items.pop_front() else { return Ok(()); };"
      , "    core::fmt::Debug::fmt(first, ref f)?;"
      , "    while let Some(item) = items.pop_front() {"
      , "        " <> put ", "
      , "        if core::fmt::Debug::fmt(item, ref f).is_err() { return Err(Error {}); }"
      , "    }"
      , "    Ok(())"
      , "}"
      ]
  ] <> map tuple [0 .. 12]
  where
    -- Copy and Drop are for the value of a NonZero.
    one name ty = implementation name ("<T, +core::fmt::Debug<T>" <> (if ty == "NonZero<T>" then ", +Copy<T>, +Drop<T>>" else ">")) ty
    display name ty = T.replace "::Debug" "::Display" . one name ty
    tuple n =
      let names prefix = [prefix <> decimal i | i <- [1 .. n]]
          commas = T.intercalate ", "
          list xs = "(" <> commas xs <> (if n == 1 then ",)" else ")")
          params = commas (names "T" <> ["+core::fmt::Debug<" <> t <> ">" | t <- names "T"])
          members = [debug x <> (if i < n then " " <> put ", " else "") | (i, x) <- zip [1 ..] (names "x")]
      in implementation ("DebugTuple" <> decimal n) (if n == 0 then "" else "<" <> params <> ">") (list (names "T"))
           (["let " <> list (names "x") <> " = self;" | n > 0] <> [put "("] <> members
             <> [put (if n == 1 then ",)" else ")"), done])

variants :: Text -> Text -> Text -> Text -> [Text] -> Text
variants name params ty family cases = implementation name params ty
  (["match self {"]
    <> ["    " <> family <> "::" <> c <> "(x) => { " <> T.unwords [put (family <> "::" <> c <> "("), debug "x", put ")", done] <> " }," | c <- cases]
    <> ["}"])

-- | The implementation that @derive(Debug)@ adds next to a struct or an enum. All of it has the
-- place of the declaration.
derivedDebug :: Item Span -> Maybe (Either SyntaxError (Item Span))
derivedDebug item = case item of
  ItemStruct sp _ _ name params members ->
    let fields = [identText i | Member _ _ _ i _ <- members]
        local i = "field_" <> decimal i
        body = ["let " <> identText name <> " { " <> T.intercalate ", " [f <> ": " <> local i | (i, f) <- zip [1 ..] fields] <> " } = self;" | not (null fields)]
          <> [put (identText name <> " {")]
          <> [put (" " <> f <> ": ") <> " " <> debug (local i) <> (if i < toInteger (length fields) then " " <> put "," else "") | (i, f) <- zip [1 ..] fields]
          <> [put " }", done]
    in Just (install sp name params [t | Member _ _ _ _ t <- members] (implementation "Derived" "" "Self" body))
  ItemEnum sp _ _ name params members ->
    Just (install sp name params [t | Variant _ _ _ (Just t) <- members]
      (variants "Derived" "" "Self" (identText name) [identText i | Variant _ _ i _ <- members]))
  _ -> Nothing
  where
    install sp name params types text = do
      SyntaxFile _ parsed <- parseCairo text
      pure $ case map (sp <$) parsed of
        [ItemImpl _ attrs _ _ _ _ body] ->
          let at n = Ident sp n
              segment n = Segment sp (at n) Nothing
              own = EPath (Path sp False [Segment sp name (GenericArgs False . map (GenericArgUnnamed sp) <$> arguments)])
              names = [EPath (Path sp False [Segment sp i Nothing]) | Just i <- maybe [] (map parameter) params]
              arguments = if null names then Nothing else Just names
              debugOf t = Path sp False [segment "core", segment "fmt",
                Segment sp (at "Debug") (Just (GenericArgs False [GenericArgUnnamed sp t]))]
              bounds = [GPImplAnonymous sp (debugOf t) Nothing | not (null names), t <- types]
          in ItemImpl sp attrs VisDefault (at (identText name <> "Debug")) ((<> bounds) <$> params) (debugOf own)
               (map (receiver own) <$> body)
        _ -> item
    parameter = \case
      GPType _ i -> Just i
      GPConst _ i _ -> Just i
      _ -> Nothing
    receiver own = \case
      ItemFunction a attrs vis fn block | Param at mods i _ : rest <- fnParams fn ->
        ItemFunction a attrs vis fn {fnParams = Param at mods i (Just (EUnary at UAt own)) : rest} block
      other -> other
