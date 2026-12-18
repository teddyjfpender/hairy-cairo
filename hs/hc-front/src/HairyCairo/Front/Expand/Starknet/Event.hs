-- | Expand the two Starknet Event methods into type-checked Cairo. Payload
-- types come from the parsed declaration. Their Into implementations enter
-- the same selection and ambiguity checks as ordinary source implementations.
module HairyCairo.Front.Expand.Starknet.Event
  ( derive, derivesEvent, emitter
  ) where

import Control.Monad (forM_, when)
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Construct (Expansion, invalid)
import HairyCairo.Front.Expand.Starknet.Generate (declarations)
import HairyCairo.Front.Pretty (prettyExpr)
import HairyCairo.Front.Syntax
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program (UserTypeId (..))

derivesEvent :: [Attribute a] -> Bool
derivesEvent attrs = or
  [pathIdents name == ["starknet","Event"]
    | Attribute _ key (Just args) <- attrs, pathIdents key == ["derive"]
    , Arg _ [] (ArgUnnamed (EPath name)) <- args]

marked :: Text -> [Attribute a] -> Bool
marked tag attrs = any ((== [tag]) . pathIdents . attrPath) attrs

derive :: Item Span -> Expansion [Item Span]
derive item = case item of
  ItemStruct sp attrs _ key params members | derivesEvent attrs -> do
    rejectParams sp params
    forM_ members $ \(Member site field _ _ _) -> check site field
    let name = identText key
        values = [(identText n, if marked "key" field then "keys" else "data") |
                  Member _ field _ n _ <- members]
        encode = ["core::serde::Serde::serialize(self." <> n <> ", ref " <> dst <> ");" | (n,dst) <- values]
        decode = [n <> ": core::serde::Serde::deserialize(ref " <> src <> ")?" | (n,src) <- values]
    declarations sp (methods name encode ["Option::Some(" <> name <> " { " <> T.intercalate "," decode <> " })"])
  ItemEnum sp attrs _ key params variants | derivesEvent attrs -> do
    rejectParams sp params
    forM_ variants $ \(Variant site field _ _) -> check site field
    let name = identText key
        arms = [(identText n, maybe "()" prettyExpr ty, marked "flat" field, marked "key" field)
               | Variant _ field n ty <- variants]
        prefix tag = name <> "::" <> tag
        encode = ["match self {"] <> concatMap (writer prefix) arms <> ["}"]
        -- Each flat alternative probes a private copy of both cursors.
        -- The first tagged variant consumes one selector from keys.
        decode = [flat prefix tag ty | (tag,ty,True,_) <- arms] <>
          ["let __selector__ = *keys.pop_front()?;"] <>
          [tagged prefix tag ty keyField | (tag,ty,False,keyField) <- arms] <> ["Option::None"]
        conversions = ["impl " <> name <> "IntoEvent" <> T.pack (show i)
          <> " of core::traits::Into<" <> ty <> ", " <> name <> "> { fn into(self: " <> ty <> ") -> "
          <> name <> " { " <> prefix tag <> "(self) } }" | (i,(tag,ty,_,_)) <- zip [0 :: Int ..] arms]
    declarations sp (methods name encode decode <> conversions)
  _ -> pure []
  where
    rejectParams sp params = when (isJust params) $
      invalid sp "E2200: Starknet event types cannot have generic arguments"
    check sp attrs = do
      when (marked "nested" attrs) (invalid sp "E2200: nested event fields are unsupported")
      when (marked "serde" attrs) (invalid sp "E2200: serde event fields are unsupported")

methods :: Text -> [Text] -> [Text] -> [Text]
methods name encode decode =
  [ "impl " <> name <> "IsEvent of core::starknet::event::Event<" <> name <> "> {"
  , "fn append_keys_and_data(self: @" <> name <> ", ref keys: Array<felt252>, ref data: Array<felt252>) {"
  ] <> encode <>
  [ "}"
  , "fn deserialize(ref keys: Span<felt252>, ref data: Span<felt252>) -> Option<" <> name <> "> {"
  ] <> decode <> ["} }"]

selector :: Text -> Text
selector tag = let UserTypeId value = userTypeId (T.unpack tag) in T.pack (show value)

writer :: (Text -> Text) -> (Text,Text,Bool,Bool) -> [Text]
writer prefix (tag,ty,isFlat,isKey) =
  [prefix tag <> "(payload) => {"] <>
  ["keys.append(" <> selector tag <> ");" | not isFlat] <>
  [if isKey && not isFlat then "core::serde::Serde::serialize(payload, ref keys);"
   else event ty <> "::append_keys_and_data(payload, ref keys, ref data);", "},"]

event :: Text -> Text
event ty = "core::starknet::event::Event::<" <> ty <> ">"

flat :: (Text -> Text) -> Text -> Text -> Text
flat prefix tag ty =
  "{ let mut probe_keys = keys; let mut probe_data = data; match " <> event ty <>
  "::deserialize(ref probe_keys, ref probe_data) { Option::Some(value) => { return Option::Some(" <>
  prefix tag <> "(value)); }, Option::None => {}, }; };"

tagged :: (Text -> Text) -> Text -> Text -> Bool -> Text
tagged prefix tag ty isKey =
  "if __selector__ == " <> selector tag <> " { return Option::Some(" <> prefix tag <> "(" <> readValue <> "?)); };"
  where
    readValue | isKey = "core::serde::Serde::deserialize(ref keys)"
              | otherwise = event ty <> "::deserialize(ref keys, ref data)"

emitter :: Span -> Expansion [Item Span]
emitter sp = declarations sp
  [ "impl ContractStateEventEmitter of core::starknet::event::EventEmitter<ContractState, Event> {"
  , "fn emit<S, impl IntoImp: core::traits::Into<S, Event>>(ref self: ContractState, event: S) {"
  , "let value: Event = IntoImp::into(event);"
  , "let mut keys: Array<felt252> = array![];"
  , "let mut data: Array<felt252> = array![];"
  , "core::starknet::event::Event::<Event>::append_keys_and_data(@value, ref keys, ref data);"
  , "starknet::syscalls::emit_event_syscall(keys.span(), data.span()).unwrap_syscall()"
  , "} }"
  ]
