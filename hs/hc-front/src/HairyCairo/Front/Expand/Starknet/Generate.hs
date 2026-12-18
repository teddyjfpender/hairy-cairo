-- | Declarations needed for name and member resolution. A contract state
-- carries handles to its component states. Access to ordinary storage and
-- emitting the nested event still require Starknet's external effects.
module HairyCairo.Front.Expand.Starknet.Generate
  ( state, binding, interface
  ) where

import Control.Monad (forM, unless)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Construct (Expansion, invalid, path, variable)
import HairyCairo.Front.Parser (parseCairo)
import HairyCairo.Front.Syntax

-- Names substituted into these templates have already been parsed as
-- identifiers or module paths. Diagnostics belong to the originating item,
-- not to the byte offsets in a newly constructed string.
declarations :: Span -> [Text] -> Expansion [Item Span]
declarations sp source = case parseCairo (T.unlines source) of
  Left _ -> invalid sp "cannot construct Starknet state declarations"
  Right syntax -> pure (map (sp <$) (fileItems syntax))

state :: Span -> Bool -> Bool -> [(Text,[Text])] -> Expansion [Item Span]
state sp isContract emptyEvent slots = declarations sp $
  ["#[event] #[derive(Drop, starknet::Event)] pub enum Event {}" | emptyEvent] <>
  if isContract then contractState else componentState
  where
    member field parts suffix = "pub " <> field <> ": " <> T.intercalate "::" (parts <> [suffix])
    new field parts = field <> ": " <> T.intercalate "::" (parts <> ["unsafe_new_component_state::<ContractState>()"])
    contractState =
      [ "#[derive(Drop)] pub struct ContractState {"
      , T.intercalate "," [member n p "ComponentState<ContractState>" | (n,p) <- slots]
      , "}"
      , "pub fn unsafe_new_contract_state() -> ContractState { ContractState {"
      , T.intercalate "," [new n p | (n,p) <- slots]
      , "} }"
      ]
    componentState =
      [ "#[derive(Drop)] pub struct ComponentState<C> {}"
      , "pub fn unsafe_new_component_state<C>() -> ComponentState<C> { ComponentState::<C> {} }"
      , "pub trait HasComponent<C> {"
      , "fn get_component(self: @C) -> @ComponentState<C>;"
      , "fn get_component_mut(ref self: C) -> ComponentState<C>;"
      , "fn get_contract(self: @ComponentState<C>) -> @C;"
      , "fn get_contract_mut(ref self: ComponentState<C>) -> C;"
      , "fn emit<S, impl IntoImp: core::traits::Into<S, Event>>(ref self: ComponentState<C>, event: S);"
      , "}"
      ]

binding :: Span -> [Text] -> Text -> Text -> Text -> Expansion [Item Span]
binding sp parts name slot event = declarations sp
  [ "impl " <> name <> " of " <> prefix <> "HasComponent<ContractState> {"
  , "fn get_component(self: @ContractState) -> @" <> ty <> " { self." <> slot <> " }"
  , "fn get_component_mut(ref self: ContractState) -> " <> ty <> " {"
  , prefix <> "unsafe_new_component_state::<ContractState>() }"
  , "fn get_contract(self: @" <> ty <> ") -> @ContractState { @unsafe_new_contract_state() }"
  , "fn get_contract_mut(ref self: " <> ty <> ") -> ContractState { unsafe_new_contract_state() }"
  , "fn emit<S, impl IntoImp: core::traits::Into<S, " <> prefix <> "Event>>(ref self: " <> ty <> ", event: S) {"
  , "let mut __state = unsafe_new_contract_state();"
  , "let __event = Event::" <> event <> "(IntoImp::into(event));"
  , "starknet::EventEmitter::emit(ref __state, __event);"
  , "} }"
  ]
  where
    prefix = T.intercalate "::" parts <> "::"
    ty = prefix <> "ComponentState<ContractState>"

-- Dispatcher declarations expose the source signature for ordinary and
-- safe calls. A safe dispatcher returns the syscall error data explicitly.
-- Only declarations are emitted here; no external call is elided.
interface :: Span -> Visibility -> Ident Span -> Maybe [GenericParam Span] -> [FunctionDecl Span]
          -> Expansion [Item Span]
interface sp vis key params actions = do
  unless (case params of Just [GPType {}] -> True; _ -> False)
    (invalid sp "E2200: a Starknet interface needs a single state type parameter")
  concat <$> traverse group [False,True]
  where
    group safe = do
      let prefix = identText key <> if safe then "Safe" else ""
          name suffix = Ident sp (prefix <> suffix)
          carrier library =
            let field = if library then "class_hash" else "contract_address"
                ty = if library then "starknet::ClassHash" else "starknet::ContractAddress"
                suffix = if library then "LibraryDispatcher" else "Dispatcher"
                attrs = [Attribute sp (path sp "derive")
                          (Just [Arg sp [] (ArgUnnamed (variable sp k)) | k <- ["Copy","Drop","Serde","starknet::Store"]])]
            in ItemStruct sp attrs vis (name suffix) Nothing [Member sp [] VisPub (Ident sp field) (variable sp ty)]
      methods <- forM actions $ \fn -> case fnParams fn of
        Param site _ self _ : rest | identText self == "self" -> do
          let receiver = Param site [] self (Just (variable site "T"))
              ret = case fnReturn fn of
                Nothing -> ETuple site []
                Just t -> t
              args = [GenericArgUnnamed site ret]
              wrapper = Segment site (Ident site "SyscallResult") (Just (GenericArgs False args))
              root = Segment site (Ident site "starknet") Nothing
              ty = if safe then Just (EPath (Path site False [root,wrapper])) else fnReturn fn
              method = fn {fnParams = receiver : rest, fnReturn = ty}
          pure (TraitFunction site [] method Nothing)
        _ -> invalid (fnAnn fn) "E2200: a Starknet interface method must begin with self"
      let trait = ItemTrait sp [] vis (name "DispatcherTrait") (Just [GPType sp (Ident sp "T")]) (Just methods)
      pure [trait,carrier False,carrier True]
