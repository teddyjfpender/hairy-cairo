-- | Declarations needed for name and member resolution. A contract state
-- carries handles to its component states. Access to ordinary storage and
-- emitting the nested event still require Starknet's external effects.
module HairyCairo.Front.Expand.Starknet.Generate
  ( state, binding, interface, wrapper, declarations
  ) where

import Control.Monad (forM, forM_, when)
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Construct (Expansion, invalid, path, variable)
import HairyCairo.Front.Parser (parseCairo)
import HairyCairo.Front.Pretty (prettyExpr)
import HairyCairo.Front.Syntax
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program (UserTypeId (..))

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

binding :: Span -> [Text] -> Text -> Text -> Expansion [Item Span]
binding sp parts name event = declarations sp
  [ "impl " <> name <> " of " <> prefix <> "HasComponent<ContractState> {"
  , "fn get_component(self: @ContractState) -> @" <> ty <> " { @" <> prefix <> "unsafe_new_component_state::<ContractState>() }"
  , "fn get_component_mut(ref self: ContractState) -> " <> ty <> " {"
  , prefix <> "unsafe_new_component_state::<ContractState>() }"
  , "fn get_contract(self: @" <> ty <> ") -> @ContractState { @unsafe_new_contract_state() }"
  , "fn get_contract_mut(ref self: " <> ty <> ") -> ContractState { unsafe_new_contract_state() }"
  , "fn emit<S, impl IntoImp: core::traits::Into<S, " <> prefix <> "Event>>(ref self: " <> ty <> ", event: S) {"
  , "let __event = Event::" <> event <> "(IntoImp::into(event));"
  , "let mut __state = unsafe_new_contract_state();"
  , "ContractStateEventEmitter::emit(ref __state, __event);"
  , "} }"
  ]
  where
    prefix = T.intercalate "::" parts <> "::"
    ty = prefix <> "ComponentState<ContractState>"

-- Callers of a safe dispatcher receive the syscall error data explicitly.
-- The ordinary variant propagates it as a Cairo panic.
interface :: Span -> Visibility -> Ident Span -> Maybe [GenericParam Span] -> [FunctionDecl Span]
          -> Expansion [Item Span]
interface sp vis key params actions = do
  stateType <- case params of
    Just [GPType _ t] -> pure (identText t)
    _ -> invalid sp "E2200: a Starknet interface needs a single state type parameter"
  forM_ actions $ \fn -> do
    let isState (EPath p) = pathIdents p == [stateType]
        isState _ = False
        depends t = case t of
          EPath p -> take 1 (pathIdents p) == [stateType] || or
            [depends e | Segment _ _ (Just (GenericArgs _ xs)) <- pathSegments p, GenericArgUnnamed _ e <- xs]
          ETuple _ xs -> any depends xs
          EUnary _ _ x -> depends x
          EFixedSizeArray _ xs _ -> any depends xs
          _ -> False
    when (isJust (fnGenerics fn)) (invalid (fnAnn fn) "E2200: an interface method cannot be generic")
    rest <- case fnParams fn of
      Param _ [ModRef] _ (Just t) : xs | isState t -> pure xs
      Param _ [] _ (Just (EUnary _ UAt t)) : xs | isState t -> pure xs
      _ -> invalid (fnAnn fn) "E2200: expected a snapshot or reference to the state type"
    forM_ rest $ \(Param site mods arg ty) -> do
      when (ModRef `elem` mods) (invalid site "E2200: only self may be a reference in an interface")
      when (maybe True depends ty) (invalid site "E2200: an interface argument cannot depend on the state type")
      when (identText arg == "__calldata__") (invalid site "E2200: __calldata__ is reserved by the dispatcher")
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
              resultType = Segment site (Ident site "SyscallResult") (Just (GenericArgs False args))
              root = Segment site (Ident site "starknet") Nothing
              ty = if safe then Just (EPath (Path site False [root,resultType])) else fnReturn fn
              method = fn {fnParams = receiver : rest, fnReturn = ty}
          pure (TraitFunction site [] method Nothing)
        _ -> invalid (fnAnn fn) "E2200: a Starknet interface method must begin with self"
      let trait = ItemTrait sp [] vis (name "DispatcherTrait") (Just [GPType sp (Ident sp "T")]) (Just methods)
      implementations <- forM [False,True] $ \library -> do
        let ty = prefix <> if library then "LibraryDispatcher" else "Dispatcher"
            header = "impl " <> ty <> "Impl of " <> prefix <> "DispatcherTrait<" <> ty <> "> {"
        declarations sp (header : concatMap (methodBody ty safe library) actions <> ["}"])
      pure ([trait,carrier False,carrier True] <> concat implementations)

methodBody :: Text -> Bool -> Bool -> FunctionDecl Span -> [Text]
methodBody ty safe library fn =
  [ "fn " <> method <> "(" <> T.intercalate "," inputs <> ") -> " <> output <> " {"
  , "let mut __calldata__: Array<felt252> = ArrayTrait::new();"
  ] <> map encode args <>
  [ "let mut __ret_data__ = starknet::syscalls::" <> syscall <> "(self." <> field <> ", "
       <> T.pack (show selector) <> ", __calldata__.span())" <> unwrap <> ";"
  , if safe then "Result::Ok(" <> decode <> ")" else decode
  , "}"
  ]
  where
    method = identText (fnName fn)
    UserTypeId selector = userTypeId (T.unpack method)
    args = [(identText n, prettyExpr t) | Param _ _ n (Just t) <- drop 1 (fnParams fn)]
    inputs = ("self: " <> ty) : [n <> ": " <> t | (n,t) <- args]
    ret = maybe "()" prettyExpr (fnReturn fn)
    output = if safe then "starknet::SyscallResult<" <> ret <> ">" else ret
    encode (arg,_) = "core::serde::Serde::serialize(@" <> arg <> ", ref __calldata__);"
    field = if library then "class_hash" else "contract_address"
    syscall = if library then "library_call_syscall" else "call_contract_syscall"
    unwrap = if safe then "?" else ".unwrap_syscall()"
    decode = case fnReturn fn of
      Nothing -> "()"
      Just _ -> "core::serde::Serde::<" <> ret <> ">::deserialize(ref __ret_data__).expect('Returned data too short')"

-- Wrap a free, implemented or embedded entry in Starknet's
-- Span<felt252> calling convention. Infer argument types at the call
-- rather than copying the foreign component's private type aliases into
-- the contract. Reference results precede the ordinary return value.
wrapper :: Text -> Text -> Maybe Text -> Bool -> FunctionDecl Span -> Expansion [Item Span]
wrapper prefix callee slot raw fn = declarations (fnAnn fn) $
  [ "#[inline(never)] fn __wrapper__" <> prefix <> name <> "(mut __data: Span<felt252>) -> Span<felt252> {"
  , "core::internal::require_implicit::<starknet::System>();"
  , "core::internal::revoke_ap_tracking();"
  , "let Some(_) = core::gas::withdraw_gas() else { core::panic_with_felt252('Out of gas'); };"
  ] <> map decode args <>
  [ "assert(__data.is_empty(), 'Input too long for arguments');"
  , "let mut __state = unsafe_new_contract_state();"
  ] <> result <> ["}"]
  where
    name = identText (fnName fn)
    args = [(T.pack (show i),ModRef `elem` mods) | (i,Param _ mods _ _) <- zip [1 :: Int ..] (drop 1 (fnParams fn))]
    decode (key,byRef) = "let " <> (if byRef then "mut " else "") <> "__arg_" <> key <>
      " = core::serde::Serde::deserialize(ref __data).expect('Failed to deserialize param #" <> key <> "');"
    view = case fnParams fn of
      Param _ _ _ (Just (EUnary _ UAt _)) : _ -> True
      _ -> False
    receiver = (if view then "@" else "ref ") <> "__state" <> maybe "" ("." <>) slot
    inputs = receiver : [(if byRef then "ref " else "") <> "__arg_" <> key | (key,byRef) <- args]
    invoke = callee <> name <> "(" <> T.intercalate ", " inputs <> ")"
    encode value = "core::serde::Serde::serialize(@" <> value <> ", ref __output);"
    hasValue = isJust (fnReturn fn)
    result
      | raw = [invoke]
      | otherwise =
          [(if hasValue then "let __answer = " else "") <> invoke <> ";"
          ,"let mut __output: Array<felt252> = ArrayTrait::new();"]
          <> [encode ("__arg_" <> key) | (key,True) <- args]
          <> [encode "__answer" | hasValue] <> ["__output.span()"]
