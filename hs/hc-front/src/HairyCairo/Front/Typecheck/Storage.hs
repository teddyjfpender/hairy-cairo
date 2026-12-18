-- | Starknet storage paths are handles, not the stored values. A direct
-- member starts with its selector, each map key updates a Pedersen hash,
-- and the final address is normalized before the storage syscall.
module HairyCairo.Front.Typecheck.Storage (project, dispatch, materialize) where

import Control.Monad (forM, forM_, unless, when)
import Data.Foldable (foldrM)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Expand.Starknet (storageSelector)
import HairyCairo.Front.Library (helperName)
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Builtin (borrow, intrinsic)
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Lint (checkField)
import HairyCairo.Front.Typecheck.Projection qualified as Projection
import HairyCairo.Front.Typecheck.Traits qualified as Traits
import HairyCairo.Front.Types
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program (UserTypeId (..))

storage :: [Text]
storage = ["core","starknet","storage"]

baseName, pathName, pendingName, flatName, mutableName, mapName :: QualName
baseName = QualName (storage <> ["storage_base","StorageBase"])
pathName = QualName (storage <> ["StoragePath"])
pendingName = QualName (storage <> ["PendingStoragePath"])
flatName = QualName (storage <> ["storage_base","FlattenedStorage"])
mutableName = QualName (storage <> ["Mutable"])
mapName = QualName (storage <> ["map","Map"])

handle :: QualName -> Bool -> Ty -> Ty
handle q mutable t = TyCon q [GType (if mutable then TyCon mutableName [GType t] else t)]

contents :: Ty -> (Bool,Ty)
contents (TyCon name [GType t]) | name == mutableName = (True,t)
contents t = (False,t)

-- PendingStoragePath retains its key until the next projection, map
-- lookup or storage access. The receiver may itself be an effectful call.
digestOf :: Span -> QualName -> Expr -> TC Expr
digestOf sp family value
  | family == baseName = pure (Expr felt sp (EMember value 0))
  | family == pendingName = once sp value $ \x ->
      pure (intrinsic sp "pedersen" felt [digest x,Expr felt sp (EMember x 1)])
  | otherwise = pure (digest value)
  where
    digest x = Expr felt sp (EMember (Expr hashState sp (EMember x 0)) 0)

-- Physical fields, including substates, have priority over this implicit
-- projection. Only plugin state declarations have an associated Storage.
project :: Env -> Span -> Expr -> Text -> TC Expr
project env sp state field = do
  ty <- walk (exprTy state)
  case peel ty of
    TyCon owner _
      | Just marker <- lookup (lastName owner) [("ContractState","contract"),("ComponentState","component")]
      , let ns = itemScope owner
      , Just (Definition _ (S.ItemModule _ attrs _ _ _) _) <- Map.lookup (QualName ns) (items (index env))
      , any ((== ["starknet",marker]) . S.pathIdents . S.attrPath) attrs
      , let valueTy = TyCon (QualName (ns <> ["Storage"])) []
      -> do
          let mutable = ty == peel ty
          when (mutable && not (Projection.isTemporary state)) $ do
            _ <- Projection.mutableRef env state
            pure ()
          projectField valueTy mutable Nothing (if mutable then borrow state else state)
    TyCon family [GType payload] | family `elem` [baseName,pathName,pendingName,flatName] -> do
      let (mutable,valueTy) = contents payload
          parent = if family == flatName then Nothing else Just family
          source = if ty == peel ty then state else Expr (peel ty) sp (EDesnap state)
      projectField valueTy mutable parent source
    _ -> unknown
  where
    unknown = semError sp ("unknown field " <> field)
    projectField valueTy@(TyCon owner _) mutable parent source
      | Just (Definition _ (S.ItemStruct _ attrs _ _ _ members') _) <- Map.lookup owner (items (index env))
      , any ((`elem` [["starknet","storage_node"],["storage"]]) . S.pathIdents . S.attrPath) attrs
      , Just (False, fields) <- shape (declarations env) valueTy
      , Just member <- lookup field fields
      , [declaration] <- [m | m@(S.Member _ _ _ key _) <- members', S.identText key == field] = do
          checkField env sp valueTy field
          selector <- syntax (storageSelector declaration)
          let key name = let UserTypeId hash = userTypeId (T.unpack name) in Expr felt sp (ELit hash)
              construct family args = Expr (handle family mutable member) sp (EConstruct family args)
          case parent of
            Nothing -> do
              let value = maybe (construct flatName []) (\name -> construct baseName [key name]) selector
              pure (Expr (exprTy value) sp (ESeq source value))
            Just family -> do
              digest <- digestOf sp family source
              let seed = Expr hashState sp (EConstruct hashName [digest])
              pure (maybe (construct pathName [seed]) (\name -> construct pendingName [seed,key name]) selector)
    projectField _ _ _ _ = unknown

-- The map key and assigned value are evaluated in source order. A two-cell
-- u256 write may use each twice, so bind both before executing any syscall.
once :: Span -> Expr -> (Expr -> TC Expr) -> TC Expr
once sp value body = do
  key <- newVar
  work <- body (Expr (exprTy value) sp (EVar key))
  pure (Expr (exprTy work) sp (ELet (PBind key) value work))

dispatch :: Env -> Span -> QualName -> Bool -> S.Path Span -> [S.Arg Span] -> [Expr] -> TC (Maybe Expr)
dispatch env sp q False path raw args
  | itemScope q `elem` [["core","starknet","Store"],["core","starknet","storage_access","Store"]]
  , let op = lastName q
  , op `elem` ["read","read_at_offset","write","write_at_offset","size"] = do
      let methodArgs = reverse (S.pathSegments path)
          params = concat [S.gaArgs gs | S.Segment _ _ (Just gs) <- drop 1 methodArgs]
      case methodArgs of
        S.Segment _ _ (Just _) : _ -> semError sp "E2163: Store methods take no generic arguments"
        _ -> pure ()
      value <- case params of
        [] -> freshType
        [S.GenericArgUnnamed _ ty] -> parseType env ty
        [S.GenericArgNamed _ name ty] | S.identText name == "T" -> parseType env ty
        _ -> semError sp "E2163: expected one Store type argument"
      let write = "write" `T.isPrefixOf` op
          signature = if op == "size" then [] else
            [("address_domain",uint 32),("base",Named "StorageBaseAddress")] <>
            [("offset",uint 8) | "_at_offset" `T.isSuffixOf` op] <> [("value",value) | write]
          output = if op == "size" then uint 8 else result (if write then unit else value) (array felt)
      unless (length raw == length signature) (semError sp "E2030: incorrect number of Store arguments")
      forM_ (zip3 signature raw args) $ \((label,ty),S.Arg site mods clause,x) -> do
        unless (null mods) (semError site "unexpected Store argument modifier")
        let check key = unless (S.identText key == label) (semError site ("E2124: expected " <> label))
        case clause of
          S.ArgNamed _ key _ -> check key
          S.ArgFieldInitShorthand _ key -> check key
          _ -> pure ()
        unify site ty (exprTy x)
      -- Store::read often acquires its type through a subsequent expect,
      -- unwrap_syscall or match. Resolve the layout after inference closes.
      pure (Just (Expr output sp (EIntrinsic ("starknet_store_" <> op) [GType value] args)))
dispatch env sp q method path raw (receiver : args)
  | operation `elem` ["read","write","entry"] = do
      ty <- walk (exprTy receiver)
      case peel ty of
        TyCon family [GType payload] | family `elem` [baseName,pathName,pendingName] -> do
          let (mutable, value) = contents payload
              writing = operation == "write"
              keyed = case value of
                TyCon name [GType key,GType output] | name == mapName -> Just (key,output)
                _ -> Nothing
              trait = case (keyed,operation) of
                (_, "entry") -> "StoragePathEntry"
                (Just _, "read") -> "StorageMapReadAccess"
                (Just _, _) -> "StorageMapWriteAccess"
                (_, "read") -> "StoragePointerReadAccess"
                _ -> "StoragePointerWriteAccess"
              spaces = [storage, storage <> ["map"]]
              imported names = case resolve (index env) (scope env) sp names of
                Right key -> itemScope key `elem` spaces && lastName key == trait
                _ -> False
              visible = traitInScope (index env) (scope env) sp spaces trait || any imported (Map.elems (opened env))
              qualifiedCall = lastName (QualName (itemScope q)) == trait &&
                          itemScope (QualName (itemScope q)) `elem` spaces
              labels = ["self" | not method] <> ["key" | Just _ <- [keyed]] <> ["value" | writing]
          unless (if method then visible else qualifiedCall)
            (semError sp ("E0002: " <> operation <> " requires " <> trait))
          when (writing && not mutable) (semError sp "E0002: storage write requires mutable access")
          when (not method && (ty /= peel ty) /= (trait == "StoragePointerReadAccess"))
            (semError sp "E2041: incorrect storage receiver")
          unless (null (genericArgs path)) (semError sp "storage access does not take generic method arguments")
          unless (length raw == length labels) (semError sp "E2030: wrong number of storage arguments")
          forM_ (zip labels raw) $ \(label,S.Arg site mods clause) -> do
            unless (null mods) (semError site "unexpected storage argument modifier")
            let check key = unless (S.identText key == label) (semError site ("expected argument " <> label))
            case clause of
              S.ArgNamed _ key _ -> check key
              S.ArgFieldInitShorthand _ key -> check key
              _ -> pure ()
          let source = case ty of
                TySnapshot inner -> Expr inner sp (EDesnap receiver)
                _ -> receiver
          seed <- digestOf sp family source
          case (keyed,args) of
            (Nothing,_) | operation == "entry" -> semError sp "E0002: expected storage map"
            (Nothing,_) -> Just <$> access env sp seed value args
            (Just (key,output),k : rest) -> do
              unify sp (exprTy k) key
              updated <- hashKey env sp Set.empty seed key k
              if operation == "entry" then do
                let embedded = Expr hashState sp (EConstruct hashName [updated])
                pure (Just (Expr (handle pathName mutable output) sp (EConstruct pathName [embedded])))
              else Just <$> access env sp updated output rest
            _ -> semError sp "missing storage map key"
        _ -> pure Nothing
  where
    operation = lastName q
dispatch _ _ _ _ _ _ _ = pure Nothing

hashName :: QualName
hashName = QualName ["core","pedersen","HashState"]

hashState :: Ty
hashState = TyCon hashName []

-- A tuple key feeds its components successively into the same hash state.
-- A user-defined Hash implementation cannot be assumed to be structural.
hashKey :: Env -> Span -> Set.Set Ty -> Expr -> Ty -> Expr -> TC Expr
hashKey env sp seen seed t key
  | Set.member t seen || Set.size seen >= 64 = outside sp "recursive storage map key"
  | t == uint 256 = parts [uint 128,uint 128]
  | TyTuple ts <- t = parts ts
  | Just ts <- derivedFields env "Hash" t = parts ts
  | TyCon q _ <- t, Map.member q (declarations env) = do
      let state = App "PedersenState" felt
          trait = QualName ["core","hash","Hash"]
      Traits.selectConcrete env sp trait [t,state] >>= \case
        Just (owner@(QualName path),args) -> do
          validateMethod env sp owner args "update_state" [state,t] state
          let start = intrinsic sp "pedersen_new" state [seed]
              method = CallFn (QualName (path <> ["update_state"])) args
              updated = Expr state sp (ECall method [start,key])
          pure (intrinsic sp "pedersen_finalize" felt [updated])
        Nothing -> outside sp ("storage hash for " <> tyName t)
  | otherwise = do
      encoded <- pack sp t key
      pure (intrinsic sp "pedersen" felt [seed,encoded])
  where
    parts types = once sp seed $ \start -> once sp key $ \input ->
      let next acc (i,member) = acc >>= \prev ->
            hashKey env sp (Set.insert t seen) prev member (Expr member sp (EMember input i))
      in foldl next (pure start) (zip [0..] types)

-- Corelib's direct one-cell encodings are also used for scalar map keys.
-- User-defined StorePacking affects storage layout, never the key hash.
pack :: Span -> Ty -> Expr -> TC Expr
pack sp t value
  | t == felt = pure value
  | t == bool || packingError t /= Nothing = pure (intrinsic sp "into" felt [value])
  | otherwise = outside sp ("storage packing for " <> tyName t)

packingError :: Ty -> Maybe Text
packingError t@(Named name)
  | Just (_,width) <- integerWidth t, width <= 128 =
      Just ("Store" <> T.toUpper (T.take 1 name) <> T.drop 1 name <> " - non " <> name)
  | name `elem` ["StorageAddress","ContractAddress","ClassHash"] = Just ("Non " <> name)
  | name == "bytes31" = Just "StoreBytes31 - non bytes31"
  | name == "EthAddress" = Just "StoreEthAddress - non u160"
packingError _ = Nothing

unpack :: Span -> Ty -> Expr -> TC Expr
unpack sp t value
  | t == felt = pure value
  | t == bool = pure (intrinsic sp "ne" bool [value,Expr felt sp (ELit 0)])
  | Just msg <- packingError t =
      pure (intrinsic sp "expect" t [intrinsic sp "try_into" (option t) [value],Expr felt sp (ELit (shortString msg))])
  | otherwise = outside sp ("storage unpacking for " <> tyName t)

derivedFields :: Env -> Text -> Ty -> Maybe [Ty]
derivedFields env trait ty
  | TyCon q _ <- ty
  , Just (Definition _ (S.ItemStruct _ attrs _ _ _ _) _) <- Map.lookup q (items (index env))
  , Set.member trait (attributeNames attrs) = members (declarations env) ty
  | otherwise = Nothing

-- Store derives a product by laying out each field consecutively. Retain
-- its original type to reconstruct it after a read. The offset in a
-- storage syscall is a u8. Unknown or recursive layouts are never guessed.
data Layout = Cell Ty | Product Ty [(Int, Integer, Layout)] | Optional Ty Layout
            | Packed Ty QualName [GenericArgC] Layout

layoutType :: Layout -> Ty
layoutType (Cell t) = t
layoutType (Product t _) = t
layoutType (Optional t _) = option t
layoutType (Packed t _ _ _) = t

-- A custom packing may map to another packed type or a multi-cell layout.
-- Resolve both method signatures even when only a read or write occurs.
-- Without the optional corelib index the trait signature is supplied here.
packing :: Env -> Span -> Ty -> TC (Maybe (QualName,[GenericArgC],Ty))
packing env sp value = do
  let trait = QualName ["core","starknet","storage_access","StorePacking"]
  selected <- Traits.selectOutput env sp trait value
  forM_ selected $ \(owner,args,encoded) -> do
    validateMethod env sp owner args "pack" [value] encoded
    validateMethod env sp owner args "unpack" [encoded] value
  pure selected

validateMethod :: Env -> Span -> QualName -> [GenericArgC] -> Text -> [Ty] -> Ty -> TC ()
validateMethod env sp owner@(QualName path) args method inputs output = do
  let table = index env
      trait = if method == "update_state" then "Hash" else "StorePacking"
      malformed = semError sp ("invalid " <> trait <> " method " <> method)
  def <- maybe (semError sp ("unknown " <> trait <> " implementation")) pure (Map.lookup owner (items table))
  let names = argumentNames (paramsOf (defItem def))
      bindings = Map.insert "Self" (GImpl owner args) (Map.fromList (zip names args))
      local = (initial table) {scope = defScope def, generics = bindings, declarations = declarations env}
  case Map.lookup (QualName (path <> [method])) (items table) of
    Just (Definition _ (S.ItemFunction _ _ _ fn _) _)
      | Nothing <- S.fnGenerics fn, Just resultTy <- S.fnReturn fn
      , length (S.fnParams fn) == length inputs -> do
          forM_ (zip (S.fnParams fn) inputs) $ \(S.Param site mods _ ty, expected) ->
            case ty of
              Just t | S.ModRef `notElem` mods -> parseType local t >>= \actual -> unify site actual expected
              _ -> malformed
          parseType local resultTy >>= \actual -> unify (S.fnAnn fn) actual output
    _ -> malformed

layout :: Env -> Span -> Ty -> TC Layout
layout env sp = fmap snd . tree Set.empty 0
  where
    tree seen offset ty
      | offset >= 255 = outside sp "storage product is larger than 255 cells"
      | Set.member ty seen || Set.size seen >= 64 = outside sp "recursive storage product"
      | ty == uint 256 = productOf [uint 128, uint 128]
      | App "Option" item <- ty = do
          require sp "Drop" [item]
          (end,child) <- tree (Set.insert ty seen) (offset+1) item
          pure (end,Optional item child)
      | TyTuple ts <- ty = productOf ts
      | TyFixedArray t k <- ty, k >= 0, k <= 255 = productOf (replicate (fromInteger k) t)
      | TyCon q _ <- ty, Map.member q (declarations env) = do
          let fields = derivedFields env "Store" ty
          packing env sp ty >>= \case
            Just (owner,args,encoded) -> do
              when (fields /= Nothing) (semError sp ("ambiguous Store implementation for " <> tyName ty))
              (end,node) <- tree (Set.insert ty seen) offset encoded
              pure (end,Packed ty owner args node)
            Nothing -> case fields of
              Just ts -> productOf ts
              Nothing -> outside sp ("storage layout for " <> tyName ty)
      | otherwise = pure (offset+1,Cell ty)
      where
        productOf fields = do
          let children i off (t:rest) = do
                (next,node) <- tree (Set.insert ty seen) off t
                (end,nodes) <- children (i+1) next rest
                pure (end,(i,off,node) : nodes)
              children _ off [] = pure (off,[])
          (end,nodes) <- children 0 offset fields
          pure (end,Product ty nodes)

access :: Env -> Span -> Expr -> Ty -> [Expr] -> TC Expr
access env sp digest valueTy args = do
  plan <- layout env sp valueTy
  let zero = Expr (uint 32) sp (ELit 0)
      base = intrinsic sp "storage_base_address_from_felt252" (Named "StorageBaseAddress") [digest]
  transfer sp Unwrap zero base Nothing plan args

data FailureMode = Unwrap | Propagate

-- Direct calls expose the SyscallResult, including all error data. Bind
-- their inputs once in source order, even when a layout has zero cells.
materialize :: Env -> Span -> Text -> Ty -> [Expr] -> TC ExprKind
materialize env sp op valueTy args = do
  plan <- layout env sp valueTy
  let width (Cell t)
        | t `elem` [felt,bool,Named "ByteArray"] || packingError t /= Nothing = pure 1
        | otherwise = outside sp ("storage size for " <> tyName t)
      width (Optional _ child) = (+1) <$> width child
      width (Packed _ _ _ child) = width child
      width (Product _ fields) = sum <$> traverse (\(_,_,child) -> width child) fields
      withOffset rest work = case rest of
        off : values | "_at_offset" `T.isSuffixOf` op -> once sp off $ \x -> work (Just x) values
        _ -> work Nothing rest
  case args of
    [] | op == "size" -> ELit <$> width plan
    domain : base : rest -> fmap exprKind $ once sp domain $ \d ->
      once sp base $ \b -> withOffset rest $ \off values ->
        transfer sp Propagate d b off plan values
    _ -> semError sp "invalid Store call"

transfer :: Span -> FailureMode -> Expr -> Expr -> Maybe Expr -> Layout -> [Expr] -> TC Expr
transfer sp mode domain base start plan args = do
  let addressTy = Named "StorageAddress"
      address pointer offset = case (start,offset) of
        (Nothing,0) -> intrinsic sp "storage_address_from_base" addressTy [pointer]
        _ -> let delta = Expr (uint 8) sp (ELit offset)
                 off = case start of
                   Nothing -> delta
                   Just x | offset == 0 -> x
                          | otherwise -> intrinsic sp "add" (uint 8) [x,delta]
             in intrinsic sp "storage_address_from_base_and_offset" addressTy [pointer,off]
      failure = array felt
      outcome t = case mode of Unwrap -> t; Propagate -> result t failure
      resultName = QualName ["Result"]
      success x = case mode of
        Unwrap -> x
        Propagate -> Expr (outcome (exprTy x)) sp (EEnumVariant resultName 0 x)
      checked output raw = case mode of
        Unwrap -> intrinsic sp "unwrap_syscall" output [raw]
        Propagate -> raw
      invoke name output inputs =
        checked output (intrinsic sp name (result output failure) (domain : inputs))
      byteArray name output inputs = checked output
        (Expr (result output failure) sp (ECall (CallFn (helperName name) []) (domain : inputs)))
      -- Bind a successful component before accessing its successor. A
      -- failed cell skips all remaining cells and preserves the error array.
      continue input next = case mode of
        Unwrap -> next input
        Propagate -> case exprTy input of
          App2 "Result" ty _ -> do
            x <- newVar
            err <- newVar
            ok <- next (Expr ty sp (EVar x))
            let output = exprTy ok
                bad = Expr output sp (EEnumVariant resultName 1 (Expr failure sp (EVar err)))
            pure (Expr output sp (EMatch input
              [ MatchArmC (PVariant resultName 0 (PBind x)) ok
              , MatchArmC (PVariant resultName 1 (PBind err)) bad ]))
          _ -> semError sp "invalid storage result type"
      followed a b = case mode of
        Unwrap -> pure (Expr unit sp (ESeq a b))
        Propagate -> continue a (const (pure b))
      -- The on-chain representation reverses Option's Sierra variant
      -- indices. Only the tag is written for None, leaving the payload alone.
      opt = QualName ["Option"]
      bit n = Expr felt sp (ELit n)
      load pointer i (Cell t@(Named "ByteArray")) = pure (byteArray "storage_bytes_read" t [address pointer i])
      load pointer i (Cell t) = continue (invoke "storage_read_syscall" felt [address pointer i]) $ \word ->
        success <$> unpack sp t word
      load pointer i (Packed t (QualName path) params sub) = do
        encoded <- load pointer i sub
        continue encoded $ \value ->
          pure (success (Expr t sp (ECall (CallFn (QualName (path <> ["unpack"])) params) [value])))
      load pointer i (Optional t sub) = do
        tag <- load pointer i (Cell felt)
        continue tag $ \word -> once sp word $ \idx -> do
          value <- load pointer (i+1) sub
          some <- continue value $ \x -> pure (success (Expr (option t) sp (EEnumVariant opt 0 x)))
          let branch n = intrinsic sp "eq" bool [idx,bit n]
              none = success (Expr (option t) sp (EEnumVariant opt 1 (Expr unit sp (ETuple []))))
              bad = intrinsic sp "panic_with_felt252" never [bit (shortString "Incorrect index:")]
              alt = Expr (outcome (option t)) sp (EIf (branch 0) none bad)
          pure (Expr (outcome (option t)) sp (EIf (branch 1) some alt))
      load pointer _ (Product t fields) = gather [] fields
        where
          gather saved [] =
            let parts = reverse saved
            in pure (success (Expr t sp (case t of TyCon q _ -> EConstruct q parts; _ -> ETuple parts)))
          gather saved ((_,off,sub):rest) = do
            value <- load pointer off sub
            continue value $ \x -> gather (x:saved) rest
      store pointer i (Cell (Named "ByteArray")) x = pure (byteArray "storage_bytes_write" unit [address pointer i,x])
      store pointer i (Cell t) x = do
        word <- pack sp t x
        pure (invoke "storage_write_syscall" unit [address pointer i,word])
      store pointer i (Packed _ (QualName path) params sub) x = do
        let conv = CallFn (QualName (path <> ["pack"])) params
            encoded = Expr (layoutType sub) sp (ECall conv [x])
        once sp encoded (store pointer i sub)
      store pointer i (Optional t sub) x = do
        key <- newVar
        present <- store pointer i (Cell felt) (bit 1)
        payload <- store pointer (i+1) sub (Expr t sp (EVar key))
        missing <- store pointer i (Cell felt) (bit 0)
        both <- followed present payload
        pure (Expr (outcome unit) sp (EMatch x
          [ MatchArmC (PVariant opt 0 (PBind key)) both
          , MatchArmC (PVariant opt 1 PWild) missing ]))
      store pointer _ (Product _ fields) x = do
        writes <- forM fields $ \(i,off,sub) -> do
          store pointer off sub (Expr (layoutType sub) sp (EMember x i))
        foldrM followed (success (Expr unit sp (ETuple []))) writes
  case args of
    [] -> case plan of
      Cell _ -> load base 0 plan
      _ -> once sp base $ \pointer -> load pointer 0 plan
    [value] -> do
      unify sp (exprTy value) (layoutType plan)
      case plan of
        Cell _ -> store base 0 plan value
        _ -> once sp base $ \pointer -> once sp value (store pointer 0 plan)
    _ -> semError sp "unexpected storage argument count"
