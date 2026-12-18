-- | Starknet storage paths are handles, not the stored values. A direct
-- member starts with its selector, each map key updates a Pedersen hash,
-- and the final address is normalized before the storage syscall.
module HairyCairo.Front.Typecheck.Storage (project, dispatch) where

import Control.Monad (forM_, unless, when)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Builtin (borrow, intrinsic)
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Lint (checkField)
import HairyCairo.Front.Typecheck.Projection qualified as Projection
import HairyCairo.Front.Types
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program (UserTypeId (..))

storage :: [Text]
storage = ["core","starknet","storage"]

baseName, pathName, mutableName, mapName :: QualName
baseName = QualName (storage <> ["storage_base","StorageBase"])
pathName = QualName (storage <> ["StoragePath"])
mutableName = QualName (storage <> ["Mutable"])
mapName = QualName (storage <> ["map","Map"])

handle :: QualName -> Bool -> Ty -> Ty
handle q mutable t = TyCon q [GType (if mutable then TyCon mutableName [GType t] else t)]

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
      , Just (False, fields) <- shape (declarations env) valueTy
      , Just member <- lookup field fields -> do
          checkField env sp valueTy field
          let mutable = ty == peel ty
          when (mutable && not (Projection.isTemporary state)) $ do
            _ <- Projection.mutableRef env state
            pure ()
          let UserTypeId selector = userTypeId (T.unpack field)
              base = handle baseName mutable member
              address = Expr felt sp (ELit selector)
              value = Expr base sp (EConstruct baseName [address])
              evaluated = if mutable then borrow state else state
          pure (Expr base sp (ESeq evaluated value))
    _ -> semError sp ("unknown field " <> field)

-- The map key and assigned value are evaluated in source order. A two-cell
-- u256 write may use each twice, so bind both before executing any syscall.
once :: Span -> Expr -> (Expr -> TC Expr) -> TC Expr
once sp value body = do
  key <- newVar
  work <- body (Expr (exprTy value) sp (EVar key))
  pure (Expr (exprTy work) sp (ELet (PBind key) value work))

dispatch :: Env -> Span -> QualName -> Bool -> S.Path Span -> [S.Arg Span] -> [Expr] -> TC (Maybe Expr)
dispatch env sp q method path raw (receiver : args)
  | operation `elem` ["read","write","entry"] = do
      ty <- walk (exprTy receiver)
      case peel ty of
        TyCon family [GType payload] | family `elem` [baseName,pathName] -> do
          let (mutable, value) = case payload of
                TyCon name [GType t] | name == mutableName -> (True,t)
                _ -> (False,payload)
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
              field t x = Expr t sp (EMember x 0)
              seed = if family == baseName then field felt source else field felt (field hashState source)
          case (keyed,args) of
            (Nothing,_) | operation == "entry" -> semError sp "E0002: expected storage map"
            (Nothing,_) -> Just <$> access sp seed value args
            (Just (key,output),k : rest) -> do
              unify sp (exprTy k) key
              updated <- hashKey sp seed key k
              if operation == "entry" then do
                let embedded = Expr hashState sp (EConstruct hashName [updated])
                pure (Just (Expr (handle pathName mutable output) sp (EConstruct pathName [embedded])))
              else Just <$> access sp updated output rest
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
hashKey :: Span -> Expr -> Ty -> Expr -> TC Expr
hashKey sp seed t key
  | t == uint 256 = parts [uint 128,uint 128]
  | TyTuple ts <- t = parts ts
  | otherwise = do
      encoded <- pack sp t key
      pure (intrinsic sp "pedersen" felt [seed,encoded])
  where
    parts types = once sp seed $ \start -> once sp key $ \input ->
      let next acc (i,member) = acc >>= \prev -> hashKey sp prev member (Expr member sp (EMember input i))
      in foldl next (pure start) (zip [0..] types)

-- Only scalar representations supplied by corelib's StorePacking
-- implementations are accepted. Other representations require their
-- actual Store implementation and may occupy more than one cell.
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
packingError _ = Nothing

unpack :: Span -> Ty -> Expr -> TC Expr
unpack sp t value
  | t == felt = pure value
  | t == bool = pure (intrinsic sp "ne" bool [value,Expr felt sp (ELit 0)])
  | Just msg <- packingError t =
      pure (intrinsic sp "expect" t [intrinsic sp "try_into" (option t) [value],Expr felt sp (ELit (shortString msg))])
  | otherwise = outside sp ("storage unpacking for " <> tyName t)

access :: Span -> Expr -> Ty -> [Expr] -> TC Expr
access sp digest valueTy args = do
  let baseTy = Named "StorageBaseAddress"
      addressTy = Named "StorageAddress"
      zero = Expr (uint 32) sp (ELit 0)
      base = intrinsic sp "storage_base_address_from_felt252" baseTy [digest]
      address pointer 0 = intrinsic sp "storage_address_from_base" addressTy [pointer]
      address pointer offset = intrinsic sp "storage_address_from_base_and_offset" addressTy
        [pointer,Expr (uint 8) sp (ELit offset)]
      invoke name output inputs = intrinsic sp "unwrap_syscall" output
        [intrinsic sp name (result output (array felt)) inputs]
      load pointer t i = unpack sp t (invoke "storage_read_syscall" felt [zero,address pointer i])
      store pointer t i x = do
        word <- pack sp t x
        pure (invoke "storage_write_syscall" unit [zero,address pointer i,word])
  case args of
    [] | valueTy == uint 256 -> once sp base $ \pointer -> do
          low <- load pointer (uint 128) 0
          high <- load pointer (uint 128) 1
          pure (Expr valueTy sp (EConstruct (QualName ["u256"]) [low,high]))
       | otherwise -> load base valueTy 0
    [value] -> do
      unify sp (exprTy value) valueTy
      if valueTy == uint 256
        then once sp base $ \pointer -> once sp value $ \x -> do
          let limb i = Expr (uint 128) sp (EMember x i)
          low <- store pointer (uint 128) 0 (limb 0)
          high <- store pointer (uint 128) 1 (limb 1)
          pure (Expr unit sp (ESeq low high))
        else store base valueTy 0 value
    _ -> semError sp "unexpected storage argument count"
