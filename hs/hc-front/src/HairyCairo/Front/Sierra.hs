-- | Generate a version-1 Sierra program directly from linear SSA. Concrete
-- types are interned by long id after their dependencies. The last check
-- independently specialises every invocation with hc-sierra's registry.
module HairyCairo.Front.Sierra
  ( generate, generateRecorded, publishedName, Emission (..), FunctionLayout (..), referenceInfo, signatureInfo
  ) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Monad.State.Strict (StateT, gets, modify', runStateT)
import Data.Foldable (traverse_)
import Data.List (foldl', intercalate)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as T
import HairyCairo.Front.Core (ConstValue (..), GenericArgC (..), QualName (..), Ty (..), TypeDecl)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Types
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program qualified as S
import HairyCairo.Sierra.Registry qualified as R
import HairyCairo.Sierra.Target (CairoTarget (..), defaultCairoTarget)

data Tables = Tables
  { decls :: Map QualName TypeDecl
  , typeIds :: Map S.LongId S.TypeId
  , known :: Map Ty S.TypeId
  , types :: [S.TypeDecl]
  , libIds :: Map S.LongId S.LibfuncId
  , libs :: [S.LibfuncDecl]
  , functions :: Map QualName S.FunctionId
  , names :: S.Names
  , profile :: CairoTarget
  }

type Gen = StateT Tables (Either FrontError)

-- Private definitions expressed by our library adapter retain the public
-- artifact identity of the pinned corelib definition. Do this only at
-- serialization: source resolution still uses the internal namespace.
publishedName :: QualName -> T.Text
publishedName (QualName ["core","native","poseidon_absorb"]) =
  "core::poseidon::_poseidon_hash_span_inner"
publishedName (QualName ("core":"native":f:rest))
  | f `elem` ["keccak_u256s_be_inputs", "keccak_u256s_le_inputs", "finalize_padding",
              "cairo_keccak", "compute_keccak_byte_array"] =
      nameText (QualName ("core":"keccak":f:rest))
publishedName q = nameText q

initialTables :: CairoTarget -> LProgram -> Tables
initialTables target (LProgram ds fns) =
  let ids = Map.fromList [(lfnName f, S.FunctionId i) | (f, i) <- zip fns [0 ..]]
      ns = S.Names mempty mempty (Map.fromList [(i, T.unpack (publishedName q)) | (q, i) <- Map.toList ids]) mempty mempty
  in Tables ds mempty mempty [] mempty [] ids ns target

-- | Resolve the reference shape of every output before inserting stack
-- stores. Registry construction requires declarations and signatures
-- only, independent of final statement IDs, ownership or branch layout.
referenceInfo :: LProgram -> Either FrontError (Map Op [[R.RefInfo]])
referenceInfo program = do
  (_,signatures) <- signatureInfo Set.empty program
  pure (fmap (map (map R.ovRef . R.brVars) . R.sigBranches) signatures)

-- | Specialise the operation table without emitting any statements.
-- The final IR checker can request the concrete layout of each live SSA
-- annotation, including copy snapshots and arrays with tuple layouts.
signatureInfo :: Set Ty -> LProgram -> Either FrontError (Map Ty S.TypeId,Map Op R.Signature)
signatureInfo annotations program@(LProgram _ fns) = do
  let ops (LBlock ss end) = [op | Invoke op _ _ <- ss] <> case end of
        EndMatch op _ _ -> [op]
        _ -> []
      used = Set.fromList [op | f <- fns, b <- Map.elems (lfnBlocks f), op <- ops b]
      collect = do
        signatures <- traverse (signature 0) fns
        ids <- traverse internOp (Map.fromSet id used)
        traverse_ internType annotations
        pure (signatures,ids)
  ((fs,ids),ts) <- runStateT collect (initialTables defaultCairoTarget program)
  let proto = S.Program (reverse (types ts)) (reverse (libs ts)) Seq.empty fs (names ts)
  registry <- either (lowError unknownSpan . decimal) pure (R.buildRegistry proto)
  let lookupSig i = case R.lookupLibfunc registry i of
        Just lib -> pure (R.lfSig lib)
        Nothing -> lowError unknownSpan "missing reference signature"
  (known ts,) <$> traverse lookupSig ids

-- | Decisions actually taken by the emitter. Keep pre-numbering names in
-- the LIR input, and the assignments to Sierra slots in a separate witness.
data FunctionLayout = FunctionLayout
  { blockRanges :: [(BlockId, Int, Int)]
  , variableSlots :: Map LVar S.VarId
  }

data Emission = Emission
  { typeSlots :: Map Ty S.TypeId
  , functionLayouts :: [FunctionLayout]
  }

generate :: CairoTarget -> LProgram -> Either FrontError S.Program
generate target = fmap fst . generateRecorded target

generateRecorded :: CairoTarget -> LProgram -> Either FrontError (S.Program, Emission)
generateRecorded target raw@(LProgram _ fns) = do
  ((fs, statements, layouts), ts) <- runStateT (foldM emit ([], Seq.empty, []) fns) (initialTables target raw)
  let program = S.Program (reverse (types ts)) (reverse (libs ts)) statements (reverse fs) (names ts)
  (ordered, indices) <- orderTypes program
  check ordered
  pure (ordered, Emission (Map.mapMaybe (`Map.lookup` indices) (known ts)) (reverse layouts))
  where
    emit (fs, stmts, layouts) f = do
      (fn, ss, layout) <- emitFunction (Seq.length stmts) f
      pure (fn : fs, stmts <> Seq.fromList ss, layout : layouts)

functionId :: QualName -> Gen S.FunctionId
functionId q = gets (Map.lookup q . functions) >>= maybe (lowError unknownSpan ("unknown function " <> nameText q)) pure

renderLong :: S.Names -> S.LongId -> String
renderLong ns (S.LongId n args) = if null args then n else n <> "<" <> intercalate ", " (map arg args) <> ">"
  where
    arg (S.ArgType t) = Map.findWithDefault "?" t (S.namesTypes ns)
    arg (S.ArgValue n') = show n'
    arg (S.ArgUserFunc f) = "user@" <> Map.findWithDefault "?" f (S.namesFunctions ns)
    arg (S.ArgUserType u) = "ut@" <> Map.findWithDefault "?" u (S.namesUserTypes ns)
    arg (S.ArgLibfunc l) = "lib@" <> Map.findWithDefault "?" l (S.namesLibfuncs ns)

intern :: S.LongId -> Maybe String -> S.TypeInfo -> Gen S.TypeId
intern long label info = gets (Map.lookup long . typeIds) >>= \case
  Just t -> pure t
  Nothing -> do
    t <- gets (S.TypeId . toInteger . Map.size . typeIds)
    ns <- gets names
    let label' = maybe (renderLong ns long) id label
    modify' $ \s -> s
      { typeIds = Map.insert long t (typeIds s)
      , types = S.TypeDecl t long (Just info) : types s
      , names = ns {S.namesTypes = Map.insert t label' (S.namesTypes ns)}
      }
    pure t

internType :: Ty -> Gen S.TypeId
internType = build Set.empty
  where
    build :: Set Ty -> Ty -> Gen S.TypeId
    build seen ty = gets (Map.lookup ty . known) >>= \case
      Just ref -> pure ref
      Nothing -> do
        when (Set.member ty seen || Set.size seen > 256)
          (outside unknownSpan ("recursive type layout " <> tyName ty))
        ds <- gets decls
        release <- gets profile
        let child = build (Set.insert ty seen)
            arg (GType t) = S.ArgType <$> child t
            arg (GConst (ConstInt n)) = pure (S.ArgValue n)
            arg _ = lowError unknownSpan "unresolved generic argument in Sierra"
            zero (Coupon _ _) = True
            zero (TySnapshot t) = zero t
            zero t = case members ds t of
              Just ts -> all zero ts
              Nothing -> False
            typeInfo
              | circuitType ty = S.TypeInfo False False False True
              | otherwise = S.TypeInfo True (sierraDrop ds ty) (sierraCopy ds ty) (zero ty)
        ref <- case ty of
          Coupon path gs -> do
            fn <- functionId (instantiate (QualName path) gs)
            intern (S.LongId "Coupon" [S.ArgUserFunc fn]) Nothing typeInfo
          TySnapshot t | sierraCopy ds t -> child t
          TySnapshot t -> do
            inner <- child t
            intern (S.LongId "Snapshot" [S.ArgType inner]) Nothing typeInfo
          TyFixedArray t k | k >= 0 && k <= 32767 -> child (TyTuple (replicate (fromInteger k) t))
          _ | Just (isEnum, fields) <- shape ds ty -> do
            args <- traverse (fmap S.ArgType . child . snd) fields
            ns <- gets names
            let (user, label) = case ty of
                  TyTuple [] -> ("Tuple", "Unit")
                  -- Legacy Sierra retained the Cairo tuple spelling for
                  -- the non-storable output types of circuit descriptors.
                  TyTuple _ | release == Cairo219 && circuitType ty -> ("Tuple", T.unpack (tyName ty))
                  TyTuple _ -> ("Tuple", renderLong ns (S.LongId "Tuple" args))
                  _ -> (T.unpack (tyName ty), T.unpack (tyName ty))
                u = userTypeId user
                long = S.LongId (if isEnum then "Enum" else "Struct") (S.ArgUserType u : args)
            modify' (\s -> s {names = ns {S.namesUserTypes = Map.insert u user (S.namesUserTypes ns)}})
            intern long (Just label) typeInfo
          TyCon q as -> do
            args <- traverse arg as
            let n = T.unpack (lastName q)
                info = case n of
                  "Const" -> S.TypeInfo False False False False
                  "Uninitialized" -> S.TypeInfo False True False (any zero (typedArgs as))
                  "GasReserve" -> S.TypeInfo True True False False
                  _ -> typeInfo
                -- Gate parameters keep their fully qualified Cairo
                -- identities, even when nested inside a Sierra type.
                label | circuitType ty && n /= "Circuit" = Just (T.unpack (tyName ty))
                      | otherwise = Nothing
            intern (S.LongId n args) label info
          _ -> lowError unknownSpan ("expected a closed layout, found " <> tyName ty)
        modify' (\s -> s {known = Map.insert ty ref (known s)})
        pure ref

internOp :: Op -> Gen S.LibfuncId
internOp (Op n args) = do
  let convert (Type t) = S.ArgType <$> internType t
      convert (Value i) = pure (S.ArgValue i)
      convert (UserFn q) = S.ArgUserFunc <$> functionId q
  long <- S.LongId (T.unpack n) <$> traverse convert args
  gets (Map.lookup long . libIds) >>= \case
    Just l -> pure l
    Nothing -> do
      l <- gets (S.LibfuncId . toInteger . Map.size . libIds)
      ns <- gets names
      modify' $ \s -> s
        { libIds = Map.insert long l (libIds s)
        , libs = S.LibfuncDecl l long : libs s
        , names = ns {S.namesLibfuncs = Map.insert l (renderLong ns long) (S.namesLibfuncs ns)}
        }
      pure l

var :: LVar -> S.VarId
var (LVar i) = S.VarId (toInteger i)

signature :: Int -> LFunction -> Gen S.Function
signature start f = do
  fid <- functionId (lfnName f)
  -- Some concrete types are implicit in a libfunc signature alone.
  traverse_ (internType . lvarTy) (lfnVars f)
  let param v = maybe (lowError unknownSpan "missing function parameter") (internType . lvarTy) (Map.lookup v (lfnVars f))
  params <- traverse param (lfnParams f)
  returns <- traverse internType (lfnReturns f)
  pure (S.Function fid params returns (zip (map var (lfnParams f)) params) start)

emitFunction :: Int -> LFunction -> Gen (S.Function, [S.Statement], FunctionLayout)
emitFunction start f = do
  sig <- signature start f
  let ordered = blockOrder f
      blocks = lfnBlocks f
      targets = Set.fromList [to | LBlock _ (EndMatch _ _ arms) <- Map.elems blocks, MatchArmL to _ <- arms]
      annotate b ss
        | b `Set.member` targets = Invoke (plain "branch_align") [] [] : ss
        | otherwise = ss
  chunks <- forM (zip ordered (map Just (drop 1 ordered) <> [Nothing])) $ \(b, next) -> do
    LBlock ss end <- maybe (lowError unknownSpan "missing destination block") pure (Map.lookup b blocks)
    let jump = case end of EndGoto to _ -> next /= Just to; _ -> True
    pure (b, annotate b ss, if jump then Just end else Nothing)
  let offsets = scanl (+) start [length ss + maybe 0 (const 1) e | (_, ss, e) <- chunks]
      starts = Map.fromList (zip ordered offsets)
      target b = maybe (lowError unknownSpan "undefined branch label") (pure . S.ToStatement) (Map.lookup b starts)
      invoke op ins bs = do
        l <- internOp op
        pure (S.Invoke (S.Invocation l (map var ins) bs))
      stmt (Invoke op ins outs) = invoke op ins [S.BranchInfo S.Fallthrough (map var outs)]
      emitEnd (EndReturn vs) = pure (S.Return (map var vs))
      emitEnd (EndGoto to _) = do
        dst <- target to
        invoke (plain "jump") [] [S.BranchInfo dst []]
      emitEnd (EndMatch op ins arms) = do
        bs <- forM (zip [0 :: Int ..] arms) $ \(i, MatchArmL to vs) -> do
          dst <- if i == 0 then pure S.Fallthrough else target to
          pure (S.BranchInfo dst (map var vs))
        invoke op ins bs
  code <- fmap concat $ forM chunks $ \(_, ss, e) -> (<>) <$> traverse stmt ss <*> traverse emitEnd (maybe [] pure e)
  let -- Reserve both identifiers of a local before emitting its prologue.
      slots = Map.fromList [(slot,v) | (_,ss,_) <- chunks
                        , Invoke (Op "store_local" _) [slot,_] [v] <- ss]
      reserved = concat [[var v,var slot] | (_,ss,_) <- chunks
                         , Invoke (Op "alloc_local" _) [] [slot] <- ss
                         , Just v <- [Map.lookup slot slots]]
      (parameters,statements,mapping) = renumber (map var (lfnParams f)) reserved code
      toLVar (S.VarId i) = LVar (fromInteger i)
      layout = FunctionLayout (zip3 ordered offsets (drop 1 offsets)) (Map.mapKeysMonotonic toLVar mapping)
  pure (sig {S.fnParams = zip parameters (S.fnParamTypes sig)}, statements, layout)

-- | Verify the generated SSA by replaying the linear variable environment.
-- This checks signature arity, types, branch joins, and that every variable
-- has been consumed at each return.
check :: S.Program -> Either FrontError ()
check p = do
  registry <- either (lowError unknownSpan . decimal) pure (R.buildRegistry p)
  let entry f = (S.fnEntry f, (Map.fromList (S.fnParams f), S.fnRetTypes f))
      errorAt pc msg = lowError unknownSpan ("Sierra statement " <> decimal pc <> ": " <> msg)
      step pending (pc, statement) = do
        (env, results) <- maybe (errorAt pc "unreachable") pure (Map.lookup pc pending)
        let rest = Map.delete pc pending
            takeOne (ts, vs) v = case Map.lookup v vs of
              Nothing -> errorAt pc ("missing value " <> decimal v)
              Just t -> pure (ts <> [t], Map.delete v vs)
            consume = foldM takeOne ([], env)
        case statement of
          S.Return vs -> do
            (actual, remain) <- consume vs
            unless (actual == results && Map.null remain) (errorAt pc ("bad return " <> decimal (actual, results, remain)))
            pure rest
          S.Invoke (S.Invocation l args branches) -> do
            sig <- maybe (errorAt pc "missing signature") (pure . R.lfSig) (R.lookupLibfunc registry l)
            (actual, remain) <- consume args
            unless (actual == R.sigParams sig && length branches == length (R.sigBranches sig))
              (errorAt pc (T.pack (S.libfuncName p l) <> " inputs " <> decimal actual <> " expected " <> decimal (R.sigParams sig)))
            let join acc (br, expected) = do
                  let outs = S.biResults br
                      ts = map R.ovType (R.brVars expected)
                      after = Map.fromList (zip outs ts) <> remain
                      dest = S.nextStatement pc (S.biTarget br)
                  unless (length outs == length ts && Map.size after == length ts + Map.size remain)
                    (errorAt pc ("wrong result binding for " <> T.pack (S.libfuncName p l)))
                  forM_ (Map.lookup dest acc) $ \existing -> unless (existing == (after, results)) (errorAt pc "incompatible branch environments")
                  pure (Map.insert dest (after, results) acc)
            foldM join rest (zip branches (R.sigBranches sig))
  unused <- foldM step (Map.fromList (map entry (S.progFunctions p))) (zip [0 ..] (foldr (:) [] (S.progStatements p)))
  unless (Map.null unused) (lowError unknownSpan "branch outside the program")

-- | The order of declarations in cairo-lang-sierra-generator 2.19.6 is
-- derived from the specialised signatures in order of use, then function
-- signatures. Types whose size depends on their arguments require those
-- arguments first. A fixed-size wrapper may precede its element type.
-- The worklist removes its first element by moving the last one into its
-- place. Retaining the same traversal also makes our numbering deterministic.
data DeclarationOrder = DeclarationOrder
  { waiting :: Seq.Seq S.TypeId
  , queued :: Set S.TypeId
  , emitted :: Set S.TypeId
  , done :: [S.TypeDecl]
  }

orderTypes :: S.Program -> Either FrontError (S.Program, Map S.TypeId S.TypeId)
orderTypes p = do
  registry <- either (lowError unknownSpan . decimal) pure (R.buildRegistry p)
  let needed decl = do
        lib <- maybe (lowError unknownSpan "unknown declaration") pure (R.lookupLibfunc registry (S.ldId decl))
        let sig = R.lfSig lib
        pure (R.sigParams sig <> concatMap (map R.ovType . R.brVars) (R.sigBranches sig)
             <> dependencies (S.ldLong decl))
  uses <- concat <$> traverse needed (S.progLibfuncs p)
  let signatures = concatMap (\fn -> S.fnParamTypes fn <> S.fnRetTypes fn) (S.progFunctions p)
      initial = foldl' enqueue (DeclarationOrder Seq.empty Set.empty Set.empty []) (uses <> signatures)
  decls' <- visit initial
  let mapping = Map.fromList (zip (map S.tdId decls') (map S.TypeId [0 ..]))
      -- A dangling type reference stays outside the allocated range and
      -- fails registry replay. It cannot become an unrelated valid type.
      replace t = Map.findWithDefault (S.TypeId (-1)) t mapping
      args (S.ArgType ty) = S.ArgType (replace ty)
      args a = a
      long (S.LongId n as) = S.LongId n (map args as)
      typeDecl (S.TypeDecl i l info) = S.TypeDecl (replace i) (long l) info
      libDecl (S.LibfuncDecl i l) = S.LibfuncDecl i (long l)
      function f = f { S.fnParamTypes = map replace (S.fnParamTypes f)
                     , S.fnRetTypes = map replace (S.fnRetTypes f)
                     , S.fnParams = map (fmap replace) (S.fnParams f) }
      ns = S.progNames p
      labels = Map.fromList [(new,name) | (old,new) <- Map.toList mapping, Just name <- [Map.lookup old (S.namesTypes ns)]]
  pure (p { S.progTypes = map typeDecl decls'
         , S.progLibfuncs = map libDecl (S.progLibfuncs p)
         , S.progFunctions = map function (S.progFunctions p)
         , S.progNames = ns {S.namesTypes = labels} }, mapping)
  where
    table = Map.fromList [(S.tdId d,d) | d <- S.progTypes p]
    dependencies long = [t | S.ArgType t <- S.longArgs long]
    enqueue state t
      | Set.member t (queued state) = state
      | otherwise = state {waiting = waiting state Seq.|> t, queued = Set.insert t (queued state)}
    visit state = case Seq.viewl (waiting state) of
      Seq.EmptyL -> pure (reverse (done state))
      t Seq.:< rest ->
        let pending = case Seq.viewr rest of
              Seq.EmptyR -> Seq.empty
              xs Seq.:> x -> x Seq.<| xs
            state' = state {waiting = pending, queued = Set.delete t (queued state)}
        in declare state' t >>= visit
    declare state ty
      | Set.member ty (emitted state) = pure state
      | Just decl <- Map.lookup ty table = do
          let children = dependencies (S.tdLong decl)
              marked = state {emitted = Set.insert ty (emitted state)}
              depends = S.longGeneric (S.tdLong decl) `elem` ["Struct","Enum","Snapshot","Uninitialized","NonZero"]
          state' <- if depends then foldM declare marked children else pure (foldl' enqueue marked children)
          pure state' {done = decl : done state'}
      | otherwise = lowError unknownSpan ("missing type " <> decimal ty)

-- Allocate function-local Sierra identifiers in first-appearance order.
-- The ownership pass may introduce a dup before its original consumer.
renumber :: [S.VarId] -> [S.VarId] -> [S.Statement] -> ([S.VarId],[S.Statement],Map S.VarId S.VarId)
renumber params reserved code = (map use params,map statement code,mapping)
  where
    variables (S.Return vs) = vs
    variables (S.Invoke (S.Invocation _ vs branches)) = vs <> concatMap S.biResults branches
    add table v
      | Map.member v table = table
      | otherwise = Map.insert v (S.VarId (toInteger (Map.size table))) table
    mapping = foldl' add Map.empty (params <> reserved <> concatMap variables code)
    use v = Map.findWithDefault v v mapping
    branch (S.BranchInfo dest vs) = S.BranchInfo dest (map use vs)
    statement (S.Return vs) = S.Return (map use vs)
    statement (S.Invoke (S.Invocation l vs branches)) =
      S.Invoke (S.Invocation l (map use vs) (map branch branches))
