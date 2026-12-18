-- | Generate a version-1 Sierra program directly from linear SSA. Concrete
-- types are interned by long id after their dependencies. The last check
-- independently specialises every invocation with hc-sierra's registry.
module HairyCairo.Front.Sierra (generate) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Monad.State.Strict (StateT, gets, modify', runStateT)
import Data.Foldable (traverse_)
import Data.List (intercalate)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as T
import HairyCairo.Front.Core (ConstValue (..), GenericArgC (..), QualName, Ty (..), TypeDecl)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Types
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program qualified as S
import HairyCairo.Sierra.Registry qualified as R

data Tables = Tables
  { decls :: Map QualName TypeDecl
  , typeIds :: Map S.LongId S.TypeId
  , known :: Map Ty S.TypeId
  , types :: [S.TypeDecl]
  , libIds :: Map S.LongId S.LibfuncId
  , libs :: [S.LibfuncDecl]
  , functions :: Map QualName S.FunctionId
  , names :: S.Names
  }

type Gen = StateT Tables (Either FrontError)

generate :: LProgram -> Either FrontError S.Program
generate (LProgram ds fns) = do
  let ids = Map.fromList [(lfnName f, S.FunctionId i) | (f, i) <- zip fns [0 ..]]
      ns = S.Names mempty mempty (Map.fromList [(i, T.unpack (nameText q)) | (q, i) <- Map.toList ids]) mempty mempty
      initTables = Tables ds mempty mempty [] mempty [] ids ns
  ((fs, statements), ts) <- runStateT (foldM emit ([], Seq.empty) fns) initTables
  let program = S.Program (reverse (types ts)) (reverse (libs ts)) statements (reverse fs) (names ts)
  check program
  pure program
  where
    emit (fs, stmts) f = do
      (fn, ss) <- emitFunction (Seq.length stmts) f
      pure (fn : fs, stmts <> Seq.fromList ss)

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
        let child = build (Set.insert ty seen)
            arg (GType t) = S.ArgType <$> child t
            arg (GConst (ConstInt n)) = pure (S.ArgValue n)
            arg _ = lowError unknownSpan "unresolved generic argument in Sierra"
            zero t = case members ds t of
              Just ts -> all zero ts
              Nothing -> False
            typeInfo
              | circuitType ty = S.TypeInfo False False False True
              | otherwise = S.TypeInfo True (sierraDrop ds ty) (sierraCopy ds ty) (zero ty)
        ref <- case ty of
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
            intern (S.LongId n args) Nothing info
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

emitFunction :: Int -> LFunction -> Gen (S.Function, [S.Statement])
emitFunction start f = do
  fid <- functionId (lfnName f)
  -- Some concrete types are implicit in a libfunc signature alone.
  traverse_ (internType . lvarTy) (lfnVars f)
  let param v = maybe (lowError unknownSpan "missing function parameter") (internType . lvarTy) (Map.lookup v (lfnVars f))
  params <- traverse param (lfnParams f)
  returns <- traverse internType (lfnReturns f)
  let fn = S.Function fid params returns (zip (map var (lfnParams f)) params) start
      ordered = blockOrder f
      blocks = lfnBlocks f
      targets = Set.fromList [to | LBlock _ (EndMatch _ _ arms) <- Map.elems blocks, MatchArmL to _ <- arms]
      unstable (Invoke (Op n _) _ _) = n `elem` ["function_call", "revoke_ap_tracking", "felt252_dict_squash"]
      untracked = any (any unstable . lblockStmts) blocks
      annotate b ss
        | b == lfnEntry f && untracked =
            let local (Invoke (Op n _) _ _) = n `elem` ["alloc_local", "finalize_locals", "drop"]
                (pre, body) = span local ss
            in pre <> [Invoke (plain "disable_ap_tracking") [] []] <> body
        | b `Set.member` targets = Invoke (plain "branch_align") [] [] : ss
        | otherwise = ss
  chunks <- forM (zip ordered (map Just (drop 1 ordered) <> [Nothing])) $ \(b, next) -> do
    LBlock ss end <- maybe (lowError unknownSpan "missing destination block") pure (Map.lookup b blocks)
    let jump = case end of EndGoto to _ -> next /= Just to; _ -> True
    pure (b, annotate b ss, if jump then Just end else Nothing)
  let starts = Map.fromList (zip ordered (scanl (+) start [length ss + maybe 0 (const 1) e | (_, ss, e) <- chunks]))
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
  pure (fn, code)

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
