-- | Serialize the post-placement program before variable numbering. A
-- block's statements and terminator come from 'LProgram', never from
-- splitting the emitted Sierra. Only the companion certificate contains
-- placement ranges and the map from lowered names to Sierra slots.
module HairyCairo.Front.Lir (Recorded (..), lirDocuments, exportedFunctions) where

import Control.Monad (forM, unless)
import Data.Aeson (Value, object, (.=))
import Data.List (find)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core (QualName, Ty)
import HairyCairo.Front.Diagnostic (FrontError, lowError)
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Sierra (Emission (..), FunctionLayout (..), publishedName)
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Types (tyName, unknownSpan)
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program qualified as S
import HairyCairo.Sierra.Target (CairoTarget, targetVersion)

-- | Both artifacts are generated lazily only on request. The CLI adds
-- digests after serializing the exact bytes it is about to publish.
data Recorded = Recorded CairoTarget Bool [QualName] LProgram Emission S.Program

-- | The functions that the source makes callable from outside the program.
exportedFunctions :: Recorded -> Set S.FunctionId
exportedFunctions (Recorded _ _ roots (LProgram _ fns) _ program) =
  Set.fromList [S.fnId f | (l,f) <- zip fns (S.progFunctions program), lfnName l `elem` roots]

type Checked a = Either FrontError a

varId :: LVar -> Int
varId (LVar i) = i

blockId :: BlockId -> Int
blockId (BlockId i) = i

typeId :: S.TypeId -> Integer
typeId (S.TypeId i) = i

sourceRange :: Span -> [Int]
sourceRange (Span lo hi) = [lo,hi]

argument :: S.GenericArg -> (Text,Integer)
argument = \case
  S.ArgType t -> ("type",typeId t)
  S.ArgValue x -> ("value",x)
  S.ArgUserFunc (S.FunctionId i) -> ("function",i)
  S.ArgUserType (S.UserTypeId i) -> ("user",i)
  S.ArgLibfunc (S.LibfuncId i) -> ("libfunc",i)

-- Bounds are closed at both ends, just like BoundedInt<L,H>. No
-- interval claims are attached to opaque layouts, pointers or enums.
representation :: S.LongId -> Value
representation (S.LongId name args) = case (name,args) of
  ("felt252",[]) -> tag "Felt252"
  ("BoundedInt",[S.ArgValue lo,S.ArgValue hi]) -> interval "Bounded" lo hi
  ("Struct",[S.ArgUserType u,S.ArgType _,S.ArgType _])
    | u == userTypeId "core::integer::u256" -> tag "U256Limbs"
  (_,[]) | Just w <- lookup name unsigned -> interval "UInt" 0 (2 ^ w - 1)
         | Just w <- lookup name signed ->
             let edge = 2 ^ (w - 1)
             in interval "SInt" (-edge) (edge - 1)
  _ -> tag "Opaque"
  where
    unsigned = [("u" <> show w,w) | w <- [8,16,32,64,128 :: Int]]
    signed = [("i" <> show w,w) | w <- [8,16,32,64,128 :: Int]]
    tag :: Text -> Value
    tag k = object ["kind" .= k]
    interval :: Text -> Integer -> Integer -> Value
    interval k lo hi = object ["kind" .= k,"lo" .= lo,"hi" .= hi]

-- A type is a resolved concrete layout. Different source types can
-- share it (e.g. a snapshot of a copyable value).
typeRow :: S.TypeDecl -> Checked Value
typeRow (S.TypeDecl t long (Just (S.TypeInfo st dr cp z))) =
  pure $ object
    [ "id" .= typeId t, "name" .= S.longGeneric long
    , "args" .= map argument (S.longArgs long), "repr" .= representation long
    , "properties" .= [st,dr,cp,z] ]
typeRow _ = lowError unknownSpan "missing concrete layout properties"

-- Each instruction class has just one reason at this boundary. Stack
-- addresses and exact AP deltas belong to the downstream code generator.
reason :: Text -> Maybe Text
reason = \case
  "store_temp" -> Just "materialize"
  "store_local" -> Just "write-slot"
  "alloc_local" -> Just "reserve-slot"
  "finalize_locals" -> Just "seal-frame"
  "rename" -> Just "rebind"
  "dup" -> Just "share"
  "drop" -> Just "release"
  "snapshot_take" -> Just "snapshot"
  "revoke_ap_tracking" -> Just "forget-ap"
  "disable_ap_tracking" -> Just "suspend-ap"
  "enable_ap_tracking" -> Just "resume-ap"
  "branch_align" -> Just "match-target"
  "jump" -> Just "nonadjacent-edge"
  _ -> Nothing

function :: Map Ty S.TypeId -> Map QualName Int -> Int -> LFunction -> FunctionLayout
         -> Checked (Value,Value)
function types functions index fn layout = do
  let infos = lfnVars fn
      missing msg = lowError unknownSpan ("LIR witness: " <> msg)
      info v = maybe (missing "missing variable") pure (Map.lookup v infos)
      ty t = maybe (missing ("unretained type " <> tyName t)) (pure . typeId) (Map.lookup t types)
      generic (Type t) = S.ArgType . S.TypeId <$> ty t
      generic (Value n) = pure (S.ArgValue n)
      generic (UserFn q) = maybe (missing "unknown callee")
        (pure . S.ArgUserFunc . S.FunctionId . toInteger) (Map.lookup q functions)
      operation (Op name args) = do
        gs <- traverse generic args
        pure (object ["name" .= name,"args" .= map argument gs])
      -- The flat IR carries spans on bindings, not instructions. Prefer
      -- the result's range, then the first available operand's range.
      located vs = sourceRange <$> find (/= unknownSpan)
        [lvarSpan i | v <- vs, Just i <- [Map.lookup v infos]]
      statement (Invoke op ins outs) = do
        o <- operation op
        pure $ object ["op" .= o,"inputs" .= map varId ins,"outputs" .= map varId outs,
                       "span" .= located (outs <> ins)]
      arm (MatchArmL to vs) = object ["to" .= blockId to,"outputs" .= map varId vs]
      ending (EndReturn vs) = pure $ object
        ["kind" .= ("return" :: Text),"inputs" .= map varId vs,"span" .= located vs]
      ending (EndGoto to []) = pure $ object ["kind" .= ("goto" :: Text),"to" .= blockId to]
      ending (EndGoto _ _) = missing "nonempty remapping after placement"
      ending (EndMatch op ins arms) = do
        o <- operation op
        pure $ object ["kind" .= ("match" :: Text),"op" .= o,"inputs" .= map varId ins,
                       "arms" .= map arm arms,"span" .= located ins]
      targets = Map.fromList [(b,()) | LBlock _ (EndMatch _ _ arms) <- Map.elems (lfnBlocks fn),
                                    MatchArmL b _ <- arms]
      names = Map.toAscList (variableSlots layout)
      decision (pc,name) = (\why -> object ["at" .= pc,"op" .= name,"reason" .= why]) <$> reason name
  vars <- forM names $ \(v,_) -> do
    LVarInfo t sp <- info v
    layoutId <- ty t
    pure $ object ["id" .= varId v,"type" .= layoutId,"span" .= sourceRange sp]
  rets <- traverse ty (lfnReturns fn)
  blocks <- forM (blockRanges layout) $ \(bid,start,stop) -> do
    LBlock stmts end <- maybe (missing "missing block") pure (Map.lookup bid (lfnBlocks fn))
    ss <- traverse statement stmts
    e <- ending end
    let align = ["branch_align" | Map.member bid targets]
        body = align <> [n | Invoke (Op n _) _ _ <- stmts]
        tailOp = case end of
          EndGoto _ _ -> ["jump" | stop > start + length body]
          EndMatch (Op n _) _ _ -> [n]
          EndReturn _ -> []
        marks = mapMaybe decision (zip [start ..] (body <> tailOp))
    pure (object ["id" .= blockId bid,"statements" .= ss,"end" .= e],
          object ["id" .= blockId bid,"start" .= start,"stop" .= stop,"decisions" .= marks])
  pure (object ["id" .= index,"name" .= publishedName (lfnName fn),"entry" .= blockId (lfnEntry fn),
                "params" .= map varId (lfnParams fn),"returns" .= rets,
                "variables" .= vars,"blocks" .= map fst blocks],
        object ["id" .= index,"variables" .= [(varId v,k) | (v,S.VarId k) <- names],
                "blocks" .= map snd blocks])

lirDocuments :: Recorded -> Checked (Value, Text -> Text -> Value)
lirDocuments (Recorded target gas _ (LProgram _ fns) emission program) = do
  let layouts = functionLayouts emission
      ids = Map.fromList [(lfnName f,i) | (i,f) <- zip [0..] fns]
      header = ["upstream" .= ("cairo-lang-" <> targetVersion target),"metered" .= gas]
  unless (length layouts == length fns && Map.size ids == length fns)
    (lowError unknownSpan "inconsistent function layout table")
  ts <- traverse typeRow (S.progTypes program)
  pairs <- sequence [function (typeSlots emission) ids i fn layout | (i,fn,layout) <- zip3 [0..] fns layouts]
  let doc = object (header <> ["format" .= ("hc-lir/placed/v1" :: Text),"types" .= ts,"functions" .= map fst pairs])
      cert input output = object (header <>
        ["format" .= ("hc-cert/lir-sierra/v1" :: Text),"lir_sha256" .= input,
         "sierra_sha256" .= output,"functions" .= map snd pairs])
  pure (doc,cert)
