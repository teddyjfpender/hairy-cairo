-- | Expand Serde and borrowed PartialEq after monomorphisation. Generated
-- helpers use ordinary Core calls and loops. In particular, decoding an array
-- consumes its input incrementally, and every failing child returns None
-- through the same reference ABI as a handwritten decoder.
module HairyCairo.Front.Derive (derive) where

import Control.Monad (unless, when)
import Control.Monad.State.Strict (StateT, gets, modify', runStateT)
import Data.List (foldl')
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Mono (calls, mapChildren)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Types

data Method = Write | WriteArray | Read | ReadArray | Compare
  deriving stock (Eq, Ord)

type Derive = StateT (Set (Method, Ty), [FnDecl]) (Either FrontError)

derive :: Program -> Either FrontError Program
derive prog = do
  (fs, (_, generated)) <- runStateT (traverse rewrite (progFns prog)) (Set.empty, [])
  -- A single borrowed comparison can share the caller's short-circuit
  -- continuations. Keeping a separate call charges a second stack frame.
  -- Preserve normal cost-based decisions for shared helpers. The inliner
  -- still enforces its cycle, expansion and effect checks.
  let uses = Map.fromListWith (+) [(q,1 :: Int) | f <- fs <> generated, q <- calls (fnBody f)]
      policy f | fnInline f == InlineHint && Map.lookup (fnName f) uses /= Just 1 =
                   f {fnInline = InlineDefault}
               | otherwise = f
  pure prog {progFns = fs <> map policy (reverse generated)}
  where
    rewrite fn = do
      body <- visit (fnBody fn)
      pure fn {fnBody = body}
    visit :: Expr -> Derive Expr
    visit expr = do
      e@(Expr ret s kind) <- mapChildren visit expr
      let call method t xs = do
            let name = case method of
                  Write -> "serialize"
                  WriteArray -> "serialize_array_helper"
                  Read -> "deserialize"
                  ReadArray -> "deserialize_array_helper"
                  Compare -> "eq"
                trait = case method of Compare -> "PartialEq"; _ -> "Serde"
                q = instantiate (QualName ["core", "derived", name]) [GType t]
            seen <- gets fst
            unless (Set.member (method,t) seen) $ do
              when (Set.size seen >= 4096) (outside s "unbounded derived impl recursion")
              case t of
                TyCon n _ | Just traits <- Map.lookup n (progDerives prog), Set.notMember trait traits ->
                  semError s ("missing " <> trait <> "<" <> tyName t <> ">")
                _ -> pure ()
              modify' (\(xs',fs) -> (Set.insert (method,t) xs',fs))
              body <- build prog s method t q >>= rewrite
              modify' (\(xs',fs) -> (xs',body : fs))
            pure e {exprKind = ECall (CallFn q []) xs}
      case (kind,ret) of
        (EIntrinsic "serialize" _ xs@[x,_],_) -> call Write (peel (exprTy x)) xs
        (EIntrinsic "serialize_array_helper" _ xs@[x,_],_) -> call WriteArray (exprTy x) xs
        (EIntrinsic "deserialize" _ xs,App "Option" t) -> call Read t xs
        (EIntrinsic "deserialize_array_helper" _ xs,App "Option" t) -> call ReadArray t xs
        (EIntrinsic op _ xs@[x,_],_) | op `elem` ["eq","ne"], needsBorrow (exprTy x) -> do
          let borrow v = case exprTy v of TySnapshot _ -> v; u -> Expr (TySnapshot u) s (ESnapshot v)
          test <- call Compare (peel (exprTy x)) (map borrow xs)
          pure (if op == "eq" then test else Expr bool s (EIntrinsic "not" [] [test]))
        _ -> pure e
    needsBorrow = not . directComparison prog

-- Sierra can duplicate structs made of duplicable fields, whereas a
-- source implementation of PartialEq may only borrow a non-Copy struct.
-- The generated helper and its caller must agree on the base case.
directComparison :: Program -> Ty -> Bool
directComparison _ (TySnapshot _) = False
directComparison _ (App "Option" _) = False
directComparison _ (App2 "Result" _ _) = False
-- A derived struct comparison is an ordered chain of short-circuit
-- comparisons, even when every member is duplicable. Keep its borrowed
-- operands available until the first unequal member.
directComparison prog (TyCon q _)
  | Just traits <- Map.lookup q (progDerives prog), Set.member "PartialEq" traits = False
directComparison prog t = copyable prog t && sierraCopy (progTypes prog) t && nameOf t /= "Span"

build :: Program -> Span -> Method -> Ty -> QualName -> Derive FnDecl
build prog s method t q = do
  let input i u = Param (VarId i) u False
      mutable i u = Param (VarId i) u True
      hint = if method == Compare then InlineHint else InlineDefault
      fn ps ret = FnDecl q [] [] ps [] Map.empty ret [] False hint
      bad :: Derive a
      bad = outside s ("cannot derive method for " <> tyName t)
      go = case method of
        Write -> fn [input 0 (TySnapshot t), mutable 1 (array felt)] unit <$> write bad
        WriteArray -> case t of
          App "Span" u -> pure (fn [input 0 t, mutable 1 (array felt)] unit (writeArray u))
          _ -> bad
        Read -> fn [mutable 1 (App "Span" felt)] (option t) <$> readValue bad
        ReadArray -> case t of
          App "Array" u -> pure (fn [mutable 1 (App "Span" felt),input 2 t,input 3 felt]
                                    (option t) (readArray u))
          _ -> bad
        Compare -> fn [input 0 (TySnapshot t),input 1 (TySnapshot t)] bool <$> compareValue bad
  go
  where
    ident u i = Expr u s (EVar (VarId i))
    ref u i = Expr u s (ERef (VarId i))
    op :: Text -> Ty -> [Expr] -> Expr
    op n u = Expr u s . EIntrinsic n []
    lit u n = Expr u s (ELit n)
    empty = Expr unit s (ETuple [])
    constructor u idx v = Expr u s (EEnumVariant (QualName [nameOf u]) idx v)
    truth b = constructor bool (if b then 1 else 0) empty
    variant u i pat = PVariant (QualName [nameOf u]) i pat
    branch u x y z = Expr u s (EIf x y z)
    match u a arms = Expr u s (EMatch a arms)
    seqE a b = Expr (exprTy b) s (ESeq a b)
    bind i a b = Expr (exprTy b) s (ELet (PBind (VarId i)) a b)
    snap i = ident (TySnapshot t) i
    get i u k = Expr (TySnapshot u) s (EMember (snap i) k)
    desnap u = Expr u s . EDesnap
    pop u i = op "span_pop_front" (option (TySnapshot u)) [ref (App "Span" u) i]
    toSpan u i = case t of
      App "Array" _ -> op "span" (App "Span" u) [snap i]
      _ -> desnap (App "Span" u) (snap i)
    fields = shape (progTypes prog) t
    each xs f = zipWith f [0 ..] (map snd xs)
    scalar = t `elem` [felt,Named "EthAddress"]
      || nameOf t `elem` ["bytes31","ContractAddress","ClassHash","StorageAddress","BoundedInt"]
      || case integerWidth t of Just (_,w) -> w <= 128; _ -> False
    -- core::array::serialize_array_helper owns its input cursor. Only
    -- the destination crosses the function boundary by reference. Using
    -- a captured loop cursor here adds two spurious cells to both the
    -- normal return and the guaranteed size of the panic result.
    emitArray view = op "serialize_array_helper" unit [view,ref (array felt) 1]
    writeArray u =
      let push = op "serialize" unit [ident (TySnapshot u) 2,ref (array felt) 1]
          next = emitArray (ident t 0)
      in match unit (pop u 0)
          [ MatchArmC (variant (option (TySnapshot u)) 0 (PBind (VarId 2))) (seqE push next)
          , MatchArmC PWild (Expr never s (EReturn empty)) ]
    write bad = case t of
      App n u | n `elem` ["Array","Span"] ->
        let view = toSpan u 0
            len = op "array_len" usize [if n == "Array" then snap 0 else view]
        in pure (seqE (append (op "into" felt [len])) (emitArray view))
      _ | scalar -> pure (append (op "into" felt [desnap t (snap 0)]))
        | Just (False,fs) <- fields ->
            pure (foldr seqE empty (each fs (\i u -> serialize (get 0 u i))))
        | Just (True,fs) <- fields ->
            let arm i u = MatchArmC (variant t i (PBind (VarId 2)))
                          (seqE (append (lit felt (toInteger i))) (serialize (ident (TySnapshot u) 2)))
            in pure (match unit (snap 0) (each fs arm))
        | otherwise -> bad
      where
        append x = op "array_append" unit [ref (array felt) 1,x]
        serialize x = op "serialize" unit [x,ref (array felt) 1]
    -- Keep the same function boundary as core::array: a checked header
    -- followed by one paying tail-recursive call per element (including
    -- the terminating zero). Only the input span is returned by reference.
    serialized = ref (App "Span" felt) 1
    some = constructor (option t) 0
    none = constructor (option t) 1 empty
    withSome u i x body = match (option t) x
      [ MatchArmC (variant (option u) 0 (PBind (VarId i))) (body (ident u i))
      , MatchArmC PWild none ]
    withWord i body = withSome (TySnapshot felt) i (pop felt 1) (body . desnap felt)
    child u i = withSome u i (op "deserialize" (option u) [serialized])
    arrayBody u arr count =
      op "deserialize_array_helper" (option (array u)) [serialized,arr,count]
    readArray u =
      let arr = ident t 2
          count = ident felt 3
          more item = seqE (op "array_append" unit [ref t 2,item])
                       (arrayBody u arr (op "sub" felt [count,lit felt 1]))
      in branch (option t) (op "eq" bool [count,lit felt 0]) (some arr) (child u 4 more)
    -- Short-circuit the *rest* of a derived reader, never the surrounding
    -- caller. Each None preserves the cursor after the last attempted read.
    -- This makes these methods ordinary, hygienically inlinable expressions.
    readValue bad = case t of
      -- Only a span of felts checks the length as a u32 and slices in
      -- place. Neither failed slice advances past the consumed header.
      App "Span" u | u == felt ->
        let input = ident t 1
            len = op "array_len" usize [input]
            slice a b = op "array_try_slice" (option t) [input,a,b]
        in pure $ withWord 2 $ \word ->
             withSome usize 3 (op "try_into" (option usize) [word]) $ \count ->
             withSome t 4 (slice (lit usize 0) count) $ \prefix ->
             withSome usize 5 (op "checked_sub" (option usize) [len,count]) $ \rest ->
             withSome t 6 (slice count rest) $ \suffix ->
             seqE (Expr unit s (EAssign (VarId 1) suffix)) (some prefix)
      -- Other collections use a field-element counter. Invalid lengths
      -- consume as much input as their element decoders permit.
      App n u | n `elem` ["Array","Span"] -> pure $ withWord 2 $ \count ->
        let inner = arrayBody u (op "array_new" (array u) []) count
        in if n == "Array" then inner else withSome (array u) 3 inner $ \arr ->
             some (op "span" t [Expr (TySnapshot (array u)) s (ESnapshot arr)])
      -- ByteArray's partial word must fit the declared byte count.
      -- Consume all three fields before checking this invariant.
      Named "ByteArray" ->
        let wordsTy = array (Named "bytes31")
            lenTy = bounded 0 30
            dataWords = ident wordsTy 4
            pending = ident felt 5
            size = ident lenTy 6
            size32 = op "upcast" usize [size]
            word = op "into" (uint 256) [pending]
            bound = match (uint 256) size32
              ([MatchArmC (PLit n) (lit (uint 256) (256 ^ n)) | n <- [0..29]] <>
               [MatchArmC PWild (lit (uint 256) (256 ^ (30 :: Int)))])
            valid = op "lt" bool [word,bound]
            value = Expr t s (ETuple [dataWords,pending,size])
        in pure $ child wordsTy 4 $ \_ -> child felt 5 $ \_ -> child lenTy 6 $ \_ ->
             branch (option t) valid (some value) none
      Named "felt252" -> pure (withWord 2 some)
      Named "bool" -> pure $ withWord 2 $ \word -> some (op "ne" bool [word,lit felt 0])
      _ | scalar -> pure $ withWord 2 $ \word -> op "try_into" (option t) [word]
        | Just (False,fs) <- fields ->
            let consume _ [] vs = some (Expr t s (ETuple (reverse vs)))
                consume i ((_,u):rest) vs = child u i $ \v -> consume (i+1) rest (v:vs)
            in pure (consume 2 fs [])
        | Just (True,fs) <- fields ->
            let arm i u = MatchArmC (PLit (toInteger i)) (child u 3 (some . constructor t i))
            in pure $ withWord 2 $ \word -> match (option t) word (each fs arm <> [MatchArmC PWild none])
        | otherwise -> bad
    compareValue bad = case t of
      App n u | n `elem` ["Array","Span"] ->
        let len i = op "array_len" usize [ident (App "Span" u) i]
            val i = ident (TySnapshot u) i
            eq = same (val 4) (val 5)
            done b = Expr never s (EBreak (Just (truth b)))
            compareNext = bind 5 (op "unwrap" (TySnapshot u) [pop u 3])
                            (branch unit eq empty (done False))
            body = match unit (pop u 2)
              [ MatchArmC (variant (option u) 0 (PBind (VarId 4))) compareNext
              , MatchArmC PWild (done True)]
        in pure $ bind 2 (toSpan u 0) $ bind 3 (toSpan u 1) $
             branch bool (op "ne" bool [len 2,len 3]) (truth False) (Expr bool s (ELoop body))
      _ | directComparison prog t ->
            pure (same (desnap t (snap 0)) (desnap t (snap 1)))
        | Just (False,fs) <- fields ->
            let checks = each fs (\i u -> same (get 0 u i) (get 1 u i))
                both [] = truth True
                -- The derive plugin emits an infix chain of &&. Keep
                -- the parser's left association so the earlier failing
                -- fields share a continuation before a fallible call.
                both (a:rest) = foldl' (\lhs rhs -> branch bool lhs rhs (truth False)) a rest
            in pure (both checks)
        | Just (True,fs) <- fields ->
            let comparePayload u
                  | u == unit = truth True
                  | otherwise = same (ident (TySnapshot u) 2) (ident (TySnapshot u) 3)
                arm i u = MatchArmC (variant t i (PBind (VarId 2))) $ match bool (snap 1)
                  [ MatchArmC (variant t i (PBind (VarId 3)))
                      (comparePayload u)
                  , MatchArmC PWild (truth False)]
            in pure (match bool (snap 0) (each fs arm))
        | otherwise -> bad
      where same a b = op "eq" bool [a,b]
