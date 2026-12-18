-- | Expand Serde and borrowed PartialEq after monomorphisation. Generated
-- helpers use ordinary Core calls and loops. In particular, decoding an array
-- consumes its input incrementally, and every failing child returns None
-- through the same reference ABI as a handwritten decoder.
module HairyCairo.Front.Derive (derive) where

import Control.Monad (unless, when)
import Control.Monad.State.Strict (StateT, gets, modify', runStateT)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Mono (mapChildren)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Types

data Method = Write | Read | Compare
  deriving stock (Eq, Ord)

type Derive = StateT (Set (Method, Ty), [FnDecl]) (Either FrontError)

derive :: Program -> Either FrontError Program
derive prog = do
  (fs, (_, generated)) <- runStateT (traverse rewrite (progFns prog)) (Set.empty, [])
  pure prog {progFns = fs <> reverse generated}
  where
    rewrite fn = do
      body <- visit (fnBody fn)
      pure fn {fnBody = body}
    visit :: Expr -> Derive Expr
    visit expr = do
      e@(Expr ret s kind) <- mapChildren visit expr
      let call method t xs = do
            let name = case method of Write -> "serialize"; Read -> "deserialize"; Compare -> "eq"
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
        (EIntrinsic "deserialize" _ xs,App "Option" t) -> call Read t xs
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
directComparison prog t = copyable prog t && sierraCopy (progTypes prog) t && nameOf t /= "Span"

build :: Program -> Span -> Method -> Ty -> QualName -> Derive FnDecl
build prog s method t q = do
  let input i u = Param (VarId i) u False
      mutable i u = Param (VarId i) u True
      fn ps ret = FnDecl q [] [] ps [] Map.empty ret [] False InlineDefault
      bad = outside s ("cannot derive method for " <> tyName t)
      go = case method of
        Write -> fn [input 0 (TySnapshot t), mutable 1 (array felt)] unit <$> write bad
        Read -> fn [mutable 1 (App "Span" felt)] (option t) <$> readValue bad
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
    returning a = Expr never s (EReturn a)
    breakLoop = Expr never s (EBreak Nothing)
    loop = Expr unit s . ELoop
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
    write bad = case t of
      App n u | n `elem` ["Array","Span"] ->
        let len = op "array_len" usize [ident (App "Span" u) 2]
            body = match unit (pop u 2)
              [ MatchArmC (variant (option u) 0 (PBind (VarId 3))) (serialize (ident (TySnapshot u) 3))
              , MatchArmC PWild breakLoop ]
        in pure (bind 2 (toSpan u 0) (seqE (append (op "into" felt [len])) (loop body)))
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
    readValue bad = case t of
      -- Corelib uses a checked u32 length and zero-copy slicing only for
      -- Span<felt252>. On an invalid slice it has consumed just the header.
      App "Span" u | u == felt ->
        let count = ident usize 2
            input = ident t 1
            len = op "array_len" usize [input]
            slice a b = op "array_try_slice" (option t) [input,a,b]
            prefix = unwrap t 4 (slice (lit usize 0) count)
            rest = unwrap usize 5 (op "checked_sub" (option usize) [len,count])
            suffix = unwrap t 6 (slice count rest)
        in pure $ bind 2 (readChild usize 7) (bind 3 prefix
               (seqE (Expr unit s (EAssign (VarId 1) suffix)) (some (ident t 3))))
      -- Array<T> and the general Span<T> decrement a field element. A bad
      -- length may consume more words before failure than a u32 conversion.
      App n u | n `elem` ["Array","Span"] ->
        let count = ident felt 2
            arr = ident (array u) 3
            value = if n == "Span"
                    then op "span" t [Expr (TySnapshot (array u)) s (ESnapshot arr)]
                    else arr
            append = op "array_append" unit [ref (array u) 3, readChild u 6]
            advance = Expr unit s (EAssign (VarId 2) (op "sub" felt [count,lit felt 1]))
            body = branch unit (op "eq" bool [count,lit felt 0]) breakLoop (seqE append advance)
        in pure $ bind 2 (readChild felt 4) (bind 3 (op "array_new" (array u) [])
                  (seqE (loop body) (some value)))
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
        in pure $ bind 4 (readChild wordsTy 7) (bind 5 (readChild felt 8) (bind 6 (readChild lenTy 9)
             (branch (option t) valid (some value) none)))
      Named "felt252" -> pure (some next)
      Named "bool" -> pure (some (op "ne" bool [next,lit felt 0]))
      _ | scalar -> pure (op "try_into" (option t) [next])
        | Just (False,fs) <- fields ->
            pure (some (Expr t s (ETuple (each fs (\i u -> readChild u (i+3))))))
        | Just (True,fs) <- fields ->
            let arm i u = MatchArmC (PLit (toInteger i)) (some (constructor t i (readChild u 3)))
            in pure $ match (option t) next (each fs arm <> [MatchArmC PWild none])
        | otherwise -> bad
      where
        some = constructor (option t) 0
        none = constructor (option t) 1 empty
        unwrap u i x = match u x
          [ MatchArmC (variant (option u) 0 (PBind (VarId i))) (ident u i)
          , MatchArmC PWild (returning none) ]
        next = desnap felt (unwrap (TySnapshot felt) 2 (pop felt 1))
        readChild u i = unwrap u i (op "deserialize" (option u) [ref (App "Span" felt) 1])
    compareValue bad = case t of
      App n u | n `elem` ["Array","Span"] ->
        let next = pop u
            val i = ident (TySnapshot u) i
            eq = same (val 4) (val 5)
            compareNext = match unit (next 3)
              [ MatchArmC (variant (option u) 0 (PBind (VarId 5)))
                  (branch unit eq empty (returning (truth False)))
              , MatchArmC PWild (returning (truth False))]
            body = match unit (next 2)
              [ MatchArmC (variant (option u) 0 (PBind (VarId 4))) compareNext
              , MatchArmC PWild breakLoop]
            done = op "is_empty" bool [ident (App "Span" u) 3]
        in pure $ bind 2 (toSpan u 0) (bind 3 (toSpan u 1) (seqE (loop body) done))
      _ | directComparison prog t ->
            pure (same (desnap t (snap 0)) (desnap t (snap 1)))
        | Just (False,fs) <- fields ->
            let checks = each fs (\i u -> same (get 0 u i) (get 1 u i))
            in pure (foldr (\a b -> branch bool a b (truth False)) (truth True) checks)
        | Just (True,fs) <- fields ->
            let arm i u = MatchArmC (variant t i (PBind (VarId 2))) $ match bool (snap 1)
                  [ MatchArmC (variant t i (PBind (VarId 3)))
                      (same (ident (TySnapshot u) 2) (ident (TySnapshot u) 3))
                  , MatchArmC PWild (truth False)]
            in pure (match bool (snap 0) (each fs arm))
        | otherwise -> bad
      where same a b = op "eq" bool [a,b]
