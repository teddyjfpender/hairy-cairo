-- | The mandatory associated type, receiver and method signatures of the
-- standard iteration protocols. These are checked at the declaration,
-- including for impls that are never reached by a monomorphic call.
module HairyCairo.Front.Resolve.Iterator
  ( Protocol(..), protocol, canonical, verify, formals, mutable, adapters, consumers
  ) where

import Control.Monad (forM_, unless, when)
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import HairyCairo.Front.Core (QualName(..))
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax
import HairyCairo.Front.Types (lastName)

data Protocol = Iterator | IntoIterator deriving stock (Eq)

protocol :: QualName -> Maybe Protocol
protocol q@(QualName names)
  | length names == 1 || take 2 names == ["core","iter"] = case lastName q of
      "Iterator" -> Just Iterator
      "IntoIterator" -> Just IntoIterator
      _ -> Nothing
  | otherwise = Nothing

canonical :: QualName -> QualName
canonical q@(QualName names)
  | "FromIterator" : owner <- reverse names
  , reverse owner `elem` [[],["core","iter"],["core","iter","traits"],["core","iter","traits","collect"]] =
      QualName ["core","iter","FromIterator"]
  | otherwise = case protocol q of
      Just _ -> QualName ["core","iter",lastName q]
      Nothing -> q

adapters, consumers, mutable :: [Text]
adapters = ["map","filter","take","enumerate","zip","chain","peekable"]
consumers = ["count","last","fold","sum","product","collect"] <> mutable
mutable = ["next","nth","advance_by","find","any","all"]

formals :: Text -> [Text]
formals method = case method of
  "fold" -> ["init","f"]
  "map" -> ["f"]
  n | n `elem` ["filter","find","all","any"] -> ["predicate"]
    | n `elem` ["take","nth","advance_by"] -> ["n"]
    | n `elem` ["zip","chain"] -> ["other"]
  _ -> []

generics :: Text -> Int
generics name
  | name `elem` ["count","last","advance_by","nth"] = 2
  | name `elem` ["map","find","filter","any","all"] = 5
  | name `elem` ["fold","collect"] = 6
  | name `elem` ["zip","sum","product"] = 3
  | name == "chain" = 4
  | otherwise = 0

verify :: Span -> Protocol -> [Item Span] -> Either FrontError ()
verify sp family body = do
  let (associated,required,allowed) = case family of
        Iterator -> ("Item","next",adapters <> consumers)
        IntoIterator -> ("IntoIter","into_iter",["into_iter"])
      functions = [fn | ItemFunction _ _ _ fn _ <- body]
      fields = [identText name | ItemTypeAlias _ _ _ name _ _ <- body]
  unless (associated `elem` fields) (semError sp ("E0004: missing associated type " <> associated))
  unless (any ((== required) . identText . fnName) functions)
    (semError sp ("E0004: missing method " <> required))
  forM_ fields $ \field ->
    unless (field == associated) (semError sp ("E2014: unknown associated type " <> field))
  forM_ functions $ \fn -> do
    let name = identText (fnName fn)
        params = fnParams fn
        at = fnAnn fn
        expected = "self" : formals name
    unless (name `elem` allowed) (semError at ("E2014: unknown iterator method " <> name))
    unless (length (fromMaybe [] (fnGenerics fn)) == generics name)
      (semError at "E2044: iterator method generic parameter count mismatch")
    unless (length params == length expected)
      (semError at "E2029: iterator method parameter count mismatch")
    forM_ (zip params expected) $ \(Param here mods key _,label) -> do
      when ((ModRef `elem` mods) /= (name `elem` mutable && label == "self"))
        (semError here "E2034: incorrect iterator reference modifier")
      unless (identText key == label) (semError here ("E2036: expected parameter " <> label))
