{-# LANGUAGE OverloadedStrings #-}

-- | Commands of the @hc-hs@ executable.
module HairyCairo.Cli
  ( Command (..)
  , CairoOptions (..)
  , CairoTarget (..)
  , Frontend (..)
  , CompileOutputs (..)
  , Claims (..)
  , Failure (..)
  , parseCommand
  , runCommand
  , usage
  ) where

import Control.Monad (guard, unless, when)
import Data.Aeson (FromJSON (..), Value, eitherDecodeFileStrict, eitherDecodeStrict', encode, object, withObject, (.:), (.=))
import Data.List (mapAccumL, nub)
import Data.Maybe (catMaybes, fromMaybe)
import Data.Foldable (toList)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.ByteString.Lazy as LBS
import Data.Bifunctor (first)
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Data.Digest.Pure.SHA (sha256, showDigest)
import qualified Data.Text as Text
import qualified Data.Text.Encoding as Utf8
import HairyCairo.Casm.Encoding (decode, encode)
import HairyCairo.Casm.Instruction (instructionSize)
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Cert.SierraCasm (Claims (..), canonicalJson, encodingCertificate, gasMetaFor, v1CertificateFor)
import HairyCairo.Casm.Assembly (CasmInstr (..), opSize, renderInstr)
import HairyCairo.Casm.Hint (renderHintDebug, renderHintText)
import HairyCairo.Compile.IR (o2Document)
import HairyCairo.Compile (CompileError (..), CompiledProgram (..), StatementInfo (siStart, siEnd), compileProgramWithGas, compileProgramWithEntryCosts, compileDescribed, renderCompileError)
import HairyCairo.Core.Output (ArtifactFile, writeArtifacts)
import HairyCairo.Cli.Upstream (compileUpstream)
import HairyCairo.Cli.EntryCosts (parseEntryCosts)
import HairyCairo.Compile.ApChange (Metadata (..))
import HairyCairo.Compile.Gas (GasInfo (..), Token (TConst), gasValue, precostTokens)
import HairyCairo.Front (Costs (..), Options (..), Pass, Reading (..), Recorded, compileCairoRecordedFor, defaultOptions, exportedFunctions, lirDocuments, passNames, renderFrontError, unsupported)
import HairyCairo.Front.Resolve.Project (loadProjectFor, projectSources)
import HairyCairo.Sierra.Assembly (readSierra)
import HairyCairo.Sierra.Facts (checkFacts, factsDocument, inferFacts, readFacts)
import HairyCairo.Sierra.Json (decodeProgram, encodeProgram)
import HairyCairo.Sierra.Render (renderProgram)
import qualified HairyCairo.Sierra.Registry as Registry
import qualified Data.ByteString as BS
import HairyCairo.Sierra.Sections (Sections (..))
import HairyCairo.Sierra.Syntax (extendDescriptions)
import HairyCairo.Sierra.Target (CairoTarget (..), defaultCairoTarget, parseTarget, targetVersion)
import HairyCairo.Sierra.Text (parseSections)
import HairyCairo.Sierra.Program (Function (..), Invocation (..), LibfuncDecl (..), LongId (..), Program (..), Statement (..))
import System.IO (hPutStrLn, stderr)
import System.IO.Error (tryIOError)
import Text.Read (readMaybe)

-- | A parsed command line.
data Command
  = Compile FilePath FilePath CompileOutputs
  -- ^ Sierra JSON input, CASM output, the optional outputs.
  | CompileDescribed FilePath FilePath FilePath
  -- ^ Extra operation descriptions, Sierra input, CASM output.
  | CompileCairo FilePath FilePath CairoOptions
  -- ^ Cairo source input, Sierra output, the optional outputs.
  | CertCasm FilePath FilePath FilePath (Maybe CairoTarget)
  -- ^ Sierra JSON input, CASM artifact, certificate output.
  | CheckFacts FilePath FilePath
  -- ^ Sierra JSON input and the facts claimed for it.
  | Declarations FilePath
  -- ^ Sierra JSON programs, one per line.
  | SierraText FilePath
  | SierraSections FilePath
  | Version
  deriving stock (Eq, Show)

-- | The frontend is always selected explicitly or by the native default.
-- A native refusal never invokes the reference compiler.
data Frontend = Native | Upstream
  deriving stock (Eq, Show)

data CairoOptions = CairoOptions
  { frontend :: Frontend
  , metered :: Bool
  , textOutput :: Maybe FilePath
  , casmOutput :: Maybe FilePath
  , certificateOutput :: Maybe FilePath
  , cairoGasMeta :: Maybe FilePath
  , cairoIR :: Maybe FilePath
  , withSources :: Bool
  , cairoTarget :: Maybe CairoTarget
  , lirOutput :: Maybe FilePath
  , lirCertOutput :: Maybe FilePath
  , passes :: [Pass]
  -- ^ Optional native passes in the order given (@--passes cse,dedup,params@).
  , factsOutput :: Maybe FilePath
  -- ^ Untrusted value ranges and recursion limits of the emitted Sierra.
  , inlineLimit :: Maybe Int
  -- ^ Native only: inline functions with fewer words than this.
  , warningsAllowed :: Bool
  -- ^ Compile a program with warnings, and print them.
  , cairoEdition :: Maybe Text.Text
  -- ^ Native only: the edition of a file without a manifest.
  }
  deriving stock (Eq, Show)

-- | What @compile@ writes besides the CASM.
data CompileOutputs = CompileOutputs
  { coM0 :: Maybe FilePath
  -- ^ The M0 envelope.
  , coV1 :: Maybe FilePath
  -- ^ The v1 certificate.
  , coClaims :: Claims
  -- ^ Which statements the v1 certificate claims (@--claims baseline|registry@).
  , coGasMeta :: Maybe FilePath
  -- ^ This compiler's gas metadata, in the shape of @hc-oracle gas-meta@.
  , coMetered :: Bool
  , coIR :: Maybe FilePath
  , coEntryCosts :: Maybe FilePath
  -- ^ A separate input mapping entry statement indices to Const gas costs.
  , coTarget :: Maybe CairoTarget
  -- ^ Compiler identity for gas and certificate metadata. An explicit older
  -- target cannot consume a newer Sierra extension.
  }
  deriving stock (Eq, Show)

-- | Usage text.
usage :: String
usage =
  unlines
    [ "usage: hc-hs compile-sierra <program.sierra|program.sierra.json> -o <casm.json> [--cert <m0.json>] [--cert-v1 <cert.json>]"
    , "         [--claims baseline|registry] [--gas-meta <gas-meta.json> | --no-gas] [--o2-ir <ir.json>]"
    , "         [--entry-costs <costs.json> (metered, v1 requires --claims registry and --gas-meta)]"
    , "         [--target-cairo 2.22.0]"
    , "       hc-hs compile-cairo <path> -o <sierra.json> [--text <sierra>] [--casm <casm.json> [--cert-v1 <cert.json>]]"
    , "         [--frontend native|upstream] [--gas-meta <gas-meta.json> | --no-gas] [--o2-ir <ir.json>]"
    , "         [--lir <lir.json> --lir-cert <lir-sierra.json> (native only)]"
    , "         [--passes cse,dedup,params] [--facts <facts.json>]"
    , "           (native only and off by default, passes require gas metering)"
    , "         [--inline-below <words> (native only, 120 by default as in the reference compiler)]"
    , "         [--allow-warnings] [--edition 2025_12 (native only, for a file without a manifest, 2023_01 by default)]"
    , "         [--target-cairo 2.22.0]"
    , "       hc-hs compile-cairo <path> -o - [--no-gas] [--with-sources] [--target-cairo 2.22.0]"
    , "       hc-hs cert-casm <sierra.json> <casm.json> -o <certificate.json> [--target-cairo 2.22.0]"
    , "       hc-hs check-facts <sierra.json> <facts.json>"
    , "       hc-hs compile-described <operations> <program.sierra.json> -o <casm.json> (for hc op, without a certificate)"
    , "       hc-hs declarations <programs.jsonl> (accepts or refuses the declarations of each line's program)"
    , "       hc-hs sierra-text <program.sierra|program.sierra.json>"
    , "       hc-hs sierra-sections <program.sierra>"
    , "       hc-hs version"
    ]

-- | Parses arguments.
parseCommand :: [String] -> Maybe Command
parseCommand = \case
  ("compile-cairo" : src : "-o" : out : rest) -> do
    opts <- cairoOptions (CairoOptions Native True Nothing Nothing Nothing Nothing Nothing False Nothing Nothing Nothing [] Nothing Nothing False Nothing) False rest
    let paths = cairoPaths src out opts
    guard (length (nub paths) == length paths)
    guard (casmOutput opts /= Nothing || (certificateOutput opts == Nothing && cairoGasMeta opts == Nothing && cairoIR opts == Nothing))
    guard (metered opts || cairoGasMeta opts == Nothing)
    guard (out /= "-" || (textOutput opts == Nothing && casmOutput opts == Nothing))
    guard ((null (passes opts) && factsOutput opts == Nothing && inlineLimit opts == Nothing && cairoEdition opts == Nothing) || frontend opts == Native)
    guard (null (passes opts) || metered opts)
    guard (factsOutput opts /= Just "-")
    guard (not (withSources opts) || (out == "-" && frontend opts == Native))
    guard $ case (lirOutput opts,lirCertOutput opts) of
      (Nothing,Nothing) -> True
      (Just lp,Just cp) -> frontend opts == Native && lp /= "-" && cp /= "-"
      _ -> False
    pure (CompileCairo src out opts)
  ("compile-sierra" : args) -> parseCommand ("compile" : args)
  ["check-facts", sierra, facts] -> Just (CheckFacts sierra facts)
  ["compile-described", ops, sierra, "-o", out]
    | length (nub [ops, sierra, out]) == 3 -> Just (CompileDescribed ops sierra out)
  ["declarations", path] -> Just (Declarations path)
  ["sierra-text", path] -> Just (SierraText path)
  ("compile" : sierra : "-o" : out : rest) -> do
    opts <- compileOptions False (CompileOutputs Nothing Nothing Baseline Nothing True Nothing Nothing Nothing) rest
    let paths = sierraPaths sierra out opts
    guard (length (nub paths) == length paths)
    guard (coMetered opts || coGasMeta opts == Nothing)
    guard (coEntryCosts opts == Nothing || entryMode opts)
    pure (Compile sierra out opts)
  ["cert-casm", sierra, casm, "-o", out] -> Just (CertCasm sierra casm out Nothing)
  ["cert-casm", sierra, casm, "-o", out, "--target-cairo", name] ->
    CertCasm sierra casm out . Just <$> parseTarget name
  ["sierra-sections", path] -> Just (SierraSections path)
  ["version"] -> Just Version
  _ -> Nothing

cairoOptions :: CairoOptions -> Bool -> [String] -> Maybe CairoOptions
cairoOptions opts selected = \case
  [] -> Just opts
  ("--target-cairo" : name : rest) | Nothing <- cairoTarget opts -> do
    target <- parseTarget name
    cairoOptions opts {cairoTarget = Just target} selected rest
  ("--with-sources" : rest) | not (withSources opts) -> cairoOptions opts {withSources = True} selected rest
  ("--frontend" : name : rest) | not selected -> do
    mode <- lookup name [("native", Native), ("upstream", Upstream)]
    cairoOptions opts {frontend = mode} True rest
  ("--passes" : names : rest) | null (passes opts) -> do
    selected' <- traverse (`lookup` passNames) (splitOn names)
    guard (length (nub selected') == length selected')
    cairoOptions opts {passes = selected'} selected rest
  ("--facts" : dst : rest) | Nothing <- factsOutput opts -> cairoOptions opts {factsOutput = Just dst} selected rest
  ("--inline-below" : words' : rest) | Nothing <- inlineLimit opts, Just n <- readMaybe words', n >= 0 ->
    cairoOptions opts {inlineLimit = Just n} selected rest
  ("--allow-warnings" : rest) | not (warningsAllowed opts) -> cairoOptions opts {warningsAllowed = True} selected rest
  ("--edition" : name : rest) | Nothing <- cairoEdition opts -> cairoOptions opts {cairoEdition = Just (Text.pack name)} selected rest
  ("--no-gas" : rest) | metered opts -> cairoOptions opts {metered = False} selected rest
  ("--text" : dst : rest) | Nothing <- textOutput opts -> cairoOptions opts {textOutput = Just dst} selected rest
  ("--lir" : dst : rest) | Nothing <- lirOutput opts -> cairoOptions opts {lirOutput = Just dst} selected rest
  ("--lir-cert" : dst : rest) | Nothing <- lirCertOutput opts -> cairoOptions opts {lirCertOutput = Just dst} selected rest
  ("--o2-ir" : dst : rest) | Nothing <- cairoIR opts -> cairoOptions opts {cairoIR = Just dst} selected rest
  ("--gas-meta" : dst : rest) | Nothing <- cairoGasMeta opts -> cairoOptions opts {cairoGasMeta = Just dst} selected rest
  ("--casm" : dst : rest) | Nothing <- casmOutput opts -> cairoOptions opts {casmOutput = Just dst} selected rest
  ("--cert-v1" : dst : rest) | Nothing <- certificateOutput opts -> cairoOptions opts {certificateOutput = Just dst} selected rest
  _ -> Nothing
  where
    splitOn = map Text.unpack . Text.splitOn "," . Text.pack

-- Entry prices are extra verifier inputs. When requesting v1, publish
-- registry claims and the constrained metadata as one staged artifact set.
entryMode :: CompileOutputs -> Bool
entryMode outs = coMetered outs && case coV1 outs of
  Nothing -> coClaims outs == Baseline
  Just _ -> coClaims outs == RegistryClaims && coGasMeta outs /= Nothing

compileOptions :: Bool -> CompileOutputs -> [String] -> Maybe CompileOutputs
compileOptions hasClaims outs = \case
  [] -> do
    guard (coEntryCosts outs == Nothing || not hasClaims || coV1 outs /= Nothing)
    Just outs
  ("--target-cairo" : name : rest) | Nothing <- coTarget outs -> do
    target <- parseTarget name
    compileOptions hasClaims outs {coTarget = Just target} rest
  ("--no-gas" : rest) | coMetered outs -> compileOptions hasClaims outs {coMetered = False} rest
  ("--cert" : path : rest) | Nothing <- coM0 outs -> compileOptions hasClaims outs {coM0 = Just path} rest
  ("--cert-v1" : path : rest) | Nothing <- coV1 outs -> compileOptions hasClaims outs {coV1 = Just path} rest
  ("--claims" : name : rest) | not hasClaims -> do
    claims <- lookup name [("baseline", Baseline), ("registry", RegistryClaims)]
    compileOptions True outs {coClaims = claims} rest
  ("--entry-costs" : path : rest) | Nothing <- coEntryCosts outs ->
    compileOptions hasClaims outs {coEntryCosts = Just path} rest
  ("--o2-ir" : path : rest) | Nothing <- coIR outs -> compileOptions hasClaims outs {coIR = Just path} rest
  ("--gas-meta" : path : rest) | Nothing <- coGasMeta outs -> compileOptions hasClaims outs {coGasMeta = Just path} rest
  _ -> Nothing

data Placed = Placed Int Int

instance FromJSON Placed where
  parseJSON = withObject "PlacedInstruction" $ \o -> Placed <$> o .: "pc" <*> o .: "size"

data Artifact = Artifact [String] [Placed]

instance FromJSON Artifact where
  parseJSON = withObject "CasmArtifact" $ \o -> Artifact <$> o .: "bytecode" <*> o .: "instructions"

digest :: FilePath -> IO Text.Text
digest path = digestBytes <$> LBS.readFile path

digestBytes :: LBS.ByteString -> Text.Text
digestBytes = Text.pack . showDigest . sha256

-- | Why a command failed. 'Unsupported' (exit 3) means the program lies outside the subset this
-- compiler implements; conformance runners report it separately from a failure (exit 1).
data Failure = Unsupported String | Failure String
  deriving stock (Eq, Show)

-- | Runs a command.
runCommand :: Command -> IO (Either Failure ())
runCommand command = do
  result <- tryIOError (execute command)
  pure (either (Left . Failure . show) id result)

cairoPaths :: FilePath -> FilePath -> CairoOptions -> [FilePath]
cairoPaths src out opts = src : out : catMaybes
  [textOutput opts, casmOutput opts, certificateOutput opts, cairoGasMeta opts, cairoIR opts, lirOutput opts, lirCertOutput opts, factsOutput opts]

lirArtifacts :: CairoOptions -> BS.ByteString -> Maybe Recorded -> Either Failure [ArtifactFile]
lirArtifacts opts bytes recorded = case (lirOutput opts,lirCertOutput opts,recorded) of
  (Nothing,Nothing,_) -> pure []
  (Just lp,Just cp,Just emission) -> do
    (doc,cert) <- first (Failure . renderFrontError) (lirDocuments emission)
    let raw = canonicalJson doc <> "\n"
        witness = cert (digestBytes raw) (digestBytes (LBS.fromStrict bytes))
    pure [(lp,raw),(cp,canonicalJson witness <> "\n")]
  _ -> Left (Failure "both --lir and --lir-cert require the native frontend")

-- | Facts are published only after a pass over the emitted program
-- accepts them. The same package has both, so this is no second opinion. A program that defeats the analysis gets an error.
factsArtifact :: CairoOptions -> BS.ByteString -> Program -> Recorded -> Either Failure [ArtifactFile]
factsArtifact opts bytes prog emission = case factsOutput opts of
  Nothing -> pure []
  Just path -> do
    facts <- first (Failure . ("facts: " <>)) (inferFacts (exportedFunctions emission) prog)
    pure [(path,canonicalJson (factsDocument (digestBytes (LBS.fromStrict bytes)) facts) <> "\n")]

sierraPaths :: FilePath -> FilePath -> CompileOutputs -> [FilePath]
sierraPaths src out opts = src : out : catMaybes [coM0 opts, coV1 opts, coGasMeta opts, coIR opts, coEntryCosts opts]

-- | Build every requested representation in memory first. In particular
-- a refusal by the optional optimizer exporter cannot leave a Sierra file or
-- partially overwrite an existing set of artifacts.
compiledArtifacts :: BS.ByteString -> Program -> FilePath -> Maybe (Map Int Int) -> CompileOutputs -> Either Failure [ArtifactFile]
compiledArtifacts bytes prog out entries opts@(CompileOutputs cert v1 claims metaOut useGas irOut _ requested) = do
  let target = fromMaybe defaultCairoTarget requested
  when (entries /= Nothing && not (entryMode opts))
    (Left (Failure "entry costs require metering and any v1 request requires registry claims and gas metadata"))
  when (Registry.usesSierraExtensions prog && (cert /= Nothing || (v1 /= Nothing && claims /= RegistryClaims)))
    (Left (Unsupported "enum_match_v2 certificates require --cert-v1 with --claims registry"))
  let compile = maybe (compileProgramWithGas useGas) compileProgramWithEntryCosts entries
  compiled <- case compile prog of
    Left err@(RegistryFailure (Registry.Unsupported _ _)) -> Left (Unsupported (renderCompileError err))
    Left err@(RegistryFailure (Registry.UnsupportedType _)) -> Left (Unsupported (renderCompileError err))
    Left err -> Left (Failure (renderCompileError err))
    Right c -> Right c
  ir <- traverse (const (first Unsupported (o2Document prog compiled useGas))) irOut
  artifact <- first Failure (casmArtifact compiled)
  let encoded = Data.Aeson.encode artifact <> "\n"
      inputSha = digestBytes (LBS.fromStrict bytes)
      outputSha = digestBytes encoded
      output file contents = (file,contents <> "\n")
  m0 <- traverse (const (first Failure (encodingCertificate inputSha outputSha compiled))) cert
  proof <- traverse (const (first Failure (v1CertificateFor target claims prog compiled))) v1
  pure $ (out,encoded) : catMaybes
    [ output <$> irOut <*> fmap canonicalJson ir
    , output <$> cert <*> fmap Data.Aeson.encode m0
    , output <$> v1 <*> fmap canonicalJson proof
    , fmap (\path -> output path (canonicalJson (gasMetaFor target inputSha prog compiled))) metaOut
    ]

writeResult :: [FilePath] -> Either Failure [ArtifactFile] -> IO (Either Failure ())
writeResult sources = either (pure . Left) (fmap Right . writeArtifacts sources)

-- Price candidate bodies without gas metadata, as cairo-lang-compiler's
-- estimate_code_size does even when the final compilation is metered.
-- Keep the Sierra gas operations. Per-function statement boundaries
-- exclude both the data segment and the driver wrapper.
functionSizes :: Program -> Maybe [Int]
functionSizes program = bodySizes program <$> either (const Nothing) Just (compileProgramWithGas False program)

-- | The final gas tables of a candidate, for passes that must not raise any
-- charge. Without metering there are no such tables and no passes.
programCosts :: Program -> Maybe Costs
programCosts program = do
  compiled <- either (const Nothing) Just (compileProgramWithGas True program)
  let gasInfo = mdGas (cpMetadata compiled)
      vector amount = [toInteger (amount t) | t <- TConst : precostTokens]
      charged = [longId | (longId,name) <- [(ldId d,longGeneric (ldLong d)) | d <- progLibfuncs program]
                        , name `elem` ["withdraw_gas","withdraw_gas_all","redeposit_gas"]]
      entry f = vector (\t -> Map.findWithDefault 0 t (Map.findWithDefault Map.empty (fnId f) (giFunctionCosts gasInfo)))
  pure $ Costs (bodySizes program compiled) (map entry (progFunctions program)) $ Map.fromList
    [(pc,vector (gasValue gasInfo pc)) | (pc,Invoke i) <- zip [0..] (toList (progStatements program)), invLibfunc i `elem` charged]

bodySizes :: Program -> CompiledProgram -> [Int]
bodySizes program compiled =
  let infos = cpStatements compiled
      starts = map fnEntry (progFunctions program)
      counts = zipWith (-) (drop 1 starts <> [length infos]) starts
      measure remaining count =
        let (body,rest) = splitAt count remaining
        in (rest,sum [siEnd s - siStart s | s <- body])
  in snd (mapAccumL measure infos counts)

execute :: Command -> IO (Either Failure ())
execute = \case
  Version -> Right () <$ putStrLn ("hc-hs 0.0.0 (Cairo subset, Sierra v1, upstream cairo-lang "
                                  <> targetVersion defaultCairoTarget <> ", target 2.22.0)")
  CompileCairo src out opts -> do
    let target = fromMaybe defaultCairoTarget (cairoTarget opts)
    input <- case frontend opts of
      Native -> do
        parsed <- compileCairoRecordedFor target (Just functionSizes)
          (Options (passes opts) (Just programCosts) (fromMaybe (optInline defaultOptions) (inlineLimit opts)))
          (Reading (warningsAllowed opts) (cairoEdition opts))
          src (metered opts)
        let shown err = src <> ": " <> renderFrontError err
        either (const (pure ())) (\(_,_,_,found) -> mapM_ (hPutStrLn stderr . ("warning: " <>) . shown) found) parsed
        pure $ case parsed of
          Left err -> Left ((if unsupported err then Unsupported else Failure) (shown err))
          Right (paths,p,emission,_) -> do
            let bytes = encodeProgram p
            evidence <- (<>) <$> factsArtifact opts bytes p emission <*> lirArtifacts opts bytes (Just emission)
            pure (paths,bytes,p,evidence)
      Upstream -> do
        result <- compileUpstream target src (metered opts) (warningsAllowed opts)
        tree <- loadProjectFor target (metered opts) src
        let paths = either (const []) projectSources tree
        pure $ do
          bytes <- first Failure result
          prog <- first Failure (decodeProgram bytes)
          evidence <- lirArtifacts opts bytes Nothing
          pure (paths,bytes,prog,evidence)
    case input of
      Left err -> pure (Left err)
      Right (sources,bytes,prog,evidence)
        | out == "-" -> do
            unless (null evidence) (writeArtifacts (src : sources) evidence)
            BS.putStr bytes
            when (withSources opts) (LBS8.hPutStrLn stderr ("hc-sources " <> Data.Aeson.encode sources))
            pure (Right ())
        | otherwise -> writeResult (src : sources) $ do
            let base = (out,LBS.fromStrict bytes)
                text = [(path,LBS.fromStrict (Utf8.encodeUtf8 (Text.pack (renderProgram prog))))
                       | Just path <- [textOutput opts]]
            extras <- case casmOutput opts of
              Nothing -> pure []
              Just dst -> compiledArtifacts bytes prog dst Nothing
                (CompileOutputs Nothing (certificateOutput opts) RegistryClaims (cairoGasMeta opts) (metered opts) (cairoIR opts) Nothing (Just target))
            pure (base : text <> evidence <> extras)
  Compile sierra out opts -> do
    bytes <- BS.readFile sierra
    entryBytes <- traverse BS.readFile (coEntryCosts opts)
    writeResult (sierra : catMaybes [coEntryCosts opts]) $ do
      entries <- first (Failure . ("invalid entry costs: " <>)) (traverse parseEntryCosts entryBytes)
      prog <- first Failure (readSierra bytes)
      compiledArtifacts bytes prog out entries opts
  CompileDescribed ops sierra out -> do
    text <- Utf8.decodeUtf8 <$> BS.readFile ops
    bytes <- BS.readFile sierra
    writeResult [ops, sierra] $ do
      ds <- first Failure (extendDescriptions (Text.unpack text))
      prog <- first Failure (readSierra bytes)
      compiled <- first (Failure . renderCompileError) (compileDescribed ds prog)
      artifact <- first Failure (casmArtifact compiled)
      pure [(out, Data.Aeson.encode artifact <> "\n")]
  CheckFacts sierra path -> do
    bytes <- BS.readFile sierra
    claimed <- BS.readFile path
    pure $ first (Failure . ("facts refused: " <>)) $ do
      (named,facts) <- eitherDecodeStrict' claimed >>= readFacts
      unless (named == digestBytes (LBS.fromStrict bytes)) (Left "they describe other Sierra bytes")
      prog <- decodeProgram bytes
      checkFacts prog facts
  Declarations path -> do
    programs <- LBS8.lines <$> LBS.readFile path
    let verdict bytes = case decodeProgram (LBS.toStrict bytes) of
          Left err -> "refused: " <> err
          Right p -> either (("refused: " <>) . renderCompileError . RegistryFailure) (const "accepted") (Registry.buildRegistry p)
    Right () <$ mapM_ (putStrLn . verdict) programs
  SierraText path -> do
    parsed <- readSierra <$> BS.readFile path
    case parsed of
      Left err -> pure (Left (Failure err))
      Right p -> Right () <$ putStr (renderProgram p)
  SierraSections path -> do
    parsed <- parseSections <$> readFile path
    case parsed of
      Left err -> pure (Left (Failure (show err)))
      Right p ->
        Right () <$ LBS8.putStrLn
          (Data.Aeson.encode (object
            [ "types" .= length (sectionTypes p)
            , "libfuncs" .= length (sectionLibfuncs p)
            , "statements" .= length (sectionStatements p)
            , "functions" .= length (sectionFunctions p)
            ]))
  CertCasm sierra casm out _ -> do
    bytes <- BS.readFile sierra
    parsed <- eitherDecodeFileStrict casm
    case (readSierra bytes, parsed) of
      (Left err, _) -> pure (Left (Failure err))
      (Right p, _) | Registry.usesSierraExtensions p ->
        pure (Left (Unsupported "cert-casm produces M0 certificates, unavailable for enum_match_v2"))
      (_, Left err) -> pure (Left (Failure err))
      (_, Right (Artifact bytecode placed)) -> do
        -- Re-derive each size from the decoded word, so a wrong upstream size is caught by the
        -- checker rather than copied into the certificate.
        let word (Placed pc _) = case drop pc bytecode of
              raw : _ | pc >= 0, Just value <- readMaybe raw -> do
                ins <- first (Failure . show) (decode value)
                unless (HairyCairo.Casm.Encoding.encode ins == value)
                  (Left (Failure "casm artifact contains a non-canonical instruction word"))
                pure (PlacedWord value (instructionSize ins))
              _ -> Left (Failure ("invalid instruction at pc " <> show pc))
        case traverse word placed of
          Left err -> pure (Left err)
          Right instructions -> do
            let inputSha = digestBytes (LBS.fromStrict bytes)
            outputSha <- digest casm
            let cert = casmEncodingCertificate inputSha outputSha instructions
            Right () <$ writeArtifacts [sierra,casm] [(out,Data.Aeson.encode cert <> "\n")]

-- | The compiled program in the oracle's @casm.json@ shape: every field but @producer@ equals
-- upstream's (@rs/hc-oracle/src/casm.rs@), hint renderings included.
casmArtifact :: CompiledProgram -> Either String Value
casmArtifact compiled = do
  placed <- sequence (zipWith place (scanl (+) 0 (map opSize instrs)) instrs)
  pure $
    object
      [ "producer" .= ("hc-hs 0.0.0" :: Text.Text)
      , "bytecode" .= map show (cpBytecode compiled)
      , "instructions" .= placed
      ]
  where
    instrs = cpInstructions compiled
    place pc i = do
      python <- traverse (\h -> maybe (Left ("no Python rendering for hint " <> renderHintDebug h)) Right (renderHintText h)) (instrHints i)
      pure $
        object
          [ "pc" .= pc
          , "size" .= opSize i
          , "text" .= (concat python <> renderInstr i)
          , "hints" .= map renderHintDebug (instrHints i)
          ]
