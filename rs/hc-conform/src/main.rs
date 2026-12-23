//! `hc-conform`: the conformance runner.
//!
//! - `pin`: compile every corpus program with the oracle and write the pinned artifacts and the
//!   SHA-256 manifest.
//! - `verify`: recompute every artifact with the oracle and require byte equality with the pinned
//!   files and the manifest; require every instruction word to round-trip through `hc-casm`.
//! - `differential`: run the Rust (`hc`) and Haskell (`hc-hs`) implementations on every corpus
//!   program and compare with the oracle and with each other, stage by stage (PENDING where an
//!   implementation lacks a stage).
//! - `descriptions`: compare the shared operation descriptions with upstream, operation by
//!   operation, and require the comparison to reject mutated descriptions.
//! - `rules`: write the described signatures as goals in Lean, or compare them with the file.
//! - `forge`: write Sierra→CASM forgery recipes derived from the corpus.
//! - `forgeries`: require the checker to reject every forgery: precursor `casm-encoding`
//!   certificates and their mutants, and the replayed Sierra→CASM recipes (PENDING until
//!   `hc-check sierra-casm` exists).

mod corpus;
mod declarations;
mod descriptions;
mod differential;
mod forgeries;
mod rules;
mod sierra_casm;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::Result;
use clap::{Parser, Subcommand};

use crate::differential::Implementation;
use crate::sierra_casm::checker::Checker;

#[derive(Debug, Parser)]
#[command(about = "hairy-cairo conformance runner")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Re-pin the corpus from the oracle (writes files; review the diff).
    Pin {
        #[arg(long)]
        corpus: PathBuf,
    },
    /// Verify the pinned corpus against the oracle and the manifest.
    Verify {
        #[arg(long)]
        corpus: PathBuf,
    },
    /// Compare the Rust and Haskell implementations with the oracle and with each other.
    Differential {
        #[arg(long)]
        corpus: PathBuf,
        /// The Rust binary (`hc`).
        #[arg(long)]
        rust: PathBuf,
        /// The Haskell binary (`hc-hs`).
        #[arg(long)]
        haskell: PathBuf,
        /// Path to `hc-check`, which must accept every certificate an implementation writes.
        #[arg(long)]
        checker: Option<PathBuf>,
        /// Scratch directory for compiled outputs.
        #[arg(long)]
        scratch: PathBuf,
        /// Coverage floor (`conformance/expected-support.json`): a listed program an
        /// implementation no longer compiles is a failure.
        #[arg(long)]
        expect: Option<PathBuf>,
    },
    /// Compare the shared operation descriptions with upstream's signatures, `ap` changes, prices
    /// and code.
    Descriptions {
        #[arg(long)]
        corpus: PathBuf,
        /// Further Sierra programs, whose declarations are compared.
        #[arg(long)]
        sierra: Vec<PathBuf>,
        /// Programs that upstream refuses to lower, as the descriptions must.
        #[arg(long)]
        refused: Vec<PathBuf>,
        /// Also mutate every description and require the corpus to expose each mutant.
        #[arg(long)]
        mutants: bool,
        /// The Haskell binary (`hc-hs`), to compare the declarations it accepts.
        #[arg(long)]
        haskell: Option<PathBuf>,
        /// Scratch directory for the declarations.
        #[arg(long, requires = "haskell")]
        scratch: Option<PathBuf>,
    },
    /// Write the signatures of the shared operation descriptions as goals in Lean.
    Rules {
        /// The generated module.
        #[arg(long)]
        lean: PathBuf,
        /// Compare instead of writing.
        #[arg(long)]
        check: bool,
    },
    /// Write Sierra->CASM forgery recipes for every corpus case (replaces existing recipes).
    Forge {
        #[arg(long)]
        corpus: PathBuf,
        /// Recipe directory, e.g. `conformance/forgeries/sierra-casm`.
        #[arg(long)]
        out: PathBuf,
        /// Sites per operator and case.
        #[arg(long, default_value_t = 1)]
        per_operator: usize,
    },
    /// Require the checker to reject every forgery.
    Forgeries {
        /// Directories of hand-written precursor forgeries (`**/*.json`); may repeat.
        #[arg(long = "envelopes")]
        envelopes: Vec<PathBuf>,
        /// Genuine precursor certificates to mutate (each must itself be accepted).
        #[arg(long)]
        genuine: Vec<PathBuf>,
        /// Directory of Sierra->CASM recipes.
        #[arg(long)]
        recipes: Option<PathBuf>,
        /// The corpus the recipes derive from.
        #[arg(long)]
        corpus: Option<PathBuf>,
        /// Path to `hc-check`.
        #[arg(long)]
        checker: PathBuf,
        /// Scratch directory for mutants and materialised triples.
        #[arg(long)]
        scratch: PathBuf,
    },
}

fn main() -> Result<ExitCode> {
    let failures = match Cli::parse().command {
        Command::Pin { corpus } => corpus::pin(&corpus)?,
        Command::Verify { corpus } => corpus::verify(&corpus)?,
        Command::Differential { corpus, rust, haskell, checker, scratch, expect } => {
            let expected = expect.as_deref().map(differential::read_expected).transpose()?;
            differential::run(
                &corpus,
                &[
                    Implementation { name: "rust", binary: rust },
                    Implementation { name: "haskell", binary: haskell },
                ],
                &Checker::new(checker),
                &scratch,
                expected.as_ref(),
            )?
        }
        Command::Descriptions { corpus, sierra, refused, mutants, haskell, scratch } => {
            let scratch = scratch.unwrap_or_else(std::env::temp_dir);
            let haskell = haskell.as_deref().map(|binary| (binary, scratch.as_path()));
            descriptions::run(&corpus, &sierra, &refused, mutants, haskell)?
        }
        Command::Rules { lean, check } => rules::run(&lean, check)?,
        Command::Forge { corpus, out, per_operator } => {
            sierra_casm::recipes::forge(&corpus, &out, per_operator)?;
            0
        }
        Command::Forgeries { envelopes, genuine, recipes, corpus, checker, scratch } => {
            let mut failures = 0;
            if !envelopes.is_empty() || !genuine.is_empty() {
                failures +=
                    forgeries::run(&envelopes, &genuine, &checker, &scratch.join("casm-encoding"))?;
            }
            if let Some(recipes) = recipes {
                let corpus = corpus.ok_or_else(|| anyhow::anyhow!("--recipes needs --corpus"))?;
                let outcome = sierra_casm::recipes::run(
                    &corpus,
                    &recipes,
                    &Checker::new(Some(checker)),
                    &scratch.join("sierra-casm"),
                )?;
                failures += outcome.failures;
            }
            failures
        }
    };
    if failures == 0 {
        Ok(ExitCode::SUCCESS)
    } else {
        eprintln!("{failures} failure(s)");
        Ok(ExitCode::FAILURE)
    }
}
