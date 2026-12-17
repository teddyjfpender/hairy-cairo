//! `hc-conform`: the conformance runner.
//!
//! - `pin`: compile every corpus program with the oracle and write the pinned artifacts and the
//!   SHA-256 manifest.
//! - `verify`: recompute every artifact with the oracle and require byte equality with the pinned
//!   files and the manifest; require every instruction word to round-trip through `hc-casm`.
//! - `differential`: run a Rust and a Haskell command on every corpus Sierra file and require
//!   byte-identical output.
//! - `forgeries`: require the checker to reject every forged certificate, including mutants
//!   generated from genuine certificates.

mod corpus;
mod differential;
mod forgeries;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::Result;
use clap::{Parser, Subcommand};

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
    /// Require byte-identical output from two implementations on every corpus Sierra file.
    Differential {
        #[arg(long)]
        corpus: PathBuf,
        /// Rust command (program and leading args); the Sierra path is appended.
        #[arg(long, num_args = 1.., required = true)]
        rust: Vec<String>,
        /// Haskell command (program and leading args); the Sierra path is appended.
        #[arg(long, num_args = 1.., required = true)]
        haskell: Vec<String>,
    },
    /// Require the checker to reject every forgery.
    Forgeries {
        /// Directory of hand-written forgeries (`**/*.json`).
        #[arg(long)]
        forgeries: PathBuf,
        /// Genuine certificates to mutate (each must itself be accepted).
        #[arg(long)]
        genuine: Vec<PathBuf>,
        /// Path to `hc-check`.
        #[arg(long)]
        checker: PathBuf,
        /// Scratch directory for generated mutants.
        #[arg(long)]
        scratch: PathBuf,
    },
}

fn main() -> Result<ExitCode> {
    let failures = match Cli::parse().command {
        Command::Pin { corpus } => corpus::pin(&corpus)?,
        Command::Verify { corpus } => corpus::verify(&corpus)?,
        Command::Differential { corpus, rust, haskell } => {
            differential::run(&corpus, &rust, &haskell)?
        }
        Command::Forgeries { forgeries, genuine, checker, scratch } => {
            forgeries::run(&forgeries, &genuine, &checker, &scratch)?
        }
    };
    if failures == 0 {
        Ok(ExitCode::SUCCESS)
    } else {
        eprintln!("{failures} failure(s)");
        Ok(ExitCode::FAILURE)
    }
}
