//! `hc`: the production compiler's command line.
//!
//! Each subcommand has a Haskell twin in `hc-hs` with byte-identical output, which `hc-conform`
//! uses for differential testing. `compile` exits 3 when the program lies outside the supported
//! subset (conformance reports it as UNSUPPORTED, not as a failure), 1 on any other error.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result, anyhow};
use clap::{Parser, Subcommand};

/// Exit status for a program outside the supported subset.
const EXIT_UNSUPPORTED: u8 = 3;

#[derive(Debug, Parser)]
#[command(name = "hc", about = "hairy-cairo production compiler")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Compile Sierra text or versioned JSON to the CASM artifact (`casm.json`), optionally writing the
    /// `hc-cert/sierra-casm/v1` certificate (canonical JSON).
    #[command(visible_alias = "compile-sierra")]
    Compile {
        /// Sierra source (.sierra or .sierra.json).
        sierra: PathBuf,
        /// Output CASM artifact.
        #[arg(short = 'o')]
        out: PathBuf,
        /// Output v1 certificate.
        #[arg(long = "cert-v1")]
        cert_v1: Option<PathBuf>,
        /// Write this compiler's solved gas amounts, bound to the input bytes.
        #[arg(long)]
        gas_meta: Option<PathBuf>,
        /// Which statements the certificate claims: `baseline` (the §4.2.1 table every producer
        /// shares) or `registry` (every statement the checker's registry certifies, with the entry
        /// table), as `hc-hs compile --claims` and `hc-oracle cert --claims`.
        #[arg(long, value_enum, default_value_t = ClaimsArg::Baseline)]
        claims: ClaimsArg,
    },
    /// Read versioned Sierra JSON or text and print canonical Sierra assembly.
    SierraText { path: PathBuf },
    /// Print section sizes of a textual Sierra program as compact JSON.
    SierraSections { path: PathBuf },
    /// Decode one instruction word (decimal) and print it.
    Decode { word: String },
    /// Print the version.
    Version,
}

#[derive(Debug, Clone, Copy, clap::ValueEnum)]
enum ClaimsArg {
    Baseline,
    Registry,
}

/// Why `compile` stopped.
enum Failure {
    Unsupported(String),
    Other(anyhow::Error),
}

impl From<anyhow::Error> for Failure {
    fn from(e: anyhow::Error) -> Self {
        Self::Other(e)
    }
}

fn compile(
    sierra: &PathBuf,
    out: &PathBuf,
    cert: Option<&PathBuf>,
    gas_meta: Option<&PathBuf>,
    claims: ClaimsArg,
) -> Result<(), Failure> {
    let bytes = std::fs::read(sierra).with_context(|| format!("reading {}", sierra.display()))?;
    let program = hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?;
    let compiled = match hc_compile::compile(&program) {
        Ok(ok) => ok,
        Err(e) if e.is_unsupported() => return Err(Failure::Unsupported(e.to_string())),
        Err(e) => return Err(Failure::Other(anyhow!("{e}"))),
    };
    let artifact = hc_compile::certificate::casm_artifact(&compiled, "hc 0.0.0")
        .map_err(|e| anyhow!("{e}"))?;
    let certificate = match cert {
        Some(_) => {
            let claims = match claims {
                ClaimsArg::Baseline => hc_compile::certificate::Claims::Baseline,
                ClaimsArg::Registry => hc_compile::certificate::Claims::Registry,
            };
            Some(
                hc_compile::certificate::v1_with(&program, &compiled, claims)
                    .map_err(|e| anyhow!("{e}"))?,
            )
        }
        None => None,
    };
    std::fs::write(out, serde_json::to_string(&artifact).map_err(anyhow::Error::from)? + "\n")
        .with_context(|| format!("writing {}", out.display()))?;
    if let Some(path) = gas_meta {
        let meta = hc_compile::certificate::gas_meta(&program, &compiled, &bytes);
        let text = hc_core::to_canonical(&meta).map_err(|e| anyhow!("{e}"))?;
        std::fs::write(path, text + "\n").with_context(|| format!("writing {}", path.display()))?;
    }
    if let (Some(path), Some(c)) = (cert, certificate) {
        let text = hc_core::to_canonical(&c).map_err(|e| anyhow!("{e}"))?;
        std::fs::write(path, text + "\n").with_context(|| format!("writing {}", path.display()))?;
    }
    Ok(())
}

fn run(command: Command) -> Result<()> {
    match command {
        Command::Compile { .. } => unreachable!("handled in main"),
        Command::SierraText { path } => {
            let bytes =
                std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            let p = hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?;
            print!("{}", hc_sierra::render(&p));
        }
        Command::SierraSections { path } => {
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("reading {}", path.display()))?;
            let program = hc_sierra::parse(&text)?;
            let sections = BTreeMap::from([
                ("functions", program.functions.len()),
                ("libfuncs", program.libfuncs.len()),
                ("statements", program.statements.len()),
                ("types", program.types.len()),
            ]);
            println!("{}", serde_json::to_string(&sections)?);
        }
        Command::Decode { word } => {
            let word: u128 = word.parse().with_context(|| format!("`{word}` is not a word"))?;
            let instruction = hc_casm::decode(word).map_err(|err| anyhow!("{err}"))?;
            println!("{instruction:?}");
        }
        Command::Version => {
            println!(
                "hc 0.0.0 (production Sierra->CASM compiler, Sierra v1, upstream cairo-lang 2.19.6)"
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Compile { sierra, out, cert_v1, gas_meta, claims } => {
            match compile(&sierra, &out, cert_v1.as_ref(), gas_meta.as_ref(), claims) {
                Ok(()) => ExitCode::SUCCESS,
                Err(Failure::Unsupported(why)) => {
                    eprintln!("{why}");
                    ExitCode::from(EXIT_UNSUPPORTED)
                }
                Err(Failure::Other(e)) => {
                    eprintln!("error: {e:#}");
                    ExitCode::FAILURE
                }
            }
        }
        other => match run(other) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("error: {e:#}");
                ExitCode::FAILURE
            }
        },
    }
}
