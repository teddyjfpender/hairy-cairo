//! `hc-census`: compile a Cairo file with the pinned upstream compiler, run an entry point and
//! print a step-exact per-statement, per-instruction profile as JSON (see `hc_oracle::census`).

use std::path::PathBuf;

use anyhow::Result;
use clap::Parser;
use hc_oracle::{census, corelib};

#[derive(Debug, Parser)]
#[command(version = hc_oracle::UPSTREAM_VERSION, about = "Step-exact overhead census of one upstream cairo-lang run")]
struct Cli {
    /// The `.cairo` source.
    source: PathBuf,
    /// Suffix of the entry function name.
    #[arg(long, default_value = "::main")]
    entry: String,
    /// Path to `corelib/src`; defaults to `$HC_CORELIB`, the copy in the download or the cache.
    #[arg(long)]
    corelib: Option<PathBuf>,
    /// Compile without the automatic `withdraw_gas` in cycles (off-chain executables only).
    #[arg(long)]
    no_auto_gas: bool,
    /// Also write the Sierra text here.
    #[arg(long)]
    sierra_text: Option<PathBuf>,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    let corelib = corelib::resolve(cli.corelib)?;
    let program = census::cairo_to_sierra(&cli.source, &corelib, !cli.no_auto_gas)?;
    if let Some(path) = cli.sierra_text {
        std::fs::write(path, program.to_string())?;
    }
    let report = census::census(&program, &cli.entry, !cli.no_auto_gas)?;
    println!("{}", serde_json::to_string(&report)?);
    Ok(())
}
