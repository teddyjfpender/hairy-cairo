//! `hc`: the production compiler's command line.
//!
//! Only the pieces that exist are exposed. Each subcommand has a Haskell twin in `hc-hs` with
//! byte-identical output, which `hc-conform` uses for differential testing.

use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::{Context, Result, anyhow};
use clap::{Parser, Subcommand};

#[derive(Debug, Parser)]
#[command(name = "hc", about = "hairy-cairo production compiler (skeleton)")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Print section sizes of a textual Sierra program as compact JSON.
    SierraSections { path: PathBuf },
    /// Decode one instruction word (decimal) and print it.
    Decode { word: String },
    /// Print the version.
    Version,
}

fn main() -> Result<()> {
    match Cli::parse().command {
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
        Command::Version => println!("hc 0.0.0 (production; skeleton)"),
    }
    Ok(())
}
