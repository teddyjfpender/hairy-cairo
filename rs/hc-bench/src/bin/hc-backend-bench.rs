//! Alternate metered Sierra compilers on the same inputs in one process.
//! Never record timings for code that differs in a word or a hint.
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result, ensure};
use clap::Parser;
use hc_oracle::backend::Trial;
use serde_json::json;

#[derive(Parser, Debug)]
struct Args {
    /// Versioned Sierra JSON files, or Sierra classes when --starknet is set.
    #[arg(required = true)]
    inputs: Vec<PathBuf>,
    /// Require sibling `NAME.compiled_contract_class.json` for each `NAME.contract_class.json`.
    #[arg(long)]
    starknet: bool,
    /// Number of measured pairs after two warmup pairs.
    #[arg(long, default_value_t = 20)]
    rounds: usize,
    /// Check all parity obligations and skip both warmup and timed compilations.
    #[arg(long, conflicts_with = "rounds")]
    parity_only: bool,
    /// Write decoded inputs and reference classes to a new directory.
    #[arg(long, requires = "starknet")]
    export: Option<PathBuf>,
}

fn measure(args: &Args, file: &Path) -> Result<()> {
    let filename = file.file_name().and_then(|x| x.to_str()).context("invalid filename")?;
    let input = fs::read(file)?;
    let (name, trial) = if args.starknet {
        let stem =
            filename.strip_suffix(".contract_class.json").context("expected a Sierra class")?;
        let reference = file.with_file_name(format!("{stem}.compiled_contract_class.json"));
        (stem, Trial::starknet(&input, &fs::read(reference)?)?)
    } else {
        let name = if filename == "program.sierra.json" {
            file.parent().and_then(Path::file_name).and_then(|x| x.to_str()).unwrap_or(filename)
        } else {
            filename.strip_suffix(".sierra.json").unwrap_or(filename)
        };
        (name, Trial::ordinary(input)?)
    };
    let program = hc_sierra::parse_json(&trial.sierra)?;
    let local = || {
        if args.starknet {
            hc_compile::compile_with_entry_costs(&program, &trial.entries)
        } else {
            hc_compile::compile_with_gas(&program, true)
        }
    };
    let (words, locations, field_sha256, ordinary_match) = {
        let stock = trial.lower()?;
        let output = local()?;
        ensure!(stock.bytecode == output.bytecode, "signed CASM words differ");
        let mut pc = 0;
        let mut hints = stock.hints.iter();
        for instruction in &output.instructions {
            if !instruction.hints.is_empty() {
                let (offset, values) = hints.next().context("extra hint location")?;
                ensure!(
                    pc == *offset
                        && values
                            .iter()
                            .map(|h| format!("{h:?}"))
                            .eq(instruction.hints.iter().map(hc_casm::Hint::debug)),
                    "hint content, order or location differs at PC {pc}"
                );
            }
            pc += instruction.size();
        }
        ensure!(hints.next().is_none(), "missing hint location");
        let ordinary = if args.starknet {
            Some(hc_compile::compile_with_gas(&program, true)?.bytecode == stock.bytecode)
        } else {
            None
        };
        (stock.bytecode.len(), stock.hints.len(), trial.check_class(&stock)?, ordinary)
    };
    if let Some(dir) = &args.export {
        fs::write(dir.join(format!("{name}.sierra.json")), &trial.sierra)?;
        fs::write(dir.join(format!("{name}.entries.json")), serde_json::to_vec(&trial.entries)?)?;
        fs::write(
            dir.join(format!("{name}.stock.json")),
            trial.class_json()?.context("no class")?,
        )?;
    }
    let mut pairs = Vec::new();
    let total = if args.parity_only { 0 } else { args.rounds + 2 };
    for round in 0..total {
        let mut pair = [0_u64; 2];
        for turn in 0..2 {
            let side = (round + turn) % 2;
            let start = Instant::now();
            if side == 0 {
                drop(black_box(trial.lower()?));
            } else {
                drop(black_box(local()?));
            }
            pair[side] = u64::try_from(start.elapsed().as_nanos())?;
        }
        if round >= 2 {
            pairs.push(pair);
        }
    }
    println!(
        "{}",
        json!({"name": name, "cairo": hc_oracle::UPSTREAM_VERSION,
        "sierra_sha256": hc_core::sha256_hex(&trial.sierra), "statements": program.statements.len(),
        "entry_statements": trial.entries.len(), "words": words, "hint_pcs": locations,
        "field_sha256": field_sha256, "ordinary_matches_class": ordinary_match, "pairs_ns": pairs})
    );
    Ok(())
}

fn main() -> Result<()> {
    let args = Args::parse();
    ensure!((1..=10000).contains(&args.rounds), "expected 1 to 10000 rounds");
    if let Some(dir) = &args.export {
        fs::create_dir(dir)?;
    }
    for input in &args.inputs {
        measure(&args, input).with_context(|| format!("benchmarking {}", input.display()))?;
    }
    Ok(())
}
