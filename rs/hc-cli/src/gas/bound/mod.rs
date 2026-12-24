//! `hc bound`: an upper limit of the gas of an entry point for all inputs.
//!
//! The limit has two parts. `caps` limits what the program itself takes from the gas counter on
//! any path, and `hc-check` checks these numbers against a theorem. `count` finds how often a loop
//! runs and how long an event is. That part is estimated and not proved, and what does not follow
//! from the program is a named parameter.

mod caps;
mod count;
mod program;
mod proof;
mod report;
mod value;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result, ensure};
use serde_json::Value;

use super::Verdict;
use super::prices::Prices;
use crate::fresh;
use crate::report::Sink;

/// Loops are followed run by run, and each run is a nested call.
const STACK: usize = 1 << 30;

#[derive(Clone, Debug, clap::Args)]
pub(crate) struct Options {
    /// Contract class from Scarb (`target/dev/*.contract_class.json`).
    class: PathBuf,
    /// Name or selector of an entry point. Without it, the report has all entry points.
    #[arg(long, value_name = "NAME")]
    entry: Vec<String>,
    /// Give a parameter of the report a value, such as loop@src/lib.cairo:12=100. The limit then
    /// holds only for calls that stay within the value.
    #[arg(long, value_name = "NAME=VALUE", value_parser = setting)]
    set: Vec<(String, i64)>,
    /// Compare with the limits of another class, such as the one before `hc optimize`.
    #[arg(long, value_name = "CLASS", conflicts_with = "set")]
    against: Option<PathBuf>,
    /// Fail with exit code 1 if a limit is above this.
    #[arg(long, value_name = "GAS")]
    max: Option<i64>,
    /// Starknet version whose prices count, or a JSON file with one price table.
    #[arg(long, value_name = "VERSION")]
    prices: Option<String>,
    /// Follow a loop with a known end for at most this many runs.
    #[arg(long, value_name = "COUNT", default_value_t = 2000)]
    runs: u32,
    /// Print at most this many source lines in each list.
    #[arg(long, value_name = "COUNT", default_value_t = 10)]
    lines: usize,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Do not run hc-check. Nothing in the report is then proved.
    #[arg(long)]
    no_check: bool,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
    #[command(flatten)]
    fresh: fresh::Stale,
}

fn setting(text: &str) -> Result<(String, i64), String> {
    let (name, value) = text.rsplit_once('=').ok_or("write NAME=VALUE")?;
    let value: i64 = value.replace('_', "").parse().map_err(|e| format!("{value}: {e}"))?;
    if value < 0 { Err("the value is negative".into()) } else { Ok((name.to_owned(), value)) }
}

fn prices(wanted: Option<&str>) -> Result<Prices> {
    let tables = Prices::all()?;
    let Some(wanted) = wanted else {
        return tables.into_iter().next().context("no price table");
    };
    let names: Vec<String> = tables.iter().map(|table| table.starknet.clone()).collect();
    if let Some(table) = tables.into_iter().find(|table| table.starknet == wanted) {
        return Ok(table);
    }
    ensure!(
        std::path::Path::new(wanted).is_file(),
        "no prices for Starknet {wanted}. Known versions: {}",
        names.join(", ")
    );
    serde_json::from_slice(&std::fs::read(wanted)?)
        .with_context(|| format!("{wanted} is not a price table"))
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let owned = options.clone();
    let made = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || report::run(&owned))
        .context("starting a thread")
        .and_then(|thread| thread.join().map_err(|_| anyhow::anyhow!("internal error"))?);
    match made.and_then(|(verdict, value)| print(options, verdict, value)) {
        Ok(code) => code,
        Err(error) => super::failed("bound", options.json, &error),
    }
}

fn print(options: &Options, verdict: Verdict, value: Value) -> Result<ExitCode> {
    let inputs: Vec<&std::path::Path> = [Some(&options.class), options.against.as_ref()]
        .into_iter()
        .flatten()
        .map(PathBuf::as_path)
        .collect();
    let sink = Sink { json: options.json, file: options.report.as_ref(), inputs: &inputs };
    sink.finish(value, verdict.code(options.allow_unknown), |value| {
        report::text(value, options.lines)
    })
}
