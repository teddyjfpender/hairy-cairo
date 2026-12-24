//! `hc gas`: which source lines use the gas of saved Starknet Foundry tests.
//!
//! The totals are Foundry's. This command reads the machine traces that Foundry saves, gives every
//! unit of gas to a source line, and stops if the sum differs from Foundry's own report.

pub(crate) mod advise;
pub(crate) mod bound;
mod cause;
mod class;
mod diff;
mod edits;
mod foundry;
mod prices;
mod project;
mod report;
mod source;
mod walk;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result};
use serde_json::{Value, json};

use self::class::Unsupported;
use self::project::Filter;
use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::report::Sink;

#[derive(Debug, clap::Args)]
#[command(args_conflicts_with_subcommands = true)]
pub(crate) struct Options {
    #[command(subcommand)]
    command: Option<Sub>,
    /// Package directory with the saved traces in `snfoundry_trace`.
    #[arg(default_value = ".")]
    path: PathBuf,
    #[command(flatten)]
    filter: Filter,
    #[command(flatten)]
    output: Output,
}

#[derive(Debug, clap::Subcommand)]
enum Sub {
    /// Compare the gas of two versions of a package, and find the edits behind each change.
    Diff(diff::Options),
}

/// How to print a report.
#[derive(Clone, Debug, clap::Args)]
struct Output {
    /// Print at most this many source lines in each list.
    #[arg(long, value_name = "COUNT", default_value_t = 10)]
    lines: usize,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
}

/// What a report means for the exit code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Complete,
    Finding,
    Unknown,
}

impl Verdict {
    fn name(self) -> &'static str {
        match self {
            Self::Complete => "complete",
            Self::Finding => "finding",
            Self::Unknown => "unknown",
        }
    }

    fn code(self, allow_unknown: bool) -> u8 {
        match self {
            Self::Unknown if !allow_unknown => UNKNOWN,
            Self::Complete | Self::Unknown => 0,
            Self::Finding => FINDING,
        }
    }
}

/// The longest machine code that the newest Starknet version with prices here accepts.
pub(crate) fn largest_class() -> Result<Value> {
    let tables = prices::Prices::all()?;
    let newest =
        tables.first().map(|t| json!({ "starknet": t.starknet, "felts": t.max_class_felts }));
    newest.context("there are no prices")
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let output = match &options.command {
        Some(Sub::Diff(diff)) => &diff.output,
        None => &options.output,
    };
    let made = match &options.command {
        Some(Sub::Diff(diff)) => diff::run(diff),
        None => report::run(&options.path, &options.filter),
    };
    let (inputs, text): (Vec<&Path>, fn(&Value, usize) -> String) = match &options.command {
        Some(Sub::Diff(diff)) => (diff.packages().to_vec(), diff::text),
        None => (vec![&options.path], report::text),
    };
    let sink = Sink { json: output.json, file: output.report.as_ref(), inputs: &inputs };
    let printed = made.and_then(|(verdict, value)| {
        sink.finish(value, verdict.code(output.allow_unknown), |value| text(value, output.lines))
    });
    match printed {
        Ok(code) => code,
        Err(error) => failed("gas", output.json, &error),
    }
}

/// Print an error. What a command does not support is not a fault, and has the code for unknown.
fn failed(command: &str, json: bool, error: &anyhow::Error) -> ExitCode {
    if let Some(why) = error.downcast_ref::<Unsupported>() {
        let problem = Problem { code: Code::Unsupported, reason: why.to_string(), next: None };
        return problem::print(command, json, UNKNOWN, &problem.into());
    }
    problem::print(command, json, ERROR, error)
}

/// A made report: what it means, and its JSON form.
type Made = Result<(Verdict, Value)>;
