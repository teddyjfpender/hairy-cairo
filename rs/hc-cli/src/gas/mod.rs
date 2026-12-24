//! `hc gas`: which source lines use the gas of saved Starknet Foundry tests.
//!
//! The totals are Foundry's. This command reads the machine traces that Foundry saves, gives every
//! unit of gas to a source line, and stops if the sum differs from Foundry's own report.

pub(crate) mod advise;
pub(crate) mod bound;
mod cause;
mod class;
mod diff;
mod digests;
mod edits;
mod foundry;
mod limit;
mod markdown;
mod names;
mod prices;
mod project;
mod report;
mod source;
mod walk;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result};
use serde_json::Value;

use self::class::Unsupported;
use self::project::Filter;
use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::summary;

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
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
    #[command(flatten)]
    files: summary::Options,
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

/// The newest Starknet version with prices here, and the longest machine code that it accepts.
pub(crate) fn largest_class() -> Result<(String, u64)> {
    let newest = prices::Prices::all()?.into_iter().next().context("there are no prices")?;
    Ok((newest.starknet, newest.max_class_felts))
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let output = match &options.command {
        Some(Sub::Diff(diff)) => &diff.output,
        None => &options.output,
    };
    let inputs = match &options.command {
        Some(Sub::Diff(diff)) => diff.packages(),
        None => vec![options.path.clone()],
    };
    let printed = output.files.open(&inputs).and_then(|files| {
        let made = match &options.command {
            Some(Sub::Diff(diff)) => diff::run(diff),
            None => report::run(&options.path, &options.filter),
        };
        let (verdict, value) = files.or_failed(made, |error| described("gas", error))?;
        let (code, lines) = (verdict.code(output.allow_unknown), output.lines);
        if options.command.is_some() {
            files.finish(value, code, output.json, |value| diff::text(value, lines), markdown::diff)
        } else {
            let text = |value: &Value| report::text(value, lines);
            files.finish(value, code, output.json, text, markdown::report)
        }
    });
    match printed {
        Ok(code) => code,
        Err(error) => failed("gas", output.json, &error),
    }
}

/// An error as JSON. What a command does not support is not a fault, and has the code for unknown.
fn described(command: &str, error: &anyhow::Error) -> Value {
    let Some(why) = error.downcast_ref::<Unsupported>() else {
        return problem::json(command, ERROR, error);
    };
    let problem = Problem { code: Code::Unsupported, reason: why.to_string(), next: None };
    problem::json(command, UNKNOWN, &problem.into())
}

/// Print an error, and give its exit code.
fn failed(command: &str, json: bool, error: &anyhow::Error) -> ExitCode {
    let unsupported = error.downcast_ref::<Unsupported>().map(|why| Problem {
        code: Code::Unsupported,
        reason: why.to_string(),
        next: None,
    });
    match unsupported {
        Some(problem) => problem::print(command, json, UNKNOWN, &problem.into()),
        None => problem::print(command, json, ERROR, error),
    }
}

/// A made report: what it means, and its JSON form.
type Made = Result<(Verdict, Value)>;
