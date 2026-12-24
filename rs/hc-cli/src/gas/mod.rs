//! `hc gas`: which source lines use the gas of saved Starknet Foundry tests.
//!
//! The totals are Foundry's. This command reads the machine traces that Foundry saves, gives every
//! unit of gas to a source line, and stops if the sum differs from Foundry's own report. Exit code
//! 0 means that all calls were measured, 1 a finding, 2 that something is unknown, 3 an error.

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

use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result};
use serde_json::Value;

use self::class::Unsupported;
use self::project::Filter;
use crate::problem::{self, Code, Problem};
use crate::summary;

const FINDING: u8 = 1;
const UNKNOWN: u8 = 2;
pub(crate) const ERROR: u8 = 3;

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
    /// Print at most this many lines for each entry point.
    #[arg(long, value_name = "COUNT", default_value_t = 10)]
    lines: usize,
    /// Print the report as JSON. It has all lines.
    #[arg(long)]
    json: bool,
    /// Do not fail when some calls or tests cannot be measured. The report still names them.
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
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let output = match &options.command {
        Some(Sub::Diff(diff)) => &diff.output,
        None => &options.output,
    };
    let printed = output.files.open(&[]).and_then(|files| {
        let made = match &options.command {
            Some(Sub::Diff(diff)) => diff::run(diff),
            None => report::run(&options.path, &options.filter),
        };
        let (verdict, value) = files.or_failed(made, |error| described("gas", error))?;
        let is_diff = options.command.is_some();
        let text = match (output.json, is_diff) {
            (true, _) => serde_json::to_string(&value)? + "\n",
            (false, true) => diff::text(&value, output.lines),
            (false, false) => report::text(&value, output.lines),
        };
        std::io::stdout().lock().write_all(text.as_bytes()).context("writing the report")?;
        files.save(&value, || {
            if is_diff { markdown::diff(&value) } else { markdown::report(&value) }
        })?;
        Ok(verdict)
    });
    match printed {
        Ok(Verdict::Complete) => ExitCode::SUCCESS,
        Ok(Verdict::Finding) => ExitCode::from(FINDING),
        Ok(Verdict::Unknown) if output.allow_unknown => ExitCode::SUCCESS,
        Ok(Verdict::Unknown) => ExitCode::from(UNKNOWN),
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
    match error.downcast_ref::<Unsupported>() {
        Some(_) if json => {
            println!("{}", described(command, error));
            ExitCode::from(UNKNOWN)
        }
        Some(why) => {
            eprintln!("unknown: {why}");
            ExitCode::from(UNKNOWN)
        }
        None => problem::print(command, json, ERROR, error),
    }
}

/// A made report: what it means, and its JSON form.
type Made = Result<(Verdict, Value)>;
