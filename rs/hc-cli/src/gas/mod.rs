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
pub(crate) mod foundry;
mod limit;
mod markdown;
mod names;
mod prices;
mod project;
mod replaced;
mod report;
mod saved;
mod source;
pub(crate) mod tune;
mod walk;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result};
use serde_json::Value;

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
    /// Also write a short summary in Markdown to a file, for a pull request.
    #[arg(long, value_name = "FILE")]
    markdown: Option<PathBuf>,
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

/// The newest Starknet version with prices here, and the longest machine code that it accepts.
pub(crate) fn largest_class() -> Result<(String, u64)> {
    let newest = prices::Prices::all()?.into_iter().next().context("there are no prices")?;
    Ok((newest.starknet, newest.max_class_felts))
}

/// A value of `--max-increase` for another command that hands it on.
pub(crate) fn increase(text: &str) -> Result<String, String> {
    limit::limit(text).map(|_| text.to_owned())
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let (output, inputs) = match &options.command {
        Some(Sub::Diff(diff)) => (&diff.output, diff.packages()),
        None => (&options.output, vec![options.path.as_path()]),
    };
    let traces: Vec<_> =
        inputs.iter().flat_map(|path| crate::report::files(&path.join(foundry::TRACES))).collect();
    let mut inputs = inputs;
    inputs.extend(traces.iter().map(PathBuf::as_path));
    let sink = Sink {
        command: "gas",
        json: output.json,
        report: output.report.as_ref(),
        markdown: output.markdown.as_ref(),
        inputs,
    };
    let code = |(verdict, value): (Verdict, Value)| (value, verdict.code(output.allow_unknown));
    let printed = match &options.command {
        Some(Sub::Diff(diff)) => sink.run(
            || diff::run(diff).map(code).map_err(known),
            |value| diff::text(value, output.lines),
            markdown::diff,
        ),
        None => sink.run(
            || report::run(&options.path, &options.filter).map(code).map_err(known),
            |value| report::text(value, output.lines),
            markdown::report,
        ),
    };
    printed.unwrap_or_else(|error| problem::print("gas", output.json, ERROR, &error))
}

/// What a command does not support is not a fault, and has the exit code for unknown.
fn known(error: anyhow::Error) -> anyhow::Error {
    match error.downcast_ref::<Unsupported>() {
        Some(why) => {
            Problem { code: Code::Unsupported, reason: why.to_string(), next: None }.into()
        }
        None => error,
    }
}

/// A made report: what it means, and its JSON form.
type Made = Result<(Verdict, Value)>;
