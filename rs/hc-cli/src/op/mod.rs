//! `hc op`: the workbench for a new or changed Sierra operation.
//!
//! One file describes the operation, in the format of `libfuncs/operations.sierra-ops`, and says
//! in a `meaning` block what it computes. The command compiles it with both backends, compares
//! its price with every path of its code, runs it on the VM against its meaning, looks for a
//! dishonest run that the checks accept, and writes a documentation page and a Lean goal.
//!
//! Nothing here extends what the checker trusts. A program that uses the operation gets no
//! certificate until the goal is proved and joined to the checker by hand.

mod check;
mod document;
mod forge;
mod goal;
mod harness;
mod inputs;
mod path;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::describe::meaning::{Instance, Workbench, read, split};
use hc_compile::describe::{Descriptions, TEXT};
use hc_compile::registry::Registry;
use serde_json::{Value, json};

use crate::canonical;
use crate::exit::{ERROR, FINDING};
use crate::problem;
use crate::report::{self, Sink, say};
use crate::scratch::Scratch;

/// A problem and the line of the description where it shows.
#[derive(Debug, Clone)]
struct Located {
    line: Option<usize>,
    why: String,
    /// The line is one of a workbench block, which is never in the shipped file.
    meaning: bool,
}

impl Located {
    fn new(line: impl Into<Option<usize>>, why: impl Into<String>) -> Self {
        Self { line: line.into(), why: why.into(), meaning: false }
    }

    fn meaning(line: impl Into<Option<usize>>, why: impl Into<String>) -> Self {
        Self { line: line.into(), why: why.into(), meaning: true }
    }
}

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// The description, with `meaning` and `try` blocks (docs/operation-workbench.md).
    file: PathBuf,
    /// Write a page and a Lean goal for every operation, and report.json, into this directory.
    #[arg(short = 'o', long, value_name = "DIR")]
    out: Option<PathBuf>,
    /// The built `spec` directory of this repository: check each Lean goal, and try to prove it.
    #[arg(long, value_name = "SPEC")]
    lean: Option<PathBuf>,
    /// A directory with Lean proofs by hand, as `NAME.lean`: lemmas and `theorem proof : Goal`.
    #[arg(long, value_name = "DIR", requires = "lean")]
    proofs: Option<PathBuf>,
    /// Run each operation on this many inputs.
    #[arg(long, value_name = "COUNT", default_value_t = 400)]
    inputs: usize,
    /// Look for a dishonest run on this many of them.
    #[arg(long, value_name = "COUNT", default_value_t = 60)]
    search: usize,
    /// The same seed gives the same inputs.
    #[arg(long, value_name = "NUMBER", default_value_t = 1)]
    seed: u64,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
}

/// The descriptions of a file on top of the shipped ones, and its workbench blocks.
struct Bench {
    file: String,
    source: String,
    /// The source without the workbench blocks.
    text: String,
    /// The operations that the file itself describes.
    own: BTreeSet<String>,
    ds: Descriptions,
    shipped: Descriptions,
    extra: Workbench,
}

impl Bench {
    /// The operations of a file, without looking at what it asks to test.
    fn descriptions(path: &Path) -> Result<Self> {
        let file = path.display().to_string();
        let source = std::fs::read_to_string(path).with_context(|| format!("reading {file}"))?;
        // Both parsers name the shipped file or only the line.
        let named = |e: String| {
            let rest = e.strip_prefix("operations.sierra-ops:").or(e.strip_prefix("line "));
            anyhow!("{file}:{}", rest.unwrap_or(&e))
        };
        let (text, extra) = split(&source);
        let shipped = Descriptions::read(TEXT).map_err(|e| anyhow!(e))?;
        let own = Descriptions::read(&text).map_err(named)?;
        let mut ds = shipped.clone();
        ds.replace(&text).map_err(named)?;
        let extra = read(&extra, &ds).map_err(named)?;
        let own = own.ids().map(|(name, _)| name.to_owned()).collect();
        Ok(Self { file, source, text, own, ds, shipped, extra })
    }

    fn read(path: &Path) -> Result<Self> {
        let mut bench = Self::descriptions(path)?;
        let Self { file, ds, extra, own, .. } = &mut bench;
        for name in
            extra.meanings.keys().copied().chain(extra.instances.iter().map(|i| i.operation))
        {
            ensure!(ds.lines(name).is_some(), "{file}: no operation {name}");
        }
        for operation in &*own {
            if extra.instances.iter().any(|i| i.operation == operation) {
                continue;
            }
            let line = ds.lines(operation).map_or(0, |(line, _)| line);
            ensure!(
                ds.generics(operation).is_some_and(|g| g.is_empty()),
                "{file}:{line}: add `try {operation}(..)` with generic arguments to test"
            );
            let operation = ds.ids().map(|(id, _)| id).find(|id| id == operation);
            let operation = operation.context("missing operation")?;
            extra.instances.push(Instance { line, operation, arguments: vec![] });
        }
        ensure!(!extra.instances.is_empty(), "{file}: no operation to test");
        // In the order of the file.
        extra.instances.sort_by_key(|i| (i.line, i.operation));
        Ok(bench)
    }

    /// The file's own name. Pages do not depend on the directory.
    fn name(&self) -> String {
        let name = Path::new(&self.file).file_name();
        name.map_or_else(|| self.file.clone(), |n| n.to_string_lossy().into_owned())
    }

    /// Where the description of a line is, for messages.
    fn place(&self, operation: &str) -> &str {
        if self.own.contains(operation) { &self.file } else { "libfuncs/operations.sierra-ops" }
    }

    fn origin(&self, operation: &str) -> Origin {
        match (self.own.contains(operation), self.shipped.lines(operation).is_some()) {
            (false, _) => Origin::Shipped,
            (true, true) => Origin::Changed,
            (true, false) => Origin::New,
        }
    }
}

/// Compiles a program with the operations of a file. No certificate covers the result.
pub(crate) fn compile(
    sierra: &Path,
    file: &Path,
    entry_costs: Option<&Path>,
    out: &Path,
    ir: Option<PathBuf>,
) -> Result<()> {
    let ds = Bench::descriptions(file)?.ds;
    let bytes = std::fs::read(sierra).with_context(|| format!("reading {}", sierra.display()))?;
    let program = hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?;
    let registry = Registry::described(&program, &ds).map_err(|e| anyhow!("{e}"))?;
    let costs = match entry_costs {
        Some(path) => {
            let text = std::fs::read_to_string(path)
                .with_context(|| format!("reading entry costs from {}", path.display()))?;
            hc_core::entry::parse(&text).map_err(anyhow::Error::msg)?
        }
        None => BTreeMap::new(),
    };
    let compiled =
        hc_compile::compiler::compile_registry_with_costs(&program, registry.clone(), &costs)
            .map_err(|e| anyhow!("{e}"))?;
    let casm = hc_compile::certificate::casm_artifact(&compiled, "hc 0.0.0 with other operations")
        .map_err(|e| anyhow!("{e}"))?;
    let mut files = vec![(out.to_owned(), (casm.to_string() + "\n").into_bytes())];
    if let Some(ir) = ir {
        let document = hc_compile::ir::o2_document_in(&program, &registry, &compiled, true)
            .map_err(|e| anyhow!(e))?;
        files.push((ir, canonical(&document)?));
    }
    let mut sources = vec![sierra.to_owned(), file.to_owned()];
    sources.extend(entry_costs.map(Path::to_owned));
    crate::output::write(&sources, files, &[])?;
    eprintln!(
        "proved nothing: {} changes the operations, so no certificate covers this",
        file.display()
    );
    Ok(())
}

/// How an operation relates to Cairo.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Origin {
    /// The shipped description.
    Shipped,
    /// The file changes a shipped description.
    Changed,
    /// Only the file has it.
    New,
}

impl Origin {
    fn word(self) -> &'static str {
        match self {
            Self::Shipped => "shipped",
            Self::Changed => "changed",
            Self::New => "not part of Cairo",
        }
    }

    fn sentence(self) -> &'static str {
        match self {
            Self::Shipped => "This is an operation of Cairo, with the shipped description.",
            Self::Changed => {
                "**This changes an operation of Cairo.** The official compiler and Starknet know \
                 only the original."
            }
            Self::New => {
                "**This operation is not part of Cairo.** The official compiler and Starknet refuse \
                 programs that use it."
            }
        }
    }
}

/// The format of the report, as `--json` prints it and as `--out` writes it.
const FORMAT: &str = "hc-op/v1";

pub(crate) fn run(options: &Options) -> ExitCode {
    report::live(!options.json);
    let sink = Sink {
        command: "op",
        json: options.json,
        report: options.report.as_ref(),
        markdown: None,
        inputs: vec![&options.file],
    };
    // The text was printed on the way.
    sink.run(|| test(options), |_| String::new(), |_| String::new())
        .unwrap_or_else(|error| problem::print("op", options.json, ERROR, &error))
}

/// Runs the workbench. The answer is no if a check failed.
fn test(options: &Options) -> Result<(Value, u8)> {
    let bench = Bench::read(&options.file)?;
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let dir = scratch.path(".");
    let mut reports = Vec::new();
    for instance in &bench.extra.instances {
        let report = check::Job { bench: &bench, instance, options, dir: &dir }.run()?;
        say(report.text(&bench).trim_end());
        reports.push(report);
    }
    let fine = reports.iter().all(|r| r.failures.is_empty());
    let (result, code) = if fine { ("complete", 0) } else { ("finding", FINDING) };
    let next = (!fine).then_some("correct the line that each failure names, and run this again");
    let doc = json!({"format": FORMAT, "result": result, "exit_code": code, "file": bench.name(),
                     "next": next,
                     "operations": document::rows(&bench, &reports)});
    if let Some(dir) = &options.out {
        document::write(dir, &bench, &reports, &doc)?;
        say(format!("wrote {}", dir.display()));
    }
    Ok((doc, code))
}
