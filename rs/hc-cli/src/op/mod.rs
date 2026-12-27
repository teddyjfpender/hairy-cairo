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
pub(crate) mod lean;
mod path;
pub(crate) mod pool;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command as Process, ExitCode};

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::describe::meaning::{Instance, Workbench, read, split};
use hc_compile::describe::{Descriptions, HintUse, TEXT};
use hc_compile::registry::Registry;
use hc_sierra::Statement;
use serde_json::{Value, json};

use crate::canonical;
use crate::exit::{ERROR, FINDING};
use crate::problem;
use crate::report::{self, Sink, say};
use crate::scratch::Scratch;

/// A problem and the line of the description where it shows.
#[derive(Debug, Clone)]
pub(crate) struct Located {
    line: Option<usize>,
    pub(crate) why: String,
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
    /// The built `spec` directory of this repository, with which Lean checks proofs.
    ///
    /// It checks each Lean goal and tries to prove it.
    #[arg(long, value_name = "SPEC")]
    lean: Option<PathBuf>,
    /// A directory with Lean proofs by hand, as `NAME.lean`: lemmas and `theorem proof : Goal`.
    #[arg(long, value_name = "DIR", requires = "lean")]
    proofs: Option<PathBuf>,
    /// Programs: Sierra JSON files, or directories with `input.sierra.json` or
    /// `program.sierra.json` below them. `input.entries.json` next to one gives the prices of its
    /// entry points, and `visits.json` how often recorded calls run each statement.
    ///
    /// This estimates what each operation would save on the recorded calls, in place of the code that
    /// its `replaces` block names.
    #[arg(long = "on", value_name = "PATH", num_args = 1..)]
    programs: Vec<PathBuf>,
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
        for hint in own.hints() {
            known(&hint, &shipped.hints()).map_err(|e| anyhow!("{file}:{}: {e}", hint.line))?;
        }
        let own = own.ids().map(|(name, _)| name.to_owned()).collect();
        Ok(Self { file, source, text, own, ds, shipped, extra })
    }

    fn read(path: &Path) -> Result<Self> {
        let mut bench = Self::descriptions(path)?;
        let Self { file, ds, extra, own, .. } = &mut bench;
        for name in extra
            .meanings
            .keys()
            .copied()
            .chain(extra.instances.iter().map(|i| i.operation))
            .chain(extra.replaced.keys().map(String::as_str))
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

    /// What an operation assumes about its inputs, with the first line and as in the file.
    fn given(&self, operation: &str) -> Option<(usize, String)> {
        let lines = self.extra.meanings.get(operation)?.conditions();
        let all: Vec<_> = lines.iter().map(|at| self.condition(*at)).collect();
        Some((*lines.first()?, all.join(" && ")))
    }

    /// The condition after the `given` of a line. It goes on while a bracket is open.
    fn condition(&self, line: usize) -> String {
        let mut out = String::new();
        for l in self.source.lines().skip(line.saturating_sub(1)) {
            let l = l.split('#').next().unwrap_or_default().trim();
            out.push_str(if out.is_empty() { l.trim_start_matches("given").trim() } else { l });
            let count = |c| out.matches(c).count();
            if count('(') + count('[') <= count(')') + count(']') {
                break;
            }
            out.push(' ');
        }
        out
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

/// Checks the name of a hint and those of its operands. The shipped operations say what these are.
fn known(hint: &HintUse, shipped: &[HintUse]) -> std::result::Result<(), String> {
    let shape = |h: &HintUse| {
        let out = if h.outputs.is_empty() { String::new() } else { " -> ".to_owned() };
        format!("{}({}){out}{}", h.name, h.inputs.join(", "), h.outputs.join(", "))
    };
    if let Some(like) = shipped.iter().find(|h| h.name == hint.name) {
        let same = like.inputs == hint.inputs && like.outputs == hint.outputs;
        return if same { Ok(()) } else { Err(format!("this hint is {}", shape(like))) };
    }
    // A few hints of Cairo are in no shipped description.
    let cell = hc_casm::CellRef::ap(0);
    let operand = hc_casm::ResOperand::Deref(cell);
    let hint = hc_casm::Hint {
        name: hint.name,
        inputs: hint.inputs.iter().map(|n| (*n, operand.clone())).collect(),
        outputs: hint.outputs.iter().map(|n| (*n, cell)).collect(),
    };
    if hint.python().is_some() {
        return Ok(());
    }
    let all: BTreeSet<_> = shipped.iter().map(shape).collect();
    let all: Vec<_> = all.into_iter().collect();
    Err(format!("no hint {}. The shipped operations use {}", hint.name, all.join("; ")))
}

/// Compiles a program with the operations of a file. No certificate covers the result.
pub(crate) fn compile(
    sierra: &Path,
    file: &Path,
    entry_costs: Option<&Path>,
    out: &Path,
    ir: Option<PathBuf>,
) -> Result<()> {
    let bench = Bench::descriptions(file)?;
    let ds = &bench.ds;
    let bytes = std::fs::read(sierra).with_context(|| format!("reading {}", sierra.display()))?;
    let program = hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?;
    let registry = Registry::described(&program, ds).map_err(|e| anyhow!("{e}"))?;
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
    let mut used: BTreeMap<&str, usize> = BTreeMap::new();
    for statement in &program.statements {
        if let Statement::Invoke(call) = statement
            && let Some(d) = program.libfuncs.iter().find(|d| d.id == call.libfunc)
        {
            *used.entry(&d.long.generic).or_default() += 1;
        }
    }
    for (operation, uses) in used {
        if let Some((line, condition)) = bench.given(operation) {
            eprintln!(
                "warning: {}:{line}: {operation} computes its meaning only if {condition}. The \
                 program has {uses} of it, and nothing checks the condition there",
                file.display(),
                uses = check::count(uses, "use"),
            );
        }
    }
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
    let mut inputs: Vec<&Path> = options.programs.iter().map(PathBuf::as_path).collect();
    inputs.push(&options.file);
    let proofs = options.proofs.as_deref().map(report::files).unwrap_or_default();
    inputs.extend(proofs.iter().map(PathBuf::as_path));
    let sink = Sink {
        command: "op",
        json: options.json,
        report: options.report.as_ref(),
        markdown: None,
        inputs,
    };
    // The text was printed on the way.
    sink.run(|| test(options), |_| String::new(), |_| String::new())
        .unwrap_or_else(|error| problem::print("op", options.json, ERROR, &error))
}

/// Lean files in `dir` that belong to none of the operations.
fn unused(dir: &Path, reports: &[check::Report]) -> Result<Vec<PathBuf>> {
    let names: Vec<_> = reports.iter().map(|r| document::stem(&r.name)).collect();
    let entries =
        std::fs::read_dir(dir).with_context(|| format!("cannot read {}", dir.display()))?;
    let mut out = Vec::new();
    for entry in entries {
        let path = entry?.path();
        let name = path.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
        if path.extension().is_some_and(|e| e == "lean") && !names.iter().any(|n| n == name) {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

/// Runs the workbench. The answer is no if a check failed.
fn test(options: &Options) -> Result<(Value, u8)> {
    // Both have files `NAME.lean`, and a new one would replace a proof by hand.
    if let (Some(proofs), Some(out)) = (&options.proofs, &options.out) {
        let same = proofs.canonicalize().is_ok_and(|p| out.canonicalize().is_ok_and(|o| o == p));
        ensure!(
            !same,
            "-o would write over your proofs in {}: give it another directory",
            proofs.display()
        );
    }
    let bench = Bench::read(&options.file)?;
    // A missing tool is no fault of the description.
    for (var, command) in [("HC_HS", "hc-hs"), ("HC_ORACLE", "hc-oracle")] {
        let tool = crate::tool(var, command);
        let started = Process::new(&tool).arg("--help").output();
        started.with_context(|| format!("cannot run {} (set {var})", tool.display()))?;
    }
    ensure!(
        options.programs.is_empty() || !bench.extra.replaced.is_empty(),
        "{}: --on needs a `replaces` block with the code that an operation stands for",
        bench.file
    );
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let dir = scratch.path(".");
    let mut reports = Vec::new();
    for instance in &bench.extra.instances {
        let mut report = check::Job { bench: &bench, instance, options, dir: &dir }.run()?;
        if !options.programs.is_empty() {
            report.estimate(&bench, &options.programs).with_context(|| bench.file.clone())?;
        }
        say(report.text(&bench).trim_end());
        reports.push(report);
    }
    // A folder can serve several files. Its other proofs matter only if one is missing here.
    if let (Some(dir), true) = (&options.proofs, reports.iter().any(|r| r.left.is_some())) {
        for file in unused(dir, &reports)? {
            eprintln!(
                "warning: {}: no operation of {} has this name, so the proof was not used",
                file.display(),
                options.file.display()
            );
        }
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
