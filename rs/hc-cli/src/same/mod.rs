//! `hc same`: do two versions of a contract behave in the same way?
//!
//! For each entry point the answer is `same`, which the Lean checker proves, `different`, which
//! comes with an input on which the official runner shows it, or `not decided`.

mod class;
mod compare;
mod report;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::report::{Basis, Sink};
use crate::{fresh, scratch::Scratch};

/// Format of the JSON report.
const FORMAT: &str = "hc-same/v1";
pub(crate) const SUFFIX: &str = ".contract_class.json";
const CLAIM: &str = "Same means: the two Sierra programs make the same system calls with the same \
    data in the same order, end in the same way and return the same data, for all arguments and \
    all states. The proof is about Sierra, not about the machine code.";
const GAS: &str = "Gas is not compared. One version can run out of gas where the other does not, and it \
    can give the contracts that it calls another amount.";

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// Old version: a Sierra class (`*.contract_class.json`), or a directory with such files.
    old: PathBuf,
    /// New version, of the same kind.
    new: PathBuf,
    /// Only this entry point, by name or selector. Can be given more than once.
    #[arg(long, value_name = "NAME")]
    entry: Vec<String>,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Do not run entry points that are not proved to look for a difference.
    #[arg(long)]
    no_search: bool,
    /// Inputs to try for each entry point that is not proved.
    #[arg(long, value_name = "COUNT", default_value_t = 2000)]
    inputs: usize,
    /// Time limit for each entry point, once for the proof and once for the search.
    #[arg(long, value_name = "SECONDS", default_value_t = 30, value_parser = clap::value_parser!(u64).range(1..=86400))]
    timeout: u64,
    /// The same seed gives the same inputs.
    #[arg(long, value_name = "NUMBER", default_value_t = 1)]
    seed: u64,
    /// Programs that run at the same time. The default is half of the processors, up to 4.
    #[arg(long, value_name = "COUNT", value_parser = clap::value_parser!(u16).range(1..=256))]
    jobs: Option<u16>,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
    #[command(flatten)]
    fresh: fresh::Stale,
}

impl Options {
    fn jobs(&self) -> usize {
        self.jobs.map_or_else(
            || std::thread::available_parallelism().map_or(1, |n| (n.get() / 2).clamp(1, 4)),
            usize::from,
        )
    }
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let sink = Sink {
        json: options.json,
        file: options.report.as_ref(),
        inputs: &[&options.old, &options.new],
    };
    let done = report(options).and_then(|value| {
        let code = match value["result"].as_str() {
            Some("same") => 0,
            Some("different") => FINDING,
            _ if options.allow_unknown => 0,
            _ => UNKNOWN,
        };
        sink.finish(value, code, report::text)
    });
    done.unwrap_or_else(|error| problem::print("same", options.json, ERROR, &error))
}

/// The classes in a directory, by file name.
pub(crate) fn classes(directory: &Path) -> Result<BTreeMap<String, PathBuf>> {
    let mut found = BTreeMap::new();
    let entries =
        std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in entries {
        let path = entry?.path();
        let name = path.file_name().map(|name| name.to_string_lossy().into_owned());
        if let Some(name) = name.as_deref().and_then(|name| name.strip_suffix(SUFFIX)) {
            found.insert(name.to_owned(), path);
        }
    }
    if found.is_empty() {
        bail!("{} has no files *{SUFFIX}. Run scarb build first", directory.display());
    }
    Ok(found)
}

fn report(options: &Options) -> Result<Value> {
    let (old, new) = (&options.old, &options.new);
    let mut check = fresh::Check::new(&options.fresh);
    let mut rows = Vec::new();
    if old.is_dir() && new.is_dir() {
        let (olds, news) = (classes(old)?, classes(new)?);
        let names: std::collections::BTreeSet<_> = olds.keys().chain(news.keys()).collect();
        for name in names {
            rows.push(match (olds.get(name), news.get(name)) {
                (Some(a), Some(b)) => compare_classes(name, a, b, &mut check, options)?,
                (a, _) => json!({
                    "name": name, "result": "no counterpart", "basis": Basis::Compared.word(),
                    "only_in": if a.is_some() { "old" } else { "new" }, "entry_points": [],
                }),
            });
        }
    } else if old.is_dir() || new.is_dir() {
        bail!("give two class files or two directories");
    } else {
        let name = new.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let name = name.strip_suffix(SUFFIX).unwrap_or(&name);
        rows.push(compare_classes(name, old, new, &mut check, options)?);
    }
    if !options.entry.is_empty() {
        rows.retain(|row| row["entry_points"].as_array().is_some_and(|list| !list.is_empty()));
        if rows.is_empty() {
            return Err(Problem::new(
                Code::UnknownEntryPoint,
                format!("no class has an entry point {}", options.entry.join(", ")),
                "leave out --entry to see all entry points",
            )
            .into());
        }
    }
    let mut counts = BTreeMap::from(
        ["same", "different", "not decided", "no counterpart"].map(|result| (result, 0usize)),
    );
    for row in rows.iter().filter_map(|row| row["entry_points"].as_array()).flatten() {
        if let Some(count) = row["result"].as_str().and_then(|result| counts.get_mut(result)) {
            *count += 1;
        }
    }
    let result = overall(rows.iter());
    Ok(json!({
        "format": FORMAT, "result": result, "next": next(result, &counts), "claim": CLAIM, "gas": GAS,
        "old": old, "new": new, "classes": rows, "counts": counts,
    }))
}

/// The answer for several rows together.
fn overall<'a>(mut rows: impl Iterator<Item = &'a Value> + Clone) -> &'static str {
    if rows.clone().any(|row| row["result"] == "different") {
        "different"
    } else if rows.all(|row| row["result"] == "same") {
        "same"
    } else {
        "not decided"
    }
}

/// What to do with the answer, or nothing if every entry point is the same.
fn next(result: &str, counts: &BTreeMap<&str, usize>) -> Option<&'static str> {
    let has = |result| counts.get(result).is_some_and(|&count| count > 0);
    if has("different") {
        Some(
            "look at `difference` of each different entry point. If the change is not meant, undo it. \
             If it is, add a test for it",
        )
    } else if has("not decided") {
        Some(
            "nothing is known about the entry points that are not decided. Read the code at \
             `obstacle` and test it, or compare after each small edit",
        )
    } else if result != "same" {
        Some("check that the classes and entry points of only one version are meant")
    } else {
        None
    }
}

fn compare_classes(
    name: &str,
    old: &Path,
    new: &Path,
    check: &mut fresh::Check,
    options: &Options,
) -> Result<Value> {
    let sources = [check.file(old)?, check.file(new)?];
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let old = class::Class::read(old, &scratch.path("old"))?;
    let new = class::Class::read(new, &scratch.path("new"))?;
    let rows = compare::entry_points(&old, &new, &scratch, options)?;
    Ok(json!({
        "name": name, "result": overall(rows.iter()), "old": old.path, "new": new.path,
        "abi": { "result": if old.abi == new.abi { "equal" } else { "not equal" }, "basis": Basis::Compared.word() },
        "source_places": { "old": old.has_places, "new": new.has_places },
        "source_check": { "old": sources[0], "new": sources[1] },
        "entry_points": rows,
    }))
}
