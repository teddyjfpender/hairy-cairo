//! `hc same`: do two versions of a contract behave in the same way?
//!
//! For each entry point the answer is `same`, which the Lean checker proves, `different`, which
//! comes with an input on which the official runner shows it, or `not decided`. With `--expect` the
//! exit codes 0, 1 and 3 tell only about entry points that are not in the list.

mod class;
mod compare;
mod expected;
mod markdown;
mod report;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result};
use serde_json::{Value, json};

use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::report::{Basis, Sink};
use crate::{fresh, identity, names, scratch::Scratch};

/// Format of the JSON report.
const FORMAT: &str = "hc-same/v1";
pub(crate) const SUFFIX: &str = ".contract_class.json";
const CLAIM: &str = "Same means: the two Sierra programs make the same system calls with the same \
    data in the same order, end in the same way and return the same data, for all arguments and \
    all states. The proof is about Sierra, not about the machine code.";
const GAS: &str = "Gas is not compared. One version can run out of gas where the other does not, and it \
    can give the contracts that it calls another amount.";
/// What a proof rests on besides Lean.
const TRUSTED: [&str; 3] = [
    "hc-check does what its Lean source says. The theorem same_sound is proved in Lean. The binary, \
     the Lean compiler and your computer are not.",
    "The meaning that this source gives to the operations of Sierra. Chapter 29 of the specification \
     lists the files.",
    "hc-oracle, which contains the official library, reads the Sierra program from the class. hc reads \
     which function belongs to a selector.",
];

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
    /// Also write a short summary in Markdown to a file, for a pull request.
    #[arg(long, value_name = "FILE")]
    markdown: Option<PathBuf>,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
    /// A file that names the entry points whose behaviour you mean to change. The exit code then
    /// tells only about the others.
    #[arg(long, value_name = "FILE")]
    expect: Option<PathBuf>,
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

/// The report with its exit code. With `--expect`, the code and the next step are about the entry
/// points that nobody expected to change.
fn answer(options: &Options) -> Result<(Value, u8)> {
    let expected = options.expect.as_deref().map(expected::Expected::read).transpose()?;
    let mut value = report(options)?;
    let classes = value["classes"].as_array().map_or(&[][..], Vec::as_slice);
    let mut open = overall(classes.iter());
    // Nothing that is left over is as good as `same`, but only here.
    let rest = |rows: &[Value]| if rows.is_empty() { "same" } else { overall(rows.iter()) };
    let judged = expected.map(|list| list.judge(classes, options.entry.is_empty())).transpose()?;
    if let Some(rows) = judged.as_ref().and_then(|judged| judged["unexpected"].as_array()) {
        open = rest(rows);
        let unused = judged.as_ref().is_some_and(|judged| judged["unused"] != json!([]));
        let remove = unused.then_some(
            "remove or correct the lines of --expect that fit no answer, because they can hide a \
             later change",
        );
        value["next"] = json!(next(rows.iter()).or(remove));
    }
    value["expected"] = json!(judged);
    let code = match open {
        "same" => 0,
        "different" => FINDING,
        _ if options.allow_unknown => 0,
        _ => UNKNOWN,
    };
    Ok((value, code))
}

pub(crate) fn run(options: &Options) -> ExitCode {
    // A directory without classes is an error of the comparison.
    let read = [&options.old, &options.new].map(|side| classes(side).unwrap_or_default());
    let mut inputs = vec![options.old.as_path(), &options.new];
    inputs.extend(options.expect.as_deref());
    inputs.extend(read.iter().flat_map(BTreeMap::values).map(PathBuf::as_path));
    let sink = Sink {
        command: "same",
        json: options.json,
        report: options.report.as_ref(),
        markdown: options.markdown.as_ref(),
        inputs,
    };
    let text = |value: &Value| report::text(value) + &markdown::expected(value);
    sink.run(|| answer(options), text, markdown::markdown)
        .unwrap_or_else(|error| problem::print("same", options.json, ERROR, &error))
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
        let reason = format!("{} has no files *{SUFFIX}", directory.display());
        let next = "run `scarb build`, and give the directory target/dev";
        return Err(Problem::new(Code::Usage, reason, next).into());
    }
    Ok(found)
}

/// Each name of `--entry` must fit an entry point of a compared class. A name with a mistake must not
/// hide behind a right one.
pub(crate) fn require_entries(wanted: &[String], classes: &[Value]) -> Result<()> {
    let rows = || classes.iter().filter_map(|row| row["entry_points"].as_array()).flatten();
    let known = |want: &String| {
        rows().any(|row| {
            let selector = row["selector"].as_str().unwrap_or_default();
            row["name"] == **want
                || names::fits(want, selector)
                || (want.starts_with("0x") && names::normal(want) == selector)
        })
    };
    let Some(name) = wanted.iter().find(|want| !known(want)) else { return Ok(()) };
    Err(Problem::new(
        Code::UnknownEntryPoint,
        format!("no class has an entry point {name}"),
        "correct the name, or leave out --entry to see all entry points",
    )
    .into())
}

/// A file cannot be compared with a directory.
pub(crate) fn mixed() -> Problem {
    let reason = "one of the two is a directory, and the other is not";
    Problem::new(Code::Usage, reason, "give two class files or two directories")
}

fn report(options: &Options) -> Result<Value> {
    let (old, new) = (&options.old, &options.new);
    let tools = identity::tools();
    let mut check = fresh::Check::new(&options.fresh);
    let mut rows = Vec::new();
    if old.is_dir() && new.is_dir() {
        let (olds, news) = (classes(old)?, classes(new)?);
        let names: std::collections::BTreeSet<_> = olds.keys().chain(news.keys()).collect();
        for name in names {
            rows.push(match (olds.get(name), news.get(name)) {
                (Some(a), Some(b)) => compare_classes(name, a, b, &mut check, options)?,
                (Some(path), None) => single_class(name, path, "old", &mut check, options)?,
                (None, Some(path)) => single_class(name, path, "new", &mut check, options)?,
                (None, None) => continue,
            });
        }
    } else if old.is_dir() || new.is_dir() {
        return Err(mixed().into());
    } else {
        let name = new.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let name = name.strip_suffix(SUFFIX).unwrap_or(&name);
        rows.push(compare_classes(name, old, new, &mut check, options)?);
    }
    if !options.entry.is_empty() {
        rows.retain(|row| row["entry_points"].as_array().is_some_and(|list| !list.is_empty()));
        require_entries(&options.entry, &rows)?;
    }
    let mut counts = BTreeMap::from(
        ["same", "different", "not decided", "no counterpart"].map(|result| (result, 0usize)),
    );
    for row in rows.iter().filter_map(|row| row["entry_points"].as_array()).flatten() {
        if let Some(count) = row["result"].as_str().and_then(|result| counts.get_mut(result)) {
            *count += 1;
        }
    }
    let points = rows.iter().filter_map(|row| row["entry_points"].as_array()).flatten();
    let whole = |row: &&Value| row["result"] == "no counterpart" || is_empty(row);
    let next = next(rows.iter().filter(whole).chain(points));
    let lonely = rows.iter().filter(|row| row["result"] == "no counterpart").count();
    let class_counts = json!({ "compared": rows.len() - lonely, "no counterpart": lonely });
    let tools = tools.join().map_err(|_| anyhow::anyhow!("reading the programs"))?;
    Ok(json!({
        "format": FORMAT, "result": overall(rows.iter()), "next": next, "claim": CLAIM, "gas": GAS,
        "trusted": TRUSTED, "old": old, "new": new, "classes": rows, "counts": counts,
        "class_counts": class_counts, "programs": tools,
    }))
}

/// Where the ABI of a class does not fit its entry points.
fn gaps(class: &class::Class) -> Value {
    if !class.abi.is_array() {
        return Value::Null;
    }
    json!({ "no_entry_point": class.absent(), "not_in_abi": class.unlisted() })
}

/// A class that is in both versions and has no entry point in either of them, in the report or in the list
/// of `--expect`.
fn is_empty(row: &Value) -> bool {
    let entries = row["entry_points"].as_array();
    row["result"] == "not decided" && entries.map_or(row["name"].is_null(), Vec::is_empty)
}

/// The answer for several rows together. No row is no answer: nothing was compared.
fn overall<'a>(mut rows: impl Iterator<Item = &'a Value> + Clone) -> &'static str {
    if rows.clone().any(|row| row["result"] == "different") {
        "different"
    } else if rows.clone().next().is_some() && rows.all(|row| row["result"] == "same") {
        "same"
    } else {
        "not decided"
    }
}

/// A class that only one version has. Nothing of it was compared.
fn single_class(
    name: &str,
    path: &Path,
    side: &str,
    check: &mut fresh::Check,
    options: &Options,
) -> Result<Value> {
    let source = check.file(path)?;
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let class = class::Class::read(path, &scratch.path(side))?;
    let mut row = json!({
        "name": name, "result": "no counterpart", "basis": Basis::Compared.word(), "only_in": side,
        "entry_points": compare::alone(&class, side, options),
    });
    row[side] = json!(class.path);
    row["identity"][side] = class.identity;
    row["source_check"][side] = source;
    Ok(row)
}

/// What to do with the answers for these entry points and classes, or nothing if all are the same.
fn next<'a>(mut rows: impl Iterator<Item = &'a Value> + Clone) -> Option<&'static str> {
    let has = |result: &str| rows.clone().any(|row| row["result"] == result);
    if has("different") {
        Some(
            "look at `difference` of each different entry point. If the change is not meant, undo it. \
             If it is, add a test for it",
        )
    } else if rows.clone().any(|row| row["result"] == "not decided" && !is_empty(row)) {
        Some(
            "nothing is known about the entry points that are not decided. Read the code at \
             `obstacle` and the lines in `search` that no input ran, and test it, or compare after \
             each small edit",
        )
    } else if rows.clone().any(is_empty) {
        Some(
            "a class without an entry point has nothing to compare. Give the class that you deploy, or \
             use `hc diff` for its ABI",
        )
    } else if rows.any(|row| row["result"] != "same") {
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
        "identity": { "old": old.identity, "new": new.identity },
        "abi_gaps": { "old": gaps(&old), "new": gaps(&new) },
        "source_check": { "old": sources[0], "new": sources[1] },
        "entry_points": rows,
    }))
}
