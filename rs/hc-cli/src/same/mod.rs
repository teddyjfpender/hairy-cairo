//! `hc same`: do two versions of a contract behave in the same way?
//!
//! For each entry point the answer is `same`, which the Lean checker proves, `different`, which
//! comes with an input on which the official runner shows it, or `not decided`. With `--ignore-reads`,
//! `--ignore-panic-data` and `--ignore-out-of-gas` there are also weaker proofs, `same apart from …`. With
//! `--expect` the exit codes 0, 1 and 3 tell only about entry points that are not in the list.

mod callbacks;
mod claim;
mod class;
mod compare;
mod conditions;
mod expected;
mod low_gas;
pub(crate) mod markdown;
mod moved;
mod next;
pub(crate) mod report;
mod shown;
mod signatures;
mod words;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result};
use serde_json::{Value, json};

use self::claim::Scope;
use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::report::{Basis, Sink};
use crate::{diff, fresh, identity, names, process::word, scratch::Scratch};

/// Format of the JSON report.
const FORMAT: &str = "hc-same/v1";
pub(crate) const SUFFIX: &str = ".contract_class.json";
const CLAIM: &str = "Same means: the two Sierra programs make the same system calls with the same \
    data in the same order, end in the same way and return the same data, for all arguments, all \
    states and all answers of other contracts, if both programs get the same ones. The proof is about \
    Sierra, not about the machine code or the ABI.";
/// The claim about one program in two files.
const COMPARED: &str = "Same with the basis compared means: both classes have the same Sierra program, and the \
    entry point begins at the same function of it. There is nothing to prove.";
const GAS: &str = "Gas is not compared. One version can run out of gas where the other does not, and it \
    can give the contracts that it calls another amount.";
/// What a proof rests on besides Lean.
const TRUSTED: [&str; 3] = [
    "hc-check does what its Lean source says. The theorems same_sound and same_sound_funded are proved \
     in Lean. The binary, \
     the Lean compiler and your computer are not.",
    "The meaning that this source gives to the operations of Sierra. Chapter 29 of the specification \
     lists the files.",
    "hc-oracle, which contains the official library, reads the Sierra program from the class. hc reads \
     which function belongs to a selector.",
];

#[derive(Debug, clap::Args)]
#[expect(clippy::struct_excessive_bools, reason = "each flag is an option of its own")]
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
    /// Accept a weaker proof, `same apart from reads`: storage reads and questions for the execution
    /// info can differ. The report names what this proof assumes about them.
    #[arg(long)]
    ignore_reads: bool,
    /// Accept a weaker proof, `same apart from panic data`: both versions panic for the same calls, but the
    /// data can differ, for example the text of an error. The search ignores such a difference too.
    #[arg(long)]
    ignore_panic_data: bool,
    /// Accept a weaker proof, `same apart from running out of gas`: it is about the calls in which no
    /// withdrawal of gas fails. Two versions of the compiler can put the withdrawals at other places.
    #[arg(long)]
    ignore_out_of_gas: bool,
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

/// Does the checker prove this entry point the same, in the way that the user accepts?
pub(crate) fn settled(row: &Value) -> bool {
    Scope::of(row).is_some()
}

/// The entry points of a report, and the classes that only one version has or that have no entry point.
fn answers(classes: &[Value]) -> Vec<&Value> {
    let lonely =
        classes.iter().filter(|class| class["result"] == "no counterpart" || is_empty(class));
    let points = classes.iter().filter_map(|class| class["entry_points"].as_array()).flatten();
    lonely.chain(points).collect()
}

/// The rows of the report that `--expect` does not accept.
fn unexpected<'a>(classes: &'a [Value], judged: &Value) -> Vec<&'a Value> {
    let missed = |class: &Value, row: &Value| {
        judged["unexpected"].as_array().into_iter().flatten().any(|miss| {
            miss["class"] == class["name"]
                && miss["kind"] == row["kind"]
                && miss["selector"] == row["selector"]
        })
    };
    let rows = classes.iter().flat_map(|class| {
        let own = (class["result"] == "no counterpart" || is_empty(class)).then_some(class);
        let points = class["entry_points"].as_array().into_iter().flatten();
        own.into_iter().chain(points).filter(|row| missed(class, row))
    });
    rows.collect()
}

/// The report with its exit code. With `--expect`, the code and the next step are about the entry
/// points that nobody expected to change.
fn answer(options: &Options) -> Result<(Value, u8)> {
    let expected = options.expect.as_deref().map(expected::Expected::read).transpose()?;
    let mut value = report(options)?;
    let classes = value["classes"].as_array().map_or(&[][..], Vec::as_slice);
    let mut open = overall(classes.iter());
    let last = || next::interface(classes).or_else(|| next::source(classes));
    let mut step = next::step(options, &answers(classes)).or_else(last);
    let judged = expected.map(|list| list.judge(classes, options.entry.is_empty())).transpose()?;
    if let Some(judged) = &judged {
        let rows = unexpected(classes, judged);
        // Nothing that is left over is as good as `same`, but only here.
        open =
            if rows.is_empty() { Scope::default().word() } else { overall(rows.iter().copied()) };
        let remove = "remove or correct the lines of --expect that fit no answer, because they can hide a \
                      later change";
        step = next::step(options, &rows)
            .or_else(|| (judged["unused"] != json!([])).then(|| remove.to_owned()))
            .or_else(|| next::interface(classes));
    }
    value["next"] = json!(step);
    value["expected"] = json!(judged);
    let code = match open {
        "different" => FINDING,
        _ if claim::ALL.iter().any(|scope| open == scope.word()) => 0,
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
        let next = built(directory);
        return Err(Problem::new(Code::Usage, reason, next).into());
    }
    Ok(found)
}

/// What to give in place of a directory without classes. A project has them in a directory of its own.
fn built(directory: &Path) -> String {
    let shown = |path: &Path| word(&path.to_string_lossy());
    let mut places: Vec<PathBuf> = ["dev", "release"]
        .map(|profile| directory.join("target").join(profile))
        .into_iter()
        .filter(|place| {
            let files = crate::report::files(place);
            files.iter().any(|file| file.to_string_lossy().ends_with(SUFFIX))
        })
        .collect();
    if let Some(first) = places.pop() {
        let other = places.pop();
        let other = other.map_or(String::new(), |other| format!(" or {}", shown(&other)));
        return format!("give {}{other}, where the classes of this project are", shown(&first));
    }
    if directory.join("Scarb.toml").is_file() {
        return format!(
            "run `scarb build` in {}, and give {}",
            shown(directory),
            shown(&directory.join("target/dev"))
        );
    }
    "run `scarb build`, and give the directory target/dev".into()
}

/// The names of the entry points in the ABI of these class files, or of the files in a directory.
fn known_entries(files: &[&PathBuf]) -> Vec<String> {
    let all = files.iter().flat_map(|path| {
        if path.is_dir() {
            classes(path).unwrap_or_default().into_values().collect()
        } else {
            vec![(*path).clone()]
        }
    });
    let read = all.filter_map(|path| crate::class::load(&path).ok());
    let names =
        read.flat_map(|(_, class)| names::interface(&crate::class::abi(&class)).into_values());
    names.collect::<BTreeSet<String>>().into_iter().collect()
}

/// Each name of `--entry` must fit an entry point of a compared class. A name with a mistake must not
/// hide behind a right one. `files` are the classes or directories that the command read.
pub(crate) fn require_entries<'a>(
    wanted: &[String],
    classes: &[Value],
    files: impl IntoIterator<Item = &'a PathBuf>,
) -> Result<()> {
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
    let files: Vec<&PathBuf> = files.into_iter().collect();
    Err(problem::unknown_entry(name, &known_entries(&files)).into())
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
        let names: BTreeSet<_> = olds.keys().chain(news.keys()).collect();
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
        require_entries(&options.entry, &rows, [old, new])?;
    }
    moved::find(&mut rows);
    let mut counts = BTreeMap::from(
        ["different", "not decided", "no counterpart"].map(|result| (result, 0usize)),
    );
    counts.extend(claim::ALL.map(|scope| (scope.word(), 0)));
    for row in rows.iter().filter_map(|row| row["entry_points"].as_array()).flatten() {
        if let Some(count) = row["result"].as_str().and_then(|result| counts.get_mut(result)) {
            *count += 1;
        }
    }
    let same = |basis: Basis| {
        let points = rows.iter().filter_map(|row| row["entry_points"].as_array()).flatten();
        points.filter(|row| row["result"] == claim::SAME && row["basis"] == basis.word()).count()
    };
    let compared = same(Basis::Compared);
    let same = json!({ "proved": same(Basis::Proved), "compared": compared });
    let lonely = rows.iter().filter(|row| row["result"] == "no counterpart").count();
    let class_counts = json!({ "compared": rows.len() - lonely, "no counterpart": lonely });
    let tools = tools.join().map_err(|_| anyhow::anyhow!("reading the programs"))?;
    let mut report = json!({
        "format": FORMAT, "result": overall(rows.iter()), "next": null, "claim": CLAIM, "gas": GAS,
        "trusted": TRUSTED, "old": old, "new": new, "classes": rows, "counts": counts,
        "same_by": same, "claim_compared": (compared > 0).then_some(COMPARED),
        "class_counts": class_counts, "programs": tools,
    });
    for (field, meaning) in claim::meanings(options) {
        report[field] = json!(meaning);
    }
    Ok(report)
}

/// Where the ABI of a class does not fit its entry points.
fn gaps(class: &class::Class) -> Value {
    if !class.abi.is_array() {
        return Value::Null;
    }
    json!({ "no_entry_point": class.absent(), "not_in_abi": class.unlisted() })
}

/// What the ABI says in another way about this entry point, although its data can be the same.
fn marks(abi: &Value, row: &Value) -> Value {
    let changes = abi["changes"].as_array().into_iter().flatten().filter(|change| {
        let function = change["item"] == "function" && row["kind"] == "external";
        change["name"] == row["name"]
            && (function || change["item"] == row["kind"])
            && change["effect"] != "compatible"
            && row["result"] != "no counterpart"
    });
    changes.map(|c| json!({ "what": c["what"], "effect": c["effect"] })).collect()
}

/// A class that is in both versions and has no entry point in either of them, in the report or in the list
/// of `--expect`.
pub(crate) fn is_empty(row: &Value) -> bool {
    let entries = row["entry_points"].as_array();
    row["result"] == "not decided" && entries.map_or(row["name"].is_null(), Vec::is_empty)
}

/// The answer for several rows together. No row is no answer: nothing was compared.
fn overall<'a>(mut rows: impl Iterator<Item = &'a Value> + Clone) -> &'static str {
    if rows.clone().any(|row| row["result"] == "different") {
        return "different";
    }
    if rows.clone().next().is_none() {
        return "not decided";
    }
    let all = rows.try_fold(Scope::default(), |all, row| Some(all.and(Scope::of(row)?)));
    all.map_or("not decided", Scope::word)
}

/// A class that only one version has. Nothing of it was compared.
fn single_class(
    name: &str,
    path: &Path,
    side: &str,
    check: &mut fresh::Check,
    options: &Options,
) -> Result<Value> {
    let source = if side == "old" { check.old(path)? } else { check.file(path)? };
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

fn compare_classes(
    name: &str,
    old: &Path,
    new: &Path,
    check: &mut fresh::Check,
    options: &Options,
) -> Result<Value> {
    let sources = [check.old(old)?, check.file(new)?];
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let old = class::Class::read(old, &scratch.path("old"))?;
    let new = class::Class::read(new, &scratch.path("new"))?;
    let mut rows = compare::entry_points(&old, &new, &scratch, options)?;
    // Nothing in the same file has changed.
    let one = old.identity["file_sha256"] == new.identity["file_sha256"];
    let left_out = if one { 0 } else { compare::left_out(&old, &new, options) };
    let only = (!options.entry.is_empty()).then_some(rows.as_slice());
    let abi = diff::abis(&old.abi, &new.abi, &BTreeSet::new(), only);
    for row in &mut rows {
        row["abi_changes"] = marks(&abi, row);
    }
    Ok(json!({
        "name": name, "result": overall(rows.iter()), "old": old.path, "new": new.path,
        "abi": abi,
        "source_places": { "old": old.has_places, "new": new.has_places },
        "identity": { "old": old.identity, "new": new.identity },
        "abi_gaps": { "old": gaps(&old), "new": gaps(&new) },
        "source_check": { "old": sources[0], "new": sources[1] },
        "callbacks": callbacks::of(&rows, left_out),
        "entry_points": rows,
    }))
}
