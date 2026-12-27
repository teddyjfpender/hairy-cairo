//! `hc review`: one page about a new version of a contract, for a pull request.
//!
//! It runs `hc same`, `hc diff`, `hc upgrade-check` and, with `--gas`, `hc gas diff`, and joins their JSON reports.
//! It compares nothing itself. A part without a whole report is `failed`, and what a part does not say in a
//! word that is known here is `unknown`.

mod lines;
mod page;
mod part;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::Result;
use serde_json::{Value, json};

use self::part::Part;
use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::process::word;
use crate::report::Sink;
use crate::upgrade::expected::Expected;
use crate::{fresh, gas, same};

/// Format of the JSON report.
const FORMAT: &str = "hc-review/v1";
const CLAIM: &str = "Each line says how it is known. Only a line with the word proved is a proof, with the \
    assumptions in the report of its part. No line says that the new version is right.";

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// Old version: a Scarb project that is built, a Sierra class (`*.contract_class.json`), or a directory with
    /// such files.
    old: PathBuf,
    /// New version, of the same kind.
    new: PathBuf,
    /// Take the classes from here and not from `target` of the two projects: two files, or two directories.
    #[arg(long, num_args = 2, value_name = "PATH")]
    classes: Vec<PathBuf>,
    /// Also compare the gas: a file of `hc gas --report` for the old version, or its package directory, and
    /// the package directory of the new version. Both directories need their saved traces.
    #[arg(long, num_args = 2, value_name = "PATH")]
    gas: Vec<PathBuf>,
    /// Fail with exit code 1 if a call costs more than this above the old version: `1%` or `5000`.
    /// Give it again for an entry point with a limit of its own: `Token.transfer=20%`, or for the calls that
    /// end with a panic in both versions: `panics=20%`.
    #[arg(long, value_name = "LIMIT", value_parser = gas::increase, requires = "gas")]
    max_increase: Vec<String>,
    /// Leave out the storage, for example because you have no source of the old version. The page says so.
    #[arg(long)]
    no_storage: bool,
    /// Only this package of a Scarb workspace.
    #[arg(long, short = 'p', value_name = "NAME")]
    package: Vec<String>,
    /// Scarb profile.
    #[arg(long, default_value = "release", value_name = "NAME")]
    profile: String,
    /// You know that this foreign build plugin adds no storage, for example because it only makes tests. The command
    /// does not run it. Can be given more than once.
    #[arg(long, value_name = "NAME")]
    trust_plugin: Vec<String>,
    /// Inputs to try for each entry point that is not proved.
    #[arg(long, value_name = "COUNT")]
    inputs: Option<usize>,
    /// Time limit for each entry point, once for the proof and once for the search.
    #[arg(long, value_name = "SECONDS", value_parser = clap::value_parser!(u64).range(1..=86400))]
    timeout: Option<u64>,
    /// A file with findings that somebody has reviewed, with a reason for each.
    #[arg(long, value_name = "FILE")]
    accept: Option<PathBuf>,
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
    #[command(flatten)]
    fresh: fresh::Stale,
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let read = files(options);
    let mut inputs = vec![options.old.as_path(), &options.new];
    inputs.extend(read.iter().map(PathBuf::as_path));
    let sink = Sink {
        command: "review",
        json: options.json,
        report: options.report.as_ref(),
        markdown: options.markdown.as_ref(),
        inputs,
    };
    let make = || {
        let value = review(options)?;
        let code = match value["result"].as_str() {
            Some("clear") => 0,
            Some("finding") => FINDING,
            // A gate that accepts what is unknown must not accept a check that did not work.
            Some("failed") => ERROR,
            _ if options.allow_unknown => 0,
            _ => UNKNOWN,
        };
        Ok((value, code))
    };
    sink.run(make, page::text, page::markdown)
        .unwrap_or_else(|error| problem::print("review", options.json, ERROR, &error))
}

/// The files that the parts read, as far as they are known before. No report replaces one of them.
fn files(options: &Options) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = options.accept.iter().cloned().collect();
    for side in classes(options) {
        // A directory without classes is an error of the parts.
        out.extend(same::classes(&side).unwrap_or_default().into_values());
        out.push(side);
    }
    // With --classes, nobody reads these. They can still be the last copy of a deployed class.
    for project in [&options.old, &options.new].into_iter().filter(|path| is_project(path)) {
        out.extend(crate::report::built(project));
    }
    for side in &options.gas {
        out.extend(crate::report::files(&side.join(gas::foundry::TRACES)));
        out.push(side.clone());
    }
    out
}

fn is_project(path: &Path) -> bool {
    path.join("Scarb.toml").is_file()
}

/// Where the classes of both versions are. Scarb writes those of a member of a workspace next to the
/// manifest of the workspace.
fn classes(options: &Options) -> [PathBuf; 2] {
    if let [old, new] = &options.classes[..] {
        return [old.clone(), new.clone()];
    }
    [&options.old, &options.new].map(|path| {
        if !is_project(path) {
            return path.clone();
        }
        let built = |root: &Path| root.join("target").join(&options.profile);
        let full = std::path::absolute(path).unwrap_or_else(|_| path.clone());
        let above = full.ancestors().skip(1).filter(|root| is_project(root)).map(built);
        let own = built(path);
        if own.is_dir() { own } else { above.into_iter().find(|dir| dir.is_dir()).unwrap_or(own) }
    })
}

fn arguments(options: &[(&str, Option<String>)]) -> Vec<String> {
    let given =
        options.iter().filter_map(|(name, value)| Some([(*name).to_owned(), value.clone()?]));
    given.flatten().collect()
}

fn parts(options: &Options) -> Result<Vec<Part>> {
    let [old, new] = classes(options);
    let stale = options.fresh.allowed().then(|| "--allow-stale".to_owned());
    let missing = [&old, &new].into_iter().find(|path| !path.exists());
    let code = |command: &'static str, mut more: Vec<String>| {
        let Some(path) = missing else {
            more.extend(stale.clone());
            return Part::run(command, more, &[&old, &new]);
        };
        let build = match options.profile.as_str() {
            "dev" => "scarb build".to_owned(),
            "release" => "scarb --release build".to_owned(),
            other => format!("scarb --profile {} build", word(other)),
        };
        let reason = format!("there are no built classes in {}", path.display());
        let next = format!("run {build} in both versions, or name the classes with --classes");
        Ok(Part::failed(command, &reason, Some(&next)))
    };
    let search = [
        ("--inputs", options.inputs.map(|n| n.to_string())),
        ("--timeout", options.timeout.map(|n| n.to_string())),
    ];
    let mut out = vec![
        code("same", arguments(&search))?,
        // A larger class cannot be declared.
        code("diff", vec!["--max-casm".into(), "100%".into()])?,
    ];
    out.push(if options.no_storage {
        Part::left_out("upgrade-check", "--no-storage")
    } else if let Some(path) = [&options.old, &options.new].into_iter().find(|path| !is_project(path)) {
        let reason = format!("{} is no Scarb project, and a class has no types of its storage", path.display());
        let next = "give the projects as OLD and NEW, and the classes with --classes, or leave the storage out \
                    with --no-storage";
        Part::not_run("upgrade-check", &reason, next)
    } else {
        let mut more = arguments(&[("--profile", Some(options.profile.clone()))]);
        let lists = [("--package", &options.package), ("--trust-plugin", &options.trust_plugin)];
        for (name, values) in lists {
            more.extend(values.iter().flat_map(|value| [name.to_owned(), value.clone()]));
        }
        Part::run("upgrade-check", more, &[&options.old, &options.new])?
    });
    out.push(if let [old, new] = &options.gas[..] {
        let limits = options.max_increase.iter();
        let more = limits.flat_map(|limit| ["--max-increase".to_owned(), limit.clone()]).collect();
        Part::run("gas diff", more, &[old, new])?
    } else {
        Part::left_out("gas diff", "no --gas")
    });
    Ok(out)
}

/// The worst answer of the lines that nobody accepted.
fn total<'a>(open: impl Iterator<Item = &'a Value>) -> &'static str {
    let mut worst = "clear";
    for line in open {
        worst = match (worst, line["weight"].as_str()) {
            (_, Some("finding")) | ("finding", _) => "finding",
            (_, Some("failed")) | ("failed", _) => "failed",
            _ => "unknown",
        };
    }
    worst
}

fn next(result: &str, open: &[&Value], unused: bool) -> Option<String> {
    let review =
        "Then put the line of each reviewed answer with a reason into the file of --accept";
    match result {
        "finding" => Some(format!(
            "correct the new version, or make sure that each change is wanted. {review}"
        )),
        "clear" => unused.then(|| "remove the lines of --accept that fit no answer".to_owned()),
        _ => {
            let mut step = open.iter().filter(|line| line["weight"] == result);
            let step = step.find_map(|line| line["next"].as_str());
            Some(step.map_or_else(
                || format!("read the source at each unknown line. {review}"),
                str::to_owned,
            ))
        }
    }
}

fn review(options: &Options) -> Result<Value> {
    if let Some(gone) = [&options.old, &options.new].into_iter().find(|path| !path.exists()) {
        let reason = format!("{} does not exist", gone.display());
        let next = "give two projects, two class files or two directories with class files";
        return Err(Problem::new(Code::Usage, reason, next).into());
    }
    // Without this, a pair that is given twice would look like none.
    for (name, pair) in [("--classes", &options.classes), ("--gas", &options.gas)] {
        if !matches!(pair.len(), 0 | 2) {
            let reason = format!("{name} is there more than once");
            return Err(Problem::new(Code::Usage, reason, "give one pair OLD NEW").into());
        }
    }
    let accept = options.accept.as_deref();
    let expected = accept.map(|path| Expected::read(path, &lines::RESULTS)).transpose()?;
    let parts = parts(options)?;
    let mut rows = lines::all(&parts, !options.max_increase.is_empty())?;
    let unused = expected.as_ref().map(|expected| expected.accept(&mut rows));
    let lines: Vec<Value> = rows
        .iter_mut()
        .filter_map(|row| row["findings"].as_array_mut().map(std::mem::take))
        .flatten()
        .collect();
    let open: Vec<&Value> = lines.iter().filter(|line| line["accepted"].is_null()).collect();
    let result = total(open.iter().copied());
    let next = next(result, &open, unused.as_ref().is_some_and(|unused| !unused.is_empty()));
    let left_out: Vec<&str> = parts.iter().filter(|part| !part.asked()).map(Part::title).collect();
    // One number for each way in which something is known. They are never added up.
    let mut open_by: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    for line in &open {
        let [basis, result] =
            ["basis", "result"].map(|key| line[key].as_str().unwrap_or("unknown"));
        *open_by.entry(basis).or_default().entry(result).or_default() += 1;
    }
    Ok(json!({
        "format": FORMAT, "result": result, "next": next, "claim": CLAIM, "old": options.old, "new": options.new,
        "left_out": left_out, "open_by_basis": open_by, "lines": lines,
        "expected": expected.map(|list| list.file), "unused_lines": unused,
        "parts": parts.iter().map(Part::json).collect::<Vec<_>>(),
    }))
}

/// A command line that a reader can repeat.
fn shown(command: &str, arguments: &[String]) -> String {
    let words: Vec<String> = arguments.iter().map(|text| word(text)).collect();
    format!("hc {command} {}", words.join(" ")).trim_end().to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_worst_answer_counts() {
        let sum = |words: &[&str]| {
            let lines: Vec<Value> = words.iter().map(|word| json!({ "weight": word })).collect();
            total(lines.iter())
        };
        assert_eq!(sum(&[]), "clear");
        assert_eq!(sum(&["unknown"]), "unknown");
        assert_eq!(sum(&["failed", "unknown"]), "failed");
        assert_eq!(sum(&["unknown", "failed"]), "failed");
        assert_eq!(sum(&["failed", "finding", "unknown"]), "finding");
        assert_eq!(sum(&["a word that nobody knows"]), "unknown");
    }
}
