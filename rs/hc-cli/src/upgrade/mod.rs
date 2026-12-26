//! `hc upgrade-check`: does the storage of a new version fit what the deployed one has written?
//!
//! The layouts come from the source of both versions, as the pinned compiler reads it. The classes that the
//! same compiler makes of them show addresses that no variable has, and who can replace the class.

pub(crate) mod code;
pub(crate) mod expected;
mod fit;
pub(crate) mod interface;
mod layout;
mod renamed;
pub(crate) mod report;
mod side;
mod slots;
mod space;
#[cfg(test)]
mod truth;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::Result;
use hc_core::sha256_hex;
use serde_json::{Value, json};

use self::expected::{Expected, MARK, RESULTS};
use self::side::{Contract, Side};
use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::report::{Basis, Sink};

const FORMAT: &str = "hc-upgrade-check/v1";
const CLAIM: &str = "This compares the declared storage of two sources and is not a proof. It does not show that the \
    old source is the deployed class, and it does not test the code of the new version or of a migration.";

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// The source of the deployed version: a directory with a Scarb.toml.
    old: PathBuf,
    /// The source of the new version.
    new: PathBuf,
    /// Only this contract, by name or path. Write OLD=NEW if it has another name now. Can be given more than
    /// once.
    #[arg(long, value_name = "NAME")]
    only: Vec<String>,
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
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let mut inputs = vec![options.old.as_path(), &options.new];
    inputs.extend(options.accept.as_deref());
    let built: Vec<PathBuf> = [&options.old, &options.new]
        .into_iter()
        .flat_map(|path| crate::report::built(path))
        .collect();
    inputs.extend(built.iter().map(PathBuf::as_path));
    let sink = Sink {
        command: "upgrade-check",
        json: options.json,
        report: options.report.as_ref(),
        markdown: options.markdown.as_ref(),
        inputs,
    };
    let make = || {
        let value = check(options)?;
        let code = match value["result"].as_str() {
            Some("fits") => 0,
            Some("changed") => FINDING,
            _ => UNKNOWN,
        };
        Ok((value, code))
    };
    sink.run(make, report::text, report::markdown)
        .unwrap_or_else(|error| problem::print("upgrade-check", options.json, ERROR, &error))
}

/// The contracts of both versions that belong together.
fn pairs<'a>(
    old: &'a Side,
    new: &'a Side,
    wanted: &[String],
) -> Result<Vec<(Option<&'a Contract>, Option<&'a Contract>)>> {
    let find = |side: &'a Side, name: &str, what: &str| {
        let fits: Vec<&Contract> =
            side.contracts.values().filter(|c| c.path == name || c.name() == name).collect();
        match fits[..] {
            [one] => Ok(one),
            [] => {
                let known: Vec<&str> = side.contracts.keys().map(String::as_str).collect();
                Err(Problem::new(
                    Code::Usage,
                    format!("the {what} version has no contract {name}"),
                    format!("use one of {}, or OLD=NEW for another name", known.join(", ")),
                ))
            }
            _ => {
                let paths: Vec<&str> = fits.iter().map(|c| c.path.as_str()).collect();
                Err(Problem::new(
                    Code::Usage,
                    format!("the {what} version has several contracts {name}"),
                    format!("use the path: {}", paths.join(" or ")),
                ))
            }
        }
    };
    if !wanted.is_empty() {
        return wanted
            .iter()
            .map(|name| {
                let (a, b) = name.split_once('=').unwrap_or((name, name));
                Ok((Some(find(old, a, "old")?), Some(find(new, b, "new")?)))
            })
            .collect();
    }
    let mut out = vec![];
    let mut used = BTreeSet::new();
    let once =
        |side: &Side, name: &str| side.contracts.values().filter(|c| c.name() == name).count() == 1;
    for (path, one) in &old.contracts {
        let moved = || {
            let name = one.name();
            let sure = once(old, name) && once(new, name);
            new.contracts.values().find(|c| sure && c.name() == name)
        };
        let other = new.contracts.get(path).or_else(moved);
        used.extend(other.map(|c| c.path.as_str()));
        out.push((Some(one), other));
    }
    out.extend(
        new.contracts.values().filter(|c| !used.contains(c.path.as_str())).map(|c| (None, Some(c))),
    );
    Ok(out)
}

fn check(options: &Options) -> Result<Value> {
    let expected =
        options.accept.as_deref().map(|path| Expected::read(path, &RESULTS)).transpose()?;
    let read = |path: &PathBuf| {
        Side::read(path, &options.package, &options.profile, &options.trust_plugin)
    };
    let (old, new) = std::thread::scope(|scope| {
        let other = scope.spawn(|| read(&options.new));
        let old = read(&options.old);
        (old, other.join())
    });
    let new = new.unwrap_or_else(|_| anyhow::bail!("a worker stopped"))?;
    let old = old?;
    let trusted: BTreeSet<&String> = old.trusted.union(&new.trusted).collect();
    let mut rows = vec![];
    for pair in pairs(&old, &new, &options.only)? {
        rows.push(match pair {
            (Some(a), Some(b)) => contract(&old, &new, a, b)?,
            (a, b) => json!({
                "name": a.or(b).map(Contract::name), "path": { "old": a.map(|c| &c.path), "new": b.map(|c| &c.path) },
                "result": null, "findings": alone(&old, &new, a, b), "variables": [],
            }),
        });
    }
    rows.iter_mut().for_each(seal);
    let unused = expected.as_ref().map(|expected| expected.accept(&mut rows));
    for row in &mut rows {
        let findings = row["findings"].as_array().into_iter().flatten();
        let open: Vec<&str> = findings
            .filter(|finding| finding["accepted"].is_null())
            .filter_map(|finding| finding["result"].as_str())
            .collect();
        let result = total(&open);
        row["result"] = json!(result);
    }
    let results: Vec<&str> = rows.iter().filter_map(|row| row["result"].as_str()).collect();
    let result = if rows.is_empty() { "unknown" } else { total(&results) };
    let broken = rows
        .iter()
        .flat_map(|row| row["findings"].as_array().into_iter().flatten())
        .any(|finding| finding["kind"] == "source" && finding["accepted"].is_null());
    Ok(json!({
        "format": FORMAT, "result": result, "claim": CLAIM, "basis": Basis::Compared.word(),
        "old": options.old, "new": options.new, "profile": options.profile, "contracts": rows,
        "trusted_plugins": trusted, "cairo": "2.22.0", "asked_cairo": { "old": old.asked, "new": new.asked },
        "expected": expected.map(|e| e.file), "unused_lines": unused, "next": next(result, broken),
    }))
}

/// `fits` only if nothing is open.
fn total(results: &[&str]) -> &'static str {
    let open = |result: &&&str| !matches!(**result, "fits" | "same" | "compatible" | "new");
    let worst: Vec<&str> = results.iter().filter(open).copied().collect();
    if worst.is_empty() {
        "fits"
    } else if worst.iter().any(|result| matches!(*result, "changed" | "removed")) {
        "changed"
    } else {
        "unknown"
    }
}

fn next(result: &str, broken: bool) -> Option<&'static str> {
    match result {
        "unknown" if broken => Some(
            "change both sources so that Cairo 2.22.0 compiles them without foreign build plugins, and leave the \
             storage as it is. Choose other contracts with --only or --package",
        ),
        "changed" => Some(
            "correct the new version, or write a migration. Then accept each reviewed finding with a reason in the \
             file of --accept",
        ),
        "unknown" => Some(
            "read the source at each unknown line. Then accept each reviewed finding with a reason in the file of \
             --accept",
        ),
        _ => None,
    }
}

/// The first digits of a hash of all these parts.
pub(crate) fn mark(parts: &[&str]) -> String {
    sha256_hex(json!(parts).to_string().as_bytes())[..MARK].to_owned()
}

/// One thing that somebody has to look at. `about` is what it rests on and its text does not say. If any of this
/// changes, it is another finding.
fn finding(kind: &str, name: &str, result: &str, text: &str, about: &str) -> Value {
    let mark = mark(&[kind, name, result, text, about]);
    json!({ "kind": kind, "name": name, "result": result, "text": text, "mark": mark, "accepted": null })
}

/// A source without an answer. Nobody can accept that, because nothing was compared.
fn no_answer(side: &str, text: &str) -> Value {
    json!({ "kind": "source", "name": side, "result": "unknown", "text": text, "mark": null, "accepted": null })
}

/// Bind the marks to the contract, and write the lines for the file of `--accept`, which still need a reason.
fn seal(row: &mut Value) {
    let contract = row["name"].as_str().unwrap_or_default().to_owned();
    let path = row["path"].to_string();
    for finding in row["findings"].as_array_mut().into_iter().flatten() {
        let Some(own) = finding["mark"].as_str() else { continue };
        let mark = mark(&[&path, own]);
        let [kind, name, result] =
            ["kind", "name", "result"].map(|key| finding[key].as_str().unwrap_or_default());
        let what = [contract.as_str(), kind, name].join(" ");
        let line = format!("{} = {result} {mark}", what.trim_end());
        finding["mark"] = json!(mark);
        finding["accept_line"] = json!(line);
    }
}

/// What to say about a contract that only one version has.
fn alone(old: &Side, new: &Side, a: Option<&Contract>, b: Option<&Contract>) -> Vec<Value> {
    let gone = a.is_some();
    let (word, other) = if gone { ("new", new) } else { ("old", old) };
    if let Some(problem) = &other.problem {
        // The compiler does not list a contract that it cannot read.
        return vec![no_answer(word, &refused(word, problem, &other.root))];
    }
    if let Some(a) = a {
        let about = a.print();
        return vec![finding(
            "contract",
            "",
            "removed",
            "the new version has no such contract",
            &about,
        )];
    }
    if !old.plugins.is_empty() {
        // A plugin can write a contract too.
        return vec![no_answer("old", &needs("old", &old.plugins))];
    }
    if b.is_some_and(|b| old.knows(&b.path)) {
        let why = "the old source has this contract too, or a module for it, and Scarb does not build it there. So \
                   nothing was compared";
        return vec![no_answer("old", why)];
    }
    if let Some(package) = b.and_then(|b| old.unread(&b.path)) {
        let why = format!(
            "the old project has the package {package} too, and no selected target uses it, so nobody has read it. Does \
             it have this contract?"
        );
        return vec![finding("contract", "", "unknown", &why, "")];
    }
    let others = b.map(|b| old.unbuilt(b.name())).unwrap_or_default();
    if !others.is_empty() {
        let why = format!(
            "the old source has a contract with this name in {}, and Scarb does not build it there. Is this the same one?",
            others.join(" and ")
        );
        return vec![finding("contract", "", "unknown", &why, "")];
    }
    if old.contracts.is_empty() {
        let why = "the old version has no contract at all, so there is nothing to compare";
        return vec![finding("contract", "", "unknown", why, "")];
    }
    vec![]
}

fn refused(side: &str, problem: &str, root: &Path) -> String {
    format!("the compiler refuses the {side} source: {}", first(problem, root))
}

fn needs(side: &str, plugins: &BTreeSet<String>) -> String {
    let names = plugins.iter().map(String::as_str).collect::<Vec<_>>().join(", ");
    format!(
        "the {side} source needs {names}, and this command does not run foreign build plugins. \
         They can add storage. If you know that they do not, for example because they only make tests, \
         say so with --trust-plugin"
    )
}

fn contract(old: &Side, new: &Side, a: &Contract, b: &Contract) -> Result<Value> {
    let mut findings = vec![];
    let mut variables = vec![];
    let mut classes = Value::Null;
    for (side, contract) in [("old", a), ("new", b)] {
        if !contract.plugins.is_empty() {
            findings.push(no_answer(side, &needs(side, &contract.plugins)));
        }
        if !contract.others.is_empty() {
            let names = contract.others.iter().map(String::as_str).collect::<Vec<_>>().join(", ");
            let text = format!(
                "the packages {names} build this contract in different ways in the {side} version, for example with \
                 other features. Choose the one that you deploy with --package"
            );
            findings.push(no_answer(side, &text));
        }
    }
    // Of several builds, nobody knows which one to compare.
    let one = a.others.is_empty() && b.others.is_empty();
    match (&a.variables, &b.variables) {
        (Some(x), Some(y)) if one => {
            let rows = slots::compare(x, y);
            variables = rows.iter().map(|row| row.value.clone()).collect::<Vec<_>>();
            let mut others = vec![];
            for (side, root, contract) in [("old", &old.root, a), ("new", &new.root, b)] {
                if contract.class().is_none() {
                    let why = refused(side, contract.class_problem.as_deref().unwrap_or(""), root);
                    let why = format!(
                        "{why}. The types of the storage have no error, so only the variables were compared"
                    );
                    others.push(no_answer(side, &why));
                }
            }
            classes = interface::compare((a, x), (b, y), &variables, &mut others)?;
            for (row, one) in variables.iter_mut().zip(rows) {
                places(row, old, new);
                if classes["equal"] == true {
                    settled(row);
                }
                let result = row["result"].as_str().unwrap_or("unknown");
                if !matches!(result, "same" | "compatible" | "new") {
                    let name = row["name"].as_str().unwrap_or_default();
                    let mut about = one.about;
                    if !one.clear {
                        about += &classes["identity"].to_string();
                    }
                    findings.push(finding("storage", name, result, &report::reason(row), &about));
                }
            }
            findings.extend(others);
        }
        _ => {
            for (side, contract) in [("old", a), ("new", b)] {
                if contract.variables.is_none() {
                    let root = if side == "old" { &old.root } else { &new.root };
                    let text = refused(side, contract.problem.as_deref().unwrap_or(""), root);
                    findings.push(no_answer(side, &text));
                }
            }
        }
    }
    let mut counts: BTreeMap<&str, usize> =
        ["same", "compatible", "changed", "removed", "new", "unknown"].map(|word| (word, 0)).into();
    for row in &variables {
        if let Some(count) = row["result"].as_str().and_then(|word| counts.get_mut(word)) {
            *count += 1;
        }
    }
    Ok(json!({
        "name": b.name(), "path": { "old": a.path, "new": b.path }, "result": null, "counts": counts,
        "variables": variables, "classes": classes, "findings": findings,
    }))
}

/// The same class does the same with a cell, also if nobody knows what that is.
fn settled(row: &mut Value) {
    if row["result"] == "unknown" {
        let new = row["old"].as_array().is_none_or(Vec::is_empty);
        row["result"] = json!(if new { "new" } else { "same" });
        let why = "the two classes are equal, so both versions use it in the same way";
        row["reasons"] = json!([{ "result": row["result"], "text": why }]);
    }
}

/// The first error of the compiler, with its place from the root of the project.
fn first(problem: &str, root: &Path) -> String {
    let mut lines = problem.lines().map(str::trim).filter(|line| !line.is_empty());
    let start = format!("{}/", root.display());
    let mut out = lines.next().unwrap_or("it gave no reason").replace(&start, "");
    if let Some(place) = lines.next().and_then(|line| line.strip_prefix("--> ")) {
        let place = Path::new(place);
        out = format!("{out} ({})", place.strip_prefix(root).unwrap_or(place).display());
    }
    out
}

/// Write the places in the source from the root of each project.
fn places(row: &mut Value, old: &Side, new: &Side) {
    for (key, side) in [("old", old), ("new", new)] {
        for slot in row[key].as_array_mut().into_iter().flatten() {
            slot["place"] = json!(side.place(&slot["place"]));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::total;

    #[test]
    fn unknown_never_fits() {
        assert_eq!(total(&["same", "compatible", "new"]), "fits");
        assert_eq!(total(&["same", "unknown"]), "unknown");
        assert_eq!(total(&["a word that nobody knows"]), "unknown");
        assert_eq!(total(&["unknown", "removed"]), "changed");
        assert_eq!(total(&["changed", "same"]), "changed");
    }
}
