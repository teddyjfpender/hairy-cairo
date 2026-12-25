//! `hc upgrade-check`: does the storage of a new version fit what the deployed one has written?
//!
//! The layouts come from the source of both versions, as the pinned compiler reads it. The classes that the
//! same compiler makes of them show addresses that no variable has, and who can replace the class.

mod expected;
mod fit;
mod interface;
mod layout;
mod report;
mod side;
mod slots;
#[cfg(test)]
mod truth;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::Result;
use serde_json::{Value, json};

use self::expected::Expected;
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
    contract: Vec<String>,
    /// Only contracts of this package. Can be given more than once.
    #[arg(long, short = 'p', value_name = "NAME")]
    package: Vec<String>,
    /// The Scarb profile.
    #[arg(long, default_value = "release", value_name = "NAME")]
    profile: String,
    /// A file with findings that somebody has reviewed, with a reason for each.
    #[arg(long, value_name = "FILE")]
    expect: Option<PathBuf>,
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
    inputs.extend(options.expect.as_deref());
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
    let expected = options.expect.as_deref().map(Expected::read).transpose()?;
    let read = |path: &PathBuf| Side::read(path, &options.package, &options.profile);
    let (old, new) = std::thread::scope(|scope| {
        let other = scope.spawn(|| read(&options.new));
        let old = read(&options.old);
        (old, other.join())
    });
    let new = new.unwrap_or_else(|_| anyhow::bail!("a worker stopped"))?;
    let old = old?;
    let mut rows = vec![];
    for pair in pairs(&old, &new, &options.contract)? {
        rows.push(match pair {
            (Some(a), Some(b)) => contract(&old, &new, a, b)?,
            (a, b) => json!({
                "name": a.or(b).map(Contract::name), "path": { "old": a.map(|c| &c.path), "new": b.map(|c| &c.path) },
                "result": if a.is_some() { "removed" } else { "new" },
                "findings": a.map(|_| finding("contract", "", "removed", "the new version has no such contract"))
                    .into_iter().collect::<Vec<_>>(),
                "variables": [],
            }),
        });
    }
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
             storage as it is. Choose other contracts with --contract or --package",
        ),
        "changed" => Some(
            "correct the new version, or write a migration. Then accept each reviewed finding with a reason in the \
             file of --expect",
        ),
        "unknown" => Some(
            "read the source at each unknown line. Then accept each reviewed finding with a reason in the file of \
             --expect",
        ),
        _ => None,
    }
}

/// One thing that somebody has to look at.
fn finding(kind: &str, name: &str, result: &str, text: &str) -> Value {
    json!({ "kind": kind, "name": name, "result": result, "text": text, "accepted": null })
}

fn contract(old: &Side, new: &Side, a: &Contract, b: &Contract) -> Result<Value> {
    let mut findings = vec![];
    let mut variables = vec![];
    let mut classes = Value::Null;
    for (side, contract) in [("old", a), ("new", b)] {
        if !contract.plugins.is_empty() {
            let names = contract.plugins.join(", ");
            let text = format!(
                "the {side} source needs {names}, and this command does not run foreign build plugins"
            );
            findings.push(finding("source", side, "unknown", &text));
        }
    }
    match (&a.variables, &b.variables) {
        (Some(x), Some(y)) => {
            variables = slots::compare(x, y);
            for row in &mut variables {
                places(row, old, new);
                let result = row["result"].as_str().unwrap_or("unknown");
                if !matches!(result, "same" | "compatible" | "new") {
                    let name = row["name"].as_str().unwrap_or_default();
                    findings.push(finding("storage", name, result, &report::reason(row)));
                }
            }
            classes = interface::compare((a, x), (b, y), &variables, &mut findings)?;
        }
        _ => {
            for (side, contract) in [("old", a), ("new", b)] {
                if let Some(problem) = &contract.problem {
                    let root = if side == "old" { &old.root } else { &new.root };
                    let text =
                        format!("the compiler refuses the {side} source: {}", first(problem, root));
                    findings.push(finding("source", side, "unknown", &text));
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

/// The first error of the compiler, with its place from the root of the project.
fn first(problem: &str, root: &Path) -> String {
    let mut lines = problem.lines().map(str::trim).filter(|line| !line.is_empty());
    let mut out = lines.next().unwrap_or("it gave no reason").to_owned();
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
