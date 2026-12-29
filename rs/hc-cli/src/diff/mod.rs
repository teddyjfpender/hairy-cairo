//! `hc diff`: what changed between two versions of a contract?
//!
//! It compares the Sierra that each entry point can reach, the ABI and the size of two classes. It is
//! a comparison. "Changed" does not mean that the behaviour changed, and nothing is proved.

mod abi;
mod cause;
pub(crate) mod class;
mod functions;
mod markdown;
mod pairs;
pub(crate) mod program;
mod report;
mod room;
mod shape;
mod titles;

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Result, anyhow};
use serde_json::{Value, json};

use self::class::{Class, Key};
pub(crate) use self::markdown::abi as abi_markdown;
use self::pairs::{Answer, Pairs};
pub(crate) use self::report::{interface as abi_text, reasons};
use self::shape::Effect;
use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::names;
use crate::problem;
use crate::report::{Basis, Sink};
use crate::{fresh, gas, same};

/// Format of the JSON report.
const FORMAT: &str = "hc-diff/v1";
const CLAIM: &str = "This is a comparison and not a proof. Equal means: the entry point reaches the \
    same Sierra, apart from numbers. Changed says nothing about the behaviour.";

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
    /// Also write a short summary in Markdown to a file, for a pull request.
    #[arg(long, value_name = "FILE")]
    markdown: Option<PathBuf>,
    /// Rows to print for each list. The JSON has all of them.
    #[arg(long, value_name = "COUNT", default_value_t = 20)]
    limit: usize,
    /// The largest CASM that you accept, as a part of the limit of Starknet (`98%`) or in felts. The exit
    /// code is then about the size and not about the changes.
    #[arg(long, value_name = "LIMIT", value_parser = room::most)]
    max_casm: Option<room::Most>,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
    #[command(flatten)]
    fresh: fresh::Stale,
}

/// The report with its exit code.
fn answer(options: &Options) -> Result<(Value, u8)> {
    let value = report(options)?;
    let judged = &value["max_casm"];
    let code = match value["result"].as_str() {
        _ if judged["over"].as_array().is_some_and(|over| !over.is_empty()) => FINDING,
        _ if judged["unknown"] == json!([]) => 0,
        Some("equal" | "renamed") if judged.is_null() => 0,
        Some("changed") if judged.is_null() => FINDING,
        _ if options.allow_unknown => 0,
        _ => UNKNOWN,
    };
    Ok((value, code))
}

pub(crate) fn run(options: &Options) -> ExitCode {
    // A directory without classes is an error of the comparison.
    let read = [&options.old, &options.new].map(|side| same::classes(side).unwrap_or_default());
    let mut inputs = vec![options.old.as_path(), &options.new];
    inputs.extend(read.iter().flat_map(BTreeMap::values).map(PathBuf::as_path));
    let sink = Sink {
        command: "diff",
        json: options.json,
        report: options.report.as_ref(),
        markdown: options.markdown.as_ref(),
        inputs,
    };
    let text = |value: &Value| report::text(value, options.limit);
    sink.run(|| answer(options), text, markdown::markdown)
        .unwrap_or_else(|error| problem::print("diff", options.json, ERROR, &error))
}

/// What a whole report or a whole class says, from what its parts say.
fn overall<'a>(results: impl Iterator<Item = &'a str>) -> &'static str {
    let found: BTreeSet<&str> = results.collect();
    let any = |words: &[&str]| words.iter().any(|word| found.contains(word));
    if any(&["changed", "added", "removed"]) {
        "changed"
    } else if any(&["unknown"]) {
        "unknown"
    } else if any(&["renamed"]) {
        "renamed"
    } else {
        "equal"
    }
}

fn report(options: &Options) -> Result<Value> {
    let (old, new) = (&options.old, &options.new);
    let mut check = fresh::Check::new(&options.fresh);
    let mut rows = Vec::new();
    if old.is_dir() && new.is_dir() {
        let (olds, news) = (same::classes(old)?, same::classes(new)?);
        let names: BTreeSet<_> = olds.keys().chain(news.keys()).collect();
        for name in names {
            rows.push(match (olds.get(name), news.get(name)) {
                (Some(a), Some(b)) => classes(name, a, b, &mut check, options)?,
                (a, b) => {
                    let mut row = json!({
                        "name": name, "result": if a.is_some() { "removed" } else { "added" },
                        "basis": Basis::Compared.word(), "old": a, "new": b, "entry_points": [],
                    });
                    if let (Some(path), true) = (b, options.max_casm.is_some()) {
                        row["size"] = alone(&Class::read(path)?)?;
                    }
                    row
                }
            });
        }
    } else if let Some(gone) = [old, new].into_iter().find(|path| !path.exists()) {
        return Err(problem::missing_class(gone).into());
    } else if old.is_dir() || new.is_dir() {
        return Err(same::mixed().into());
    } else {
        let name = new.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let name = name.strip_suffix(same::SUFFIX).unwrap_or(&name);
        rows.push(classes(name, old, new, &mut check, options)?);
    }
    // The size is about whole classes, so `--entry` leaves none of them out.
    let judged = match options.max_casm {
        Some(most) => Some(room::judge(most, gas::largest_class()?.1, &rows)),
        None => None,
    };
    if !options.entry.is_empty() {
        rows.retain(|row| row["entry_points"].as_array().is_some_and(|list| !list.is_empty()));
        same::require_entries(&options.entry, &rows, [old, new])?;
    }
    let results = |row: &Value| row["result"].as_str().unwrap_or("unknown").to_owned();
    let mut counts = BTreeMap::from(
        ["equal", "renamed", "changed", "added", "removed"].map(|result| (result, 0usize)),
    );
    for row in rows.iter().filter_map(|row| row["entry_points"].as_array()).flatten() {
        if let Some(count) = counts.get_mut(results(row).as_str()) {
            *count += 1;
        }
    }
    let result = overall(rows.iter().map(results).collect::<Vec<_>>().iter().map(String::as_str));
    let large = judged.as_ref().and_then(|judged| judged["over"][0]["name"].as_str());
    let next = match large {
        Some(name) => Some(format!(
            "make {name} smaller, for example with another inlining-strategy in Scarb.toml, or move entry \
             points into a second class"
        )),
        None => step(result, &rows, old, new),
    };
    Ok(json!({
        "format": FORMAT, "result": result, "next": next, "max_casm": judged, "claim": CLAIM, "old": old, "new": new,
        "counts": counts, "classes": rows,
    }))
}

/// The name of an entry point. It counts only if its hash is the selector.
struct Titles<'a>(BTreeMap<String, String>, &'a Class);

impl<'a> Titles<'a> {
    fn new(class: &'a Class) -> Self {
        Self(names::interface(&class.seen["abi"]), class)
    }

    fn label(&self, key: &Key) -> Option<&str> {
        self.1.program.full_name(*self.1.entries.get(key)?)
    }

    fn get(&self, key: &Key) -> Option<String> {
        let known = self.0.get(&key.selector).cloned();
        known.or_else(|| names::from_debug(self.label(key)?, &key.selector))
    }

    /// What the debug data calls an entry point that has another selector.
    fn wrong(&self, key: &Key) -> Option<String> {
        names::false_name(self.label(key)?, &key.selector)
    }
}

fn entry(old: &Class, new: &Class, answer: &Answer) -> Value {
    let names = |set: &BTreeSet<(String, String)>| -> Vec<Value> {
        set.iter().map(|(old, new)| json!({ "old": old, "new": new })).collect()
    };
    let renamed = !answer.operations.is_empty() || !answer.types.is_empty();
    let result = match (answer.is_same(), renamed) {
        (false, _) => "changed",
        (_, true) => "renamed",
        _ => "equal",
    };
    let mut row = json!({ "result": result, "basis": Basis::Compared.word() });
    if result == "changed" {
        let found = answer.differences.iter().map(|found| functions::found(old, new, found));
        row["differences"] = found.collect();
        row["definitions"] = json!(answer.definitions);
    } else if renamed {
        row["renamed"] =
            json!({ "operations": names(&answer.operations), "types": names(&answer.types) });
    }
    row
}

/// What changed in the code of the entry points of two classes, for `hc same`.
pub(crate) struct Changes {
    /// By kind and selector: the answer of `hc diff`, and the functions of the new class with a difference.
    entries: BTreeMap<Key, (Value, Vec<Range<usize>>)>,
}

impl Changes {
    pub(crate) fn read(old: &Path, new: &Path) -> Result<Self> {
        let (old, new) = (Class::read(old)?, Class::read(new)?);
        let mut pairs = Pairs::new(&old.program, &new.program);
        let mut entries = BTreeMap::new();
        for (key, a) in &old.entries {
            let Some(b) = new.entries.get(key) else { continue };
            let answer = pairs.answer(*a, *b)?;
            let last = answer.differences.iter().filter_map(|found| found.path.last());
            let changed = last.map(|(pair, _)| new.program.statements_of(pair.1)).collect();
            entries.insert(key.clone(), (entry(&old, &new, &answer), changed));
        }
        Ok(Self { entries })
    }

    /// The answer of `hc diff` for one entry point.
    pub(crate) fn of(&self, kind: &str, selector: &str) -> Option<&Value> {
        Some(&self.get(kind, selector)?.0)
    }

    /// Whether the function of the new class with this statement has a difference of its own.
    pub(crate) fn touches(&self, kind: &str, selector: &str, statement: usize) -> Option<bool> {
        Some(self.get(kind, selector)?.1.iter().any(|range| range.contains(&statement)))
    }

    fn get(&self, kind: &str, selector: &str) -> Option<&(Value, Vec<Range<usize>>)> {
        self.entries
            .iter()
            .find(|(key, _)| key.kind == kind && key.selector == selector)
            .map(|(_, v)| v)
    }
}

fn entry_points(
    old: &Class,
    new: &Class,
    pairs: &mut Pairs<'_>,
    only: &[String],
) -> Result<Vec<Value>> {
    let titles = [Titles::new(new), Titles::new(old)];
    let title = |key: &Key| titles.iter().find_map(|t| t.get(key));
    let mut keys: Vec<(&'static str, String, &Key)> = old
        .entries
        .keys()
        .chain(new.entries.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|key| (key.kind, title(key).unwrap_or_else(|| key.selector.clone()), key))
        .collect();
    keys.sort();
    keys.retain(|(_, name, key)| {
        let wanted = |want: &String| want == name || names::normal(want) == key.selector;
        only.is_empty() || only.iter().any(wanted)
    });
    let mut rows = Vec::new();
    for (kind, name, key) in keys {
        let mut row = match (old.entries.get(key), new.entries.get(key)) {
            (Some(a), Some(b)) => entry(old, new, &pairs.answer(*a, *b)?),
            (a, _) => json!({
                "result": if a.is_some() { "removed" } else { "added" },
                "basis": Basis::Compared.word(),
            }),
        };
        row["kind"] = json!(kind);
        row["name"] = json!(name);
        row["selector"] = json!(key.selector);
        if name == key.selector {
            row["false_name"] = json!(titles.iter().find_map(|t| t.wrong(key)));
        }
        rows.push(row);
    }
    Ok(rows)
}

/// The entry points, as kind and selector, that reach the same Sierra in both classes, apart from numbers.
pub(crate) fn equal_entries(old: &Path, new: &Path) -> Result<BTreeSet<(String, String)>> {
    let (old, new) = (Class::read(old)?, Class::read(new)?);
    let mut pairs = Pairs::new(&old.program, &new.program);
    let rows = entry_points(&old, &new, &mut pairs, &[])?;
    let word = |row: &Value, key: &str| row[key].as_str().unwrap_or_default().to_owned();
    let equal = rows.iter().filter(|row| row["result"] == "equal");
    Ok(equal.map(|row| (word(row, "kind"), word(row, "selector"))).collect())
}

/// Compare the ABIs. With `only`, look at the functions with these names and at nothing else.
fn interface(old: &Class, new: &Class, only: Option<&[Value]>) -> Value {
    let (a, b) = (&old.seen["abi"], &new.seen["abi"]);
    if !a.is_array() && old.seen == new.seen {
        return json!({ "result": "equal", "basis": Basis::Compared.word(), "present": false });
    }
    abis(a, b, &abi::stored(old.program.type_names().chain(new.program.type_names())), only)
}

/// The comparison of two ABIs for all commands that show one. `stored` has the names of types that a
/// contract keeps in storage, as far as they are known.
pub(crate) fn abis(a: &Value, b: &Value, stored: &BTreeSet<&str>, only: Option<&[Value]>) -> Value {
    let basis = Basis::Compared.word();
    if a == b && a.is_array() {
        return json!({ "result": "equal", "basis": basis, "present": true });
    }
    let (Some(from), Some(to)) = (abi::Abi::new(a), abi::Abi::new(b)) else {
        let side = match (a.is_array(), b.is_array()) {
            (true, _) => "the new class has no",
            (_, true) => "the old class has no",
            _ => "no class has an",
        };
        return json!({
            "result": "unknown", "basis": null,
            "reason": format!("{side} ABI that can be read"),
        });
    };
    let mut found = abi::Comparison::new(from, to);
    if let Some(rows) = only {
        let kind = |item: &str| if item == "function" { "external" } else { item }.to_owned();
        found
            .changes
            .retain(|c| rows.iter().any(|r| r["name"] == c.name && r["kind"] == kind(c.item)));
    }
    let mut out = found.json(stored);
    if only.is_some() {
        out["interfaces"] = json!({ "only_old": [], "only_new": [] });
        if found.changes.is_empty() {
            out["types"] = json!([]);
        }
    }
    let quiet = ["changes", "types"].iter().all(|key| out[*key] == json!([]));
    let names = ["only_old", "only_new"].iter().any(|key| out["interfaces"][*key] != json!([]));
    // The order of the items and the names of impl blocks mean nothing to a caller.
    out["result"] = json!(if quiet && !names { "equal" } else { "changed" });
    out["basis"] = json!(basis);
    out["present"] = json!(true);
    out["effect"] = json!(found.changes.iter().map(|c| c.fit.effect).max().map(Effect::word));
    out
}

fn sizes(old: &Class, new: &Class) -> Result<Value> {
    let (before, after) = if old.seen == new.seen {
        let one = old.compiled();
        let two = one.as_ref().copied().map_err(|error| anyhow!("{error:#}"));
        (one, two)
    } else {
        std::thread::scope(|scope| {
            let other = scope.spawn(|| new.compiled());
            (old.compiled(), other.join().unwrap_or_else(|_| Err(anyhow!("a worker stopped"))))
        })
    };
    let reason = before.as_ref().err().or(after.as_ref().err()).map(|error| format!("{error:#}"));
    let both = |of: &dyn Fn(&Class) -> usize| json!({ "old": of(old), "new": of(new) });
    let program = |class: &Class| class.program.sierra.statements.len();
    let (starknet, limit) = gas::largest_class()?;
    Ok(json!({
        "sierra_felts": both(&Class::felts),
        "statements": both(&program),
        "functions": both(&|class| class.program.sierra.functions.len()),
        // The machine code of the official compiler 2.22.0. A network can use another version.
        "casm_felts": {
            "old": before.ok(), "new": after.ok(), "basis": Basis::Reported.word(), "reason": reason,
        },
        "casm_limit": { "starknet": starknet, "felts": limit },
    }))
}

/// The size of a class that only the new version has.
fn alone(class: &Class) -> Result<Value> {
    let (made, (starknet, limit)) = (class.compiled(), gas::largest_class()?);
    let reason = made.as_ref().err().map(|error| format!("{error:#}"));
    Ok(json!({
        "casm_felts": { "old": null, "new": made.ok(), "basis": Basis::Reported.word(), "reason": reason },
        "casm_limit": { "starknet": starknet, "felts": limit },
    }))
}

/// Quote a word of a command line if it needs that.
fn word(text: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || "/._-+=:@%,".contains(c);
    if !text.is_empty() && text.chars().all(plain) {
        text.to_owned()
    } else {
        format!("'{}'", text.replace('\'', "'\\''"))
    }
}

/// The command that can say more about changed entry points.
fn next(old: &Path, new: &Path, rows: &[Value]) -> Option<String> {
    let changed: Vec<&str> = rows
        .iter()
        .filter(|row| row["result"] == "changed")
        .filter_map(|row| row["name"].as_str())
        .collect();
    let common =
        rows.iter().filter(|row| !matches!(row["result"].as_str(), Some("added" | "removed")));
    let mut command =
        format!("hc same {} {}", word(&old.to_string_lossy()), word(&new.to_string_lossy()));
    // The checker finds equal entry points at once, so a long list is not worth the space.
    if changed.len() < common.count() && changed.len() <= 8 {
        for name in changed.iter().copied().map(word) {
            command.extend([" --entry ", &name]);
        }
    }
    (!changed.is_empty()).then_some(command)
}

/// One step for the whole report.
fn step(result: &str, rows: &[Value], old: &Path, new: &Path) -> Option<String> {
    if result == "unknown" {
        return Some("compare classes with a readable ABI, as `scarb build` writes them".into());
    }
    if result != "changed" {
        return None;
    }
    let cause = rows.iter().find_map(|row| row["causes"][0]["next"].as_str());
    let commands: Vec<&str> = rows.iter().filter_map(|row| row["next"].as_str()).collect();
    Some(match (cause, &commands[..]) {
        (Some(cause), _) => cause.to_owned(),
        (None, []) => "check that somebody wants each of these changes".into(),
        (None, [command]) => format!("test the behaviour of the changed entry points: {command}"),
        (None, _) => {
            let (old, new) = (word(&old.to_string_lossy()), word(&new.to_string_lossy()));
            format!("test the behaviour of the changed entry points: hc same {old} {new}")
        }
    })
}

fn classes(
    name: &str,
    old: &Path,
    new: &Path,
    check: &mut fresh::Check,
    options: &Options,
) -> Result<Value> {
    let sources = [check.file(old)?, check.file(new)?];
    let (old, new) = (Class::read(old)?, Class::read(new)?);
    let mut pairs = Pairs::new(&old.program, &new.program);
    let rows = entry_points(&old, &new, &mut pairs, &options.entry)?;
    let functions = functions::compare(&old, &new, &mut pairs)?;
    let abi = interface(&old, &new, (!options.entry.is_empty()).then_some(&rows));
    let causes = cause::all(&old, &new, &rows, &functions);
    let versions =
        |class: &Class| json!({ "sierra": class.versions[0], "cairo": class.versions[1] });
    let whole = abi["result"].as_str().unwrap_or("unknown");
    let parts = rows.iter().filter_map(|row| row["result"].as_str()).chain([whole]);
    Ok(json!({
        "name": name, "result": overall(parts), "basis": Basis::Compared.word(),
        "old": old.path, "new": new.path,
        "identical": old.seen == new.seen,
        "identity": { "old": old.identity, "new": new.identity },
        "versions": { "old": versions(&old), "new": versions(&new), "basis": Basis::Reported.word() },
        "source_places": { "old": !old.places.is_empty(), "new": !new.places.is_empty() },
        "source_check": { "old": sources[0], "new": sources[1] },
        "size": sizes(&old, &new)?,
        "entry_points": rows, "functions": functions, "abi": abi,
        "causes": causes, "next": next(&old.path, &new.path, &rows),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unknown_is_never_equal() {
        assert_eq!(overall(["equal", "unknown", "renamed"].into_iter()), "unknown");
        assert_eq!(overall(["unknown", "added"].into_iter()), "changed");
        assert_eq!(overall(["equal", "renamed"].into_iter()), "renamed");
        assert_eq!(overall(["equal", "equal"].into_iter()), "equal");
    }

    #[test]
    fn the_next_command_can_be_pasted() {
        let row = |name: &str, result: &str| json!({ "name": name, "result": result });
        let rows = [row("a", "changed"), row("b", "equal"), row("c", "added")];
        let next = |rows| next(Path::new("a b/x.json"), Path::new("y.json"), rows);
        assert_eq!(next(&rows).as_deref(), Some("hc same 'a b/x.json' y.json --entry a"));
        assert_eq!(next(&rows[..1]).as_deref(), Some("hc same 'a b/x.json' y.json"));
        assert_eq!(next(&rows[1..]), None);
    }

    #[test]
    fn every_change_has_a_next_step() {
        let step = |result, rows: &[Value]| step(result, rows, Path::new("a"), Path::new("b"));
        let row = |next: Value, causes: Value| json!({ "next": next, "causes": causes });
        let one = row("hc same x y".into(), json!([]));
        let built = row("hc same x y".into(), json!([{ "next": "use one compiler" }]));
        assert_eq!(step("equal", &[]), None);
        assert!(step("unknown", &[]).is_some_and(|text| text.contains("scarb build")));
        assert!(step("changed", &[row(Value::Null, json!([]))]).is_some());
        assert!(
            step("changed", std::slice::from_ref(&one))
                .is_some_and(|text| text.ends_with("hc same x y"))
        );
        assert!(
            step("changed", &[one.clone(), one.clone()]).is_some_and(|t| t.ends_with("same a b"))
        );
        assert_eq!(step("changed", &[one, built]).as_deref(), Some("use one compiler"));
    }
}
