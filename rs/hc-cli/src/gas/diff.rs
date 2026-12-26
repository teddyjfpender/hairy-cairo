//! `hc gas diff OLD NEW`: the gas of each call before and after a change, and the edits behind it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use super::cause::{Basis, Cause, Edits};
use super::class::{Class, Unsupported};
use super::limit::{Limit, limit};
use super::prices::Prices;
use super::project::{Call, Filter, Key, Project};
use super::replaced::{self, class};
use super::report::{
    TOTAL, count, failures, gaps, int, kinds, list, next, number, place, prices, profiles, untraced,
};
use super::walk::Kind;
use super::{Made, Output, Verdict};
use crate::problem::{Code, Problem};

/// The class of `--replace` has no source, and a new program has no edit.
const REPLACED: &str = "measured: the tests of this package ran again with the class of --replace. It has no \
                        source lines, so no causes are known";

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
const FORMAT: &str = "hc-gas-diff/v1";

/// A saved report has no lines that could explain a change.
pub(super) const SAVED: &str =
    "compared: the old totals come from a saved report. It has no source, so no causes are known";

const NO_CAUSES: &str = "compare with the package directory of the old version to see the causes, or \
                         accept the calls over the limit with a higher --max-increase";

#[derive(Debug, clap::Args)]
pub(super) struct Options {
    /// Package directory of the old version, with its saved traces, or a file of `hc gas --report`.
    pub(super) old: PathBuf,
    /// Package directory of the new version, with its saved traces.
    #[arg(required_unless_present = "replace", conflicts_with = "replace")]
    pub(super) new: Option<PathBuf>,
    /// Run the tests of OLD again, with this class file in place of the class of a contract:
    /// `Vault=new.contract_class.json`. They run in a copy. Can be given more than once.
    #[arg(long, value_name = "NAME=VALUE", value_parser = class)]
    pub(super) replace: Vec<replaced::Class>,
    #[command(flatten)]
    pub(super) filter: Filter,
    /// Fail with exit code 1 if a call costs more than this above the old version: `1%` or `5000`.
    /// Give it again for an entry point with a limit of its own: `Token.transfer=20%`, or for the calls that
    /// end with a panic in both versions: `panics=20%`.
    #[arg(long, value_name = "LIMIT", value_parser = limit)]
    pub(super) max_increase: Vec<Limit>,
    #[command(flatten)]
    pub(super) output: Output,
}

impl Options {
    pub(super) fn packages(&self) -> Vec<&Path> {
        let classes = self.replace.iter().map(|one| one.file.as_path());
        std::iter::once(self.old.as_path()).chain(self.new.as_deref()).chain(classes).collect()
    }
}

/// The newest price table that gives the totals of both gas reports.
fn table(old: &Project, new: &Project) -> Result<Prices> {
    let both = |prices: &&Prices| new.prices.iter().any(|other| other.starknet == prices.starknet);
    old.prices.iter().find(both).cloned().ok_or_else(|| {
        Unsupported(
            "the two gas reports have prices of different Starknet versions. Run both versions \
             with the same Starknet Foundry"
                .into(),
        )
        .into()
    })
}

struct Sides {
    old: Project,
    new: Project,
    edits: Edits,
}

impl Sides {
    /// What a reader has to know next to the numbers.
    fn warnings(&self, entries: &[Value], calls: &(Vec<Call>, Vec<Call>)) -> Vec<String> {
        let mut warnings = turned(entries);
        for (side, project) in [("old", &self.old), ("new", &self.new)] {
            warnings.extend(project.warnings.iter().map(|text| format!("{side} version: {text}")));
        }
        for file in self.edits.broken() {
            warnings.push(format!(
                "the parser reports errors in {file}, so its edits can be incomplete"
            ));
        }
        warnings.extend(shifted(&calls.0, &calls.1));
        let versions = |project: &Project| -> BTreeSet<String> {
            project.classes.values().map(|class| class.compiler.clone()).collect()
        };
        if versions(&self.old) != versions(&self.new) {
            warnings.push(
                "the compiler version changed, and that can change the gas of any line".into(),
            );
        }
        let [old, new] = [&self.old, &self.new].map(|project| json!(project.profiles()));
        warnings.extend(profiles_differ(&old, &new));
        warnings
    }

    fn lines(&self, file: usize, lines: &[u32], old: bool) -> Value {
        let project = if old { &self.old } else { &self.new };
        let (Some(first), Some(last)) = (lines.first(), lines.last()) else { return Value::Null };
        let name = &self.edits.files[file].name;
        // An edit can start with a closing brace or with an attribute.
        let words = |text: &String| text.contains(char::is_alphanumeric) && !text.starts_with("#[");
        let mut texts = lines.iter().map(|&line| (line, text_at(project, name, line)));
        let (line, text) = texts
            .find(|(_, text)| text.as_ref().is_some_and(words))
            .unwrap_or_else(|| (*first, text_at(project, name, *first)));
        json!({"file": name, "line": line, "last": last, "text": text})
    }

    fn cause(&self, cause: &Cause, sums: &BTreeMap<Kind, i64>, calls: usize) -> Value {
        let edit = cause.edit.map(|id| {
            let edit = &self.edits.files[id.file].change.edits[id.edit];
            json!({"old": self.lines(id.file, &edit.old, true),
                   "new": self.lines(id.file, &edit.new, false)})
        });
        let line = cause.line.map(|(file, line)| self.lines(file, &[line], false));
        json!({
            "basis": cause.basis.text(), "estimated": matches!(cause.basis, Basis::Condition | Basis::Name | Basis::Branches),
            "known": cause.basis != Basis::Unknown, "edit": edit, "name": cause.name,
            "uses": cause.uses, "line": line,
            "change": sums.values().sum::<i64>(), "gas": kinds(sums), "calls": calls,
        })
    }

    fn entry(&self, name: &str, pairs: &[(&Call, &Call)], limits: &[Limit]) -> Value {
        let mut causes = Causes::new();
        for pair in pairs {
            self.add(*pair, &mut causes);
        }
        let mut causes: Vec<_> = causes.into_iter().collect();
        causes.sort_by_key(|(_, (sums, _))| -sums.values().sum::<i64>().abs());
        let causes: Vec<Value> =
            causes.iter().map(|(cause, (sums, calls))| self.cause(cause, sums, *calls)).collect();
        rows(name, pairs, limits, &causes)
    }

    /// Add the causes of one call. A changed inner call names its entry points, because their own
    /// rows say more.
    fn add(&self, (old, new): (&Call, &Call), causes: &mut Causes) {
        let (Ok(before), Ok(after)) = (&old.gas, &new.gas) else { return };
        let found = self.edits.causes((&self.old.sources, before), (&self.new.sources, after));
        let total = |call: &Call, name: &String| call.callees.get(name).copied().unwrap_or(0);
        let names: BTreeSet<&String> = old.callees.keys().chain(new.callees.keys()).collect();
        let mut changed: Vec<&str> = names
            .into_iter()
            .filter(|name| total(old, name) != total(new, name))
            .map(String::as_str)
            .collect();
        changed.sort_by_key(|name| {
            let name = (*name).to_owned();
            -(total(new, &name) - total(old, &name)).abs()
        });
        for (mut cause, sums) in found {
            if cause.basis == Basis::Called && !changed.is_empty() {
                cause.name = Some(changed.join(", "));
            }
            let row = causes.entry(cause).or_default();
            row.1 += 1;
            for (kind, amount) in sums {
                *row.0.entry(kind).or_default() += amount;
            }
        }
    }
}

/// Gas by kind for each cause, and the number of calls.
type Causes = BTreeMap<Cause, (BTreeMap<Kind, i64>, usize)>;

/// Hash and size of each class before and after.
fn classes([old, new]: [&Project; 2], calls: &(Vec<Call>, Vec<Call>)) -> Value {
    let sizes = |project: &Project, calls: &[Call]| -> BTreeMap<String, Value> {
        let mut found = BTreeMap::new();
        for call in calls {
            let class = call.class.as_ref().and_then(|path| project.classes.get(path));
            if let Some(class) = class {
                found.entry(call.key.contract.clone()).or_insert_with(|| size(class));
            }
        }
        found
    };
    let (old, new) = (sizes(old, &calls.0), sizes(new, &calls.1));
    let names: BTreeSet<&String> = old.keys().chain(new.keys()).collect();
    names
        .into_iter()
        .map(|name| json!({"contract": name, "old": old.get(name), "new": new.get(name)}))
        .collect()
}

fn size(class: &Class) -> Value {
    json!({"class_hash": class.hash, "sierra_felts": class.sierra_felts, "casm_felts": class.casm_felts,
           "compiler": class.compiler})
}

fn text_at(project: &Project, name: &str, line: u32) -> Option<String> {
    let path = &project.sources.files[project.sources.find(name)? as usize].path;
    let text = std::fs::read_to_string(path).ok()?;
    text.lines().nth(line as usize - 1).map(|line| line.trim().to_owned())
}

/// Calls that the other version does not have, and whether that is because their test fails there.
fn keys(calls: &[Call], other: &[Call], failed: &[String]) -> Value {
    let other: BTreeSet<&Key> = other.iter().map(|call| &call.key).collect();
    let only = calls.iter().filter(|call| !other.contains(&call.key));
    only.map(|call| {
        json!({"test": call.key.test, "entry": call.key.entry(), "number": call.key.number,
               "total": call.total, "test_failed": failed.contains(&call.key.test)})
    })
    .collect()
}

/// A call that succeeds in one version and fails in the other does something else, also if its test
/// passes.
pub(super) fn turned(entries: &[Value]) -> Vec<String> {
    let word = |failed: &Value| match failed.as_bool() {
        Some(true) => Some("fails"),
        Some(false) => Some("succeeds"),
        None => None,
    };
    let text = |entry: &Value, row: &Value| {
        let (old, new) = (word(&row["failed"]["old"])?, word(&row["failed"]["new"])?);
        let (test, number) = (row["test"].as_str()?, &row["number"]);
        let name = entry["entry"].as_str().unwrap_or("?");
        (old != new).then(|| {
            format!(
                "{name} behaves differently: in test {test}, call {number} {old} in the old version \
                 and {new} in the new one"
            )
        })
    };
    let rows =
        entries.iter().flat_map(|entry| list(entry, "calls").iter().map(move |r| (entry, r)));
    rows.filter_map(|(entry, row)| text(entry, row)).collect()
}

pub(super) fn profiles_differ(old: &Value, new: &Value) -> Option<String> {
    let text = "the tests of the two versions ran with different Scarb profiles, and that can change \
                the gas of any line";
    (old != new).then(|| text.into())
}

/// One entry point with its calls.
pub(super) fn rows(
    name: &str,
    pairs: &[(&Call, &Call)],
    limits: &[Limit],
    causes: &[Value],
) -> Value {
    let [usual, panics] = [Limit::of(limits, name), Limit::of_panics(limits, name)];
    let calls = pairs.iter().map(|pair| {
        let ends = pair.0.failed == Some(true) && pair.1.failed == Some(true);
        row(*pair, if ends { panics } else { usual })
    });
    json!({"entry": name, "limit": usual.map(ToString::to_string),
           "limit_of_panics": panics.map(ToString::to_string),
           "calls": calls.collect::<Vec<_>>(), "causes": causes})
}

/// Whether a compared call ends with a panic, so it says little about what a call costs.
pub(super) fn panics(row: &Value) -> bool {
    ["old", "new"].iter().any(|side| row["failed"][side] == true)
}

/// The totals of one call before and after the change.
fn row((old, new): (&Call, &Call), limit: Option<&Limit>) -> Value {
    json!({
        "test": new.key.test, "number": new.key.number, "old": old.total, "new": new.total,
        "change": new.total - old.total,
        "unknown": old.gas.as_ref().err().or(new.gas.as_ref().err()),
        "failed": {"old": old.failed, "new": new.failed},
        "over_limit": limit.is_some_and(|limit| limit.exceeded(old.total, new.total)),
    })
}

/// The largest cause inside a called contract. `follow` leaves a row that only says that a call
/// costs another amount, and goes to the row of that entry point.
fn follow(entries: &[Value], cause: &Value) -> Option<Value> {
    let mut at = cause;
    // Calls can be in a circle.
    for _ in 0..entries.len() {
        if at["basis"] != Basis::Called.text() {
            return None;
        }
        let name = at["name"].as_str()?.split(", ").next()?;
        let entry = entries.iter().find(|entry| entry["entry"] == name)?;
        at = list(entry, "causes").first().filter(|cause| int(&cause["change"]) != 0)?;
        if at["basis"] != Basis::Called.text() {
            return Some(json!({"entry": name, "basis": at["basis"], "estimated": at["estimated"],
                               "known": at["known"], "edit": at["edit"], "line": at["line"],
                               "name": at["name"], "uses": at["uses"]}));
        }
    }
    None
}

/// Calls are paired by position. If a test makes another number of calls to an entry point, a pair
/// can be two different calls.
pub(super) fn shifted(old: &[Call], new: &[Call]) -> Option<String> {
    let count = |calls: &[Call]| {
        let mut counts: BTreeMap<(String, String), usize> = BTreeMap::new();
        for call in calls {
            *counts.entry((call.key.entry(), call.key.test.clone())).or_default() += 1;
        }
        counts
    };
    let (old, new) = (count(old), count(new));
    let mut found = old.iter().filter_map(|(key @ (entry, test), before)| {
        let after = new.get(key).filter(|after| *after != before)?;
        Some(format!("{entry} in {test} ({before} calls before and {after} after)"))
    });
    let first = found.next()?;
    let more = match found.count() {
        0 => String::new(),
        more => format!(" and {more} more"),
    };
    Some(format!(
        "a test makes another number of calls, so the pairs of old and new calls can be wrong: \
         {first}{more}"
    ))
}

/// The calls that both versions have, by entry point.
pub(super) fn pairs<'a>(
    old: &'a [Call],
    new: &'a [Call],
) -> BTreeMap<String, Vec<(&'a Call, &'a Call)>> {
    let before: BTreeMap<&Key, &Call> = old.iter().map(|call| (&call.key, call)).collect();
    let mut entries: BTreeMap<String, Vec<_>> = BTreeMap::new();
    for call in new {
        if let Some(old) = before.get(&call.key) {
            entries.entry(call.key.entry()).or_default().push((*old, call));
        }
    }
    entries
}

pub(super) fn gone(name: &str) -> anyhow::Error {
    let reason = format!(
        "the new version has no call of the entry point `{name}`, and the old one has. It was removed \
         or has another name, so there is nothing to compare"
    );
    Problem::new(Code::UnknownEntryPoint, reason, "use a name that both versions have").into()
}

/// One version, for the parts of the report that need no source.
pub(super) struct Side<'a> {
    pub(super) calls: &'a [Call],
    pub(super) failed: &'a [String],
    pub(super) untraced: Value,
    pub(super) fuzzed: &'a [String],
    pub(super) profiles: Value,
}

impl<'a> Side<'a> {
    pub(super) fn of(project: &'a Project, calls: &'a [Call]) -> Self {
        Self {
            calls,
            failed: &project.failed,
            untraced: untraced(project),
            fuzzed: &project.fuzzed,
            profiles: json!(project.profiles()),
        }
    }

    fn has_gap(&self) -> bool {
        !self.failed.is_empty() || self.untraced.as_array().is_none_or(|rows| !rows.is_empty())
    }
}

/// The result and the report. Without `classes`, the old version is a saved report.
pub(super) fn finish(
    [old, new]: [Side; 2],
    entries: &[Value],
    mut warnings: Vec<String>,
    table: &Prices,
    classes: Option<Value>,
) -> (Verdict, Value) {
    if entries.is_empty() {
        warnings.push("the two versions have no call in common, so nothing was compared".into());
    }
    let rows = || entries.iter().flat_map(|entry| list(entry, "calls"));
    // A test that already failed in the old version says nothing about the change.
    let unknown = old.has_gap()
        || new.has_gap()
        || entries.is_empty()
        || rows().any(|row| !row["unknown"].is_null());
    let over = rows().filter(|row| row["over_limit"] == true).count();
    let verdict = if over > 0 || !new.failed.is_empty() {
        Verdict::Finding
    } else if unknown {
        Verdict::Unknown
    } else {
        Verdict::Complete
    };
    let failed: Vec<Value> = [("new", &new), ("old", &old)]
        .iter()
        .flat_map(|(version, side)| {
            side.failed.iter().map(move |test| json!({"test": test, "version": version}))
        })
        .collect();
    let mut seen = BTreeSet::new();
    let missing = [&old, &new].map(|side| side.untraced.as_array().cloned().unwrap_or_default());
    let missing: Vec<Value> =
        missing.into_iter().flatten().filter(|row| seen.insert(row.to_string())).collect();
    let fuzzed: BTreeSet<&String> = old.fuzzed.iter().chain(new.fuzzed).collect();
    let saved = classes.is_none();
    let next = match next(verdict, new.failed) {
        Some(_) if saved && over > 0 && new.failed.is_empty() => Some(NO_CAUSES),
        next => next,
    };
    let report = json!({
        "format": FORMAT, "result": verdict.name(), "prices": prices(table),
        "profiles": {"old": old.profiles, "new": new.profiles},
        "basis": {"total": TOTAL,
                  "change": if saved { SAVED } else {
                      "measured: the causes add up to the change of the measured calls"
                  },
                  "classes": "compared: the sizes were counted in both classes. The limit is \
                              reported: a constant of the Starknet version"},
        "saved_report": saved, "calls_over_limit": over, "entries": entries,
        "classes": classes.unwrap_or_else(|| json!([])),
        "new_calls": keys(new.calls, old.calls, old.failed),
        "removed_calls": keys(old.calls, new.calls, new.failed),
        "failed_tests": failed, "untraced": missing, "fuzz_tests": fuzzed, "warnings": warnings,
        "next": next,
    });
    (verdict, report)
}

/// The old package, and the same one with other classes. No source changed, so no edit is a cause.
fn other_class(options: &Options, old: &Project) -> Made {
    options.filter.require_used(old)?;
    let run = replaced::Run::new(old, &options.filter, &options.replace)?;
    let new = &run.project;
    let table = table(old, new)?;
    let calls = (old.calls(&table)?, new.calls(&table)?);
    let pairs = pairs(&calls.0, &calls.1);
    let limits = &options.max_increase;
    Limit::check(limits, &pairs.keys().map(String::as_str).collect::<Vec<_>>())?;
    let entries: Vec<Value> =
        pairs.iter().map(|(name, pairs)| rows(name, pairs, limits, &[])).collect();
    let mut warnings = turned(&entries);
    warnings.extend(shifted(&calls.0, &calls.1));
    let classes = classes([old, new], &calls);
    let both = [Side::of(old, &calls.0), Side::of(new, &calls.1)];
    let (verdict, mut report) = finish(both, &entries, warnings, &table, Some(classes));
    report["basis"]["change"] = json!(REPLACED);
    report["replaced"] = run.rows(&options.replace, &calls.1);
    Ok((verdict, report))
}

pub(super) fn run(options: &Options) -> Made {
    if options.old.is_file() {
        return super::saved::run(options);
    }
    let filter = &options.filter;
    let old = Project::read(&options.old, filter).context("the old version")?;
    let Some(new) = &options.new else { return other_class(options, &old) };
    let new = Project::read(new, filter).context("the new version")?;
    if old.root == new.root {
        bail!("OLD and NEW are the same directory. Traces of one version replace the other's");
    }
    if let (Some(name), None) = (filter.unused(&new), filter.unused(&old)) {
        return Err(gone(name));
    }
    filter.require_used(&new)?;
    let table = table(&old, &new)?;
    let calls = (old.calls(&table)?, new.calls(&table)?);
    let edits = Edits::between(&old.sources, &new.sources)?;
    let sides = Sides { old, new, edits };
    let pairs = pairs(&calls.0, &calls.1);
    let limits = &options.max_increase;
    Limit::check(limits, &pairs.keys().map(String::as_str).collect::<Vec<_>>())?;
    let mut entries: Vec<Value> =
        pairs.iter().map(|(name, pairs)| sides.entry(name, pairs, limits)).collect();
    let through: Vec<Vec<Option<Value>>> = entries
        .iter()
        .map(|entry| list(entry, "causes").iter().map(|cause| follow(&entries, cause)).collect())
        .collect();
    for (entry, through) in entries.iter_mut().zip(through) {
        for (i, found) in through.into_iter().enumerate() {
            entry["causes"][i]["through"] = found.unwrap_or(Value::Null);
        }
    }
    let warnings = sides.warnings(&entries, &calls);
    let classes = classes([&sides.old, &sides.new], &calls);
    let both = [Side::of(&sides.old, &calls.0), Side::of(&sides.new, &calls.1)];
    Ok(finish(both, &entries, warnings, &table, Some(classes)))
}

pub(super) fn signed(value: i64) -> String {
    if value > 0 { format!("+{}", number(value)) } else { number(value) }
}

/// The change in percent with two digits.
pub(super) fn percent(old: i64, new: i64) -> String {
    if old == 0 {
        return String::new();
    }
    let share = (i128::from(new - old) * 10_000 / i128::from(old)).unsigned_abs();
    let sign = if new < old { '-' } else { '+' };
    format!("{sign}{}.{:02}%", share / 100, share % 100)
}

/// The line of a cause, with its text.
fn shown(row: &Value) -> String {
    let edit = &row["edit"];
    let (at, removed) = match (&row["line"], &edit["new"]) {
        (Value::Null, Value::Null) if edit["old"].is_object() => (&edit["old"], "removed: "),
        (Value::Null, new) => (new, ""),
        (line, _) => (line, ""),
    };
    format!("{}  {removed}{}", place(at), at["text"].as_str().unwrap_or(""))
}

fn cause(row: &Value, out: &mut String) {
    let edit = &row["edit"];
    let basis = row["basis"].as_str().unwrap_or("?");
    let not_run = int(&row["gas"]["not_run"]);
    let _ = write!(
        out,
        "  {:>13}  {}\n                 {basis}",
        signed(int(&row["change"])),
        shown(row)
    );
    if row["line"].is_object() && edit.is_object() {
        let source = if edit["new"].is_null() { &edit["old"] } else { &edit["new"] };
        let name = row["name"].as_str().map(|name| format!("`{name}` ")).unwrap_or_default();
        let uses = row["uses"].as_str().map(|uses| format!(", through `{uses}`"));
        let _ = write!(out, " ({name}{}{})", place(source), uses.unwrap_or_default());
    }
    if let (Some(name), true) = (row["name"].as_str(), edit.is_null()) {
        let _ = write!(out, " ({name})");
    }
    if not_run != 0 {
        let _ = write!(out, "; {} of it for lines that did not run", signed(not_run));
    }
    let through = &row["through"];
    if through.is_object() {
        let _ = write!(
            out,
            "\n                 the largest cause in {}: {}\n                 {}",
            through["entry"].as_str().unwrap_or("?"),
            shown(through),
            through["basis"].as_str().unwrap_or("?")
        );
    }
    out.push('\n');
}

/// The smallest and the largest change of an entry point, for a report without a line for each call.
fn range(changed: &[&Value]) -> String {
    let mut rows: Vec<(i64, String)> = Vec::new();
    for call in changed {
        let (old, new) = (int(&call["old"]), int(&call["new"]));
        rows.push((new - old, format!("{} {}", signed(new - old), percent(old, new))));
    }
    rows.sort();
    let over = changed.iter().filter(|call| call["over_limit"] == true).count();
    let over = if over > 0 { format!("  {over} OVER THE LIMIT") } else { String::new() };
    match rows.as_slice() {
        [] => String::new(),
        [(first, text), .., (last, other)] if first != last => format!(", {text} to {other}{over}"),
        [(_, text), ..] => format!(", {text}{over}"),
    }
}

fn entry(row: &Value, limit: usize, out: &mut String) {
    let calls = list(row, "calls");
    let changed: Vec<&Value> = calls.iter().filter(|call| int(&call["change"]) != 0).collect();
    let name = row["entry"].as_str().unwrap_or("?");
    if changed.is_empty() {
        let _ = writeln!(out, "\n{name}  no change in {}", count(calls.len(), "call"));
    } else {
        let range = if limit == 0 { range(&changed) } else { String::new() };
        let ended = changed.iter().filter(|call| panics(call)).count();
        let ended = match ended {
            0 => String::new(),
            1 if changed.len() == 1 => ", and it ends with a panic".into(),
            all if all == changed.len() => ", and all of them end with a panic".into(),
            1 => ", 1 of them ends with a panic".into(),
            some => format!(", {some} of them end with a panic"),
        };
        let _ = writeln!(
            out,
            "\n{name}  {} of {} calls changed{range}{ended}",
            changed.len(),
            calls.len()
        );
    }
    // Many tests make the same call. One row stands for all with the same gas.
    let mut rows: Vec<(&Value, usize)> = Vec::new();
    for call in changed {
        let same = |row: &&mut (&Value, usize)| {
            ["old", "new", "failed"].iter().all(|key| row.0[key] == call[key])
        };
        match rows.iter_mut().find(same) {
            Some(row) => row.1 += 1,
            None => rows.push((call, 1)),
        }
    }
    rows.sort_by_key(|(call, _)| (call["over_limit"] != true, panics(call)));
    for (call, calls) in rows.iter().take(limit) {
        let (old, new) = (int(&call["old"]), int(&call["new"]));
        let more = if *calls > 1 {
            format!(" and {}", count(calls - 1, "equal call"))
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "  {:>13} -> {:>13}  {:>12} {:>9}  {} #{}{more}{}{}",
            number(old),
            number(new),
            signed(new - old),
            percent(old, new),
            call["test"].as_str().unwrap_or("?"),
            call["number"],
            if panics(call) { "  ENDS WITH A PANIC" } else { "" },
            if call["over_limit"] == true { "  OVER THE LIMIT" } else { "" }
        );
    }
    if rows.len() > limit && limit > 0 {
        let more: usize = rows[limit..].iter().map(|(_, calls)| calls).sum();
        let _ = writeln!(out, "  ... {} (--lines, --json)", count(more, "more call"));
    }
    let unknown: BTreeSet<&str> =
        calls.iter().filter_map(|call| call["unknown"].as_str()).collect();
    for why in unknown {
        let _ = writeln!(out, "  causes unknown for some calls: {why}");
    }
    if limit == 0 {
        return;
    }
    let causes: Vec<&Value> =
        list(row, "causes").iter().filter(|cause| int(&cause["change"]) != 0).collect();
    if !causes.is_empty() {
        let _ = writeln!(out, "  causes, added up over all calls:");
    }
    for row in causes.iter().take(limit) {
        cause(row, out);
    }
    if causes.len() > limit {
        let _ = writeln!(out, "  ... {} more causes (--lines, --json)", causes.len() - limit);
    }
}

pub(super) fn text(report: &Value, limit: usize) -> String {
    let mut out = String::new();
    let [old, new] = ["old", "new"].map(|side| profiles(&report["profiles"][side]));
    let _ = writeln!(
        out,
        "hc gas diff: {}, Scarb profile {}\n{TOTAL} (prices of Starknet {})",
        report["result"].as_str().unwrap_or("?"),
        if new == old { new } else { format!("{old} before and {new} after") },
        report["prices"]["starknet"].as_str().unwrap_or("?"),
    );
    if report["saved_report"] == true {
        let _ = writeln!(out, "{SAVED}");
    }
    let replaced = list(report, "replaced");
    if !replaced.is_empty() {
        let _ = writeln!(out, "{REPLACED}");
    }
    for one in replaced {
        let text = |key: &str| one[key].as_str().unwrap_or("?").to_owned();
        let _ = writeln!(out, "  {}: {}", text("contract"), text("file"));
    }
    failures(list(report, "failed_tests"), &mut out);
    for row in list(report, "entries") {
        entry(row, limit, &mut out);
    }
    let classes = list(report, "classes");
    if !classes.is_empty() {
        out.push_str("\nclass size (compared)\n");
    }
    let most = int(&report["prices"]["max_class_felts"]);
    for class in classes {
        let part = |key: &str| {
            let (old, new) = (class["old"][key].as_i64(), class["new"][key].as_i64());
            let show = |value: Option<i64>| value.map_or("none".into(), number);
            format!("{} -> {}", show(old), show(new))
        };
        let over = if int(&class["new"]["casm_felts"]) > most { "  above the limit" } else { "" };
        let _ = writeln!(
            out,
            "  {}: CASM {} felts of {}{over}, Sierra {} felts",
            class["contract"].as_str().unwrap_or("?"),
            part("casm_felts"),
            number(most),
            part("sierra_felts")
        );
        let hash = |side: &str| class[side]["class_hash"].as_str().unwrap_or("none");
        if hash("old") == hash("new") {
            let _ = writeln!(out, "    class hash {} in both versions", hash("new"));
        } else {
            let _ = writeln!(out, "    class hash {} -> {}", hash("old"), hash("new"));
        }
    }
    for (key, name, other) in [("new_calls", "new", "old"), ("removed_calls", "removed", "new")] {
        let (lost, only): (Vec<_>, Vec<_>) =
            list(report, key).iter().partition(|call| call["test_failed"] == true);
        if !only.is_empty() {
            let _ = writeln!(out, "not compared: {} {name} calls, see --json", only.len());
        }
        if !lost.is_empty() {
            let _ = writeln!(
                out,
                "not compared: {} calls in tests that fail in the {other} version",
                lost.len()
            );
        }
    }
    gaps(report, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_call_that_starts_to_fail_is_named() {
        let row = |old: Value, new: Value| json!({"test": "t", "number": 2, "failed": {"old": old, "new": new}});
        let rows = [
            row(json!(false), json!(false)),
            row(json!(null), json!(true)),
            row(json!(false), json!(true)),
        ];
        let text = "A.f behaves differently: in test t, call 2 succeeds in the old version and fails in the new one";
        assert_eq!(turned(&[json!({"entry": "A.f", "calls": rows})]), [text]);
    }

    #[test]
    fn a_report_without_lines_has_the_change_of_each_entry_point() {
        let call = |old: i64, new: i64, over: bool| json!({ "test": "t", "number": 1, "old": old, "new": new, "change": new - old, "over_limit": over });
        let text = |calls: Value| {
            let mut out = String::new();
            entry(
                &json!({ "entry": "A.f", "calls": calls, "causes": [{ "change": 5 }] }),
                0,
                &mut out,
            );
            out
        };
        let (less, more) = (call(1000, 900, false), call(1000, 1500, true));
        assert_eq!(
            text(json!([less, call(5, 5, false)])),
            "\nA.f  1 of 2 calls changed, -100 -10.00%\n"
        );
        let both = "\nA.f  2 of 2 calls changed, -100 -10.00% to +500 +50.00%  1 OVER THE LIMIT\n";
        assert_eq!(text(json!([more, less])), both);
        assert_eq!(text(json!([call(5, 5, false)])), "\nA.f  no change in 1 call\n");
    }

    #[test]
    fn a_call_that_ends_with_a_panic_is_marked_and_has_its_own_limit() {
        let call = |number: usize, total: i64, failed: bool| Call {
            key: Key { test: "t".into(), contract: "A".into(), function: "f".into(), number },
            class: None,
            total,
            callees: BTreeMap::new(),
            gas: Ok(super::super::walk::Gas::default()),
            failed: Some(failed),
        };
        let calls = [
            (call(1, 100, false), call(1, 110, false)),
            (call(2, 100, true), call(2, 110, true)),
            // A call that begins to fail keeps the usual limit.
            (call(3, 100, false), call(3, 110, true)),
        ];
        let pairs: Vec<_> = calls.iter().map(|(old, new)| (old, new)).collect();
        let over = |limits: &[&str]| {
            let limits: Vec<_> = limits.iter().map(|text| limit(text).unwrap()).collect();
            let row = rows("A.f", &pairs, &limits, &[]);
            list(&row, "calls").iter().map(|call| call["over_limit"] == true).collect::<Vec<_>>()
        };
        assert_eq!(over(&["5%"]), [true, true, true]);
        assert_eq!(over(&["5%", "panics=10%"]), [true, false, true]);
        assert_eq!(over(&["10%", "panics=5%"]), [false, true, false]);
        assert_eq!(over(&["panics=5%"]), [false, true, false]);
        let mut out = String::new();
        entry(
            &rows("A.f", &pairs, &[limit("10%").unwrap(), limit("panics=5%").unwrap()], &[]),
            9,
            &mut out,
        );
        assert!(out.contains("A.f  3 of 3 calls changed, 2 of them end with a panic"), "{out}");
        let lines: Vec<&str> = out.lines().filter(|line| line.contains(" -> ")).collect();
        assert!(lines[0].ends_with("t #2  ENDS WITH A PANIC  OVER THE LIMIT"), "{out}");
        assert!(
            lines[1].ends_with("t #1") && lines[2].ends_with("t #3  ENDS WITH A PANIC"),
            "{out}"
        );
    }

    #[test]
    fn prints_percent() {
        assert_eq!(percent(1000, 1011), "+1.10%");
        assert_eq!(percent(1000, 995), "-0.50%");
        assert_eq!(percent(0, 5), "");
    }
}
