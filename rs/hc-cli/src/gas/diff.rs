//! `hc gas diff OLD NEW`: the gas of each call before and after a change, and the edits behind it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::PathBuf;

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use super::cause::{Basis, Cause, Edits};
use super::class::{Class, Unsupported};
use super::limit::{Limit, limit};
use super::prices::Prices;
use super::project::{Call, Filter, Key, Project};
use super::report::{
    TOTAL, count, failures, gaps, int, kinds, list, next, number, place, prices, profiles, untraced,
};
use super::walk::Kind;
use super::{Made, Output, Verdict};
use crate::problem::{Code, Problem};

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
const FORMAT: &str = "hc-gas-diff/v1";

#[derive(Debug, clap::Args)]
pub(super) struct Options {
    /// Package directory of the old version, with its saved traces.
    old: PathBuf,
    /// Package directory of the new version, with its saved traces.
    new: PathBuf,
    #[command(flatten)]
    filter: Filter,
    /// Fail with exit code 1 if a call costs more than this above the old version: `1%` or `5000`.
    /// Give it again for an entry point with a limit of its own: `Token.transfer=20%`.
    #[arg(long, value_name = "LIMIT", value_parser = limit)]
    max_increase: Vec<Limit>,
    #[command(flatten)]
    pub(super) output: Output,
}

impl Options {
    pub(super) fn packages(&self) -> [&std::path::Path; 2] {
        [&self.old, &self.new]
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
        let mut warnings = Vec::new();
        for entry in entries {
            let turned = turned(list(entry, "calls"));
            let name = entry["entry"].as_str().unwrap_or("?");
            warnings
                .extend(turned.iter().map(|text| format!("{name} behaves differently: {text}")));
        }
        for (side, project) in [("old", &self.old), ("new", &self.new)] {
            warnings.extend(project.warnings.iter().map(|text| format!("{side} version: {text}")));
        }
        if entries.is_empty() {
            warnings
                .push("the two versions have no call in common, so nothing was compared".into());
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
        let profiles = (self.old.profiles(), self.new.profiles());
        if profiles.0 != profiles.1 {
            warnings.push(
                "the tests of the two versions ran with different Scarb profiles, and that can change \
                 the gas of any line"
                    .into(),
            );
        }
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

    fn classes(&self, calls: &(Vec<Call>, Vec<Call>)) -> Value {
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
        let (old, new) = (sizes(&self.old, &calls.0), sizes(&self.new, &calls.1));
        let names: BTreeSet<&String> = old.keys().chain(new.keys()).collect();
        names
            .into_iter()
            .map(|name| json!({"contract": name, "old": old.get(name), "new": new.get(name)}))
            .collect()
    }

    fn entry(&self, name: &str, pairs: &[(&Call, &Call)], limit: Option<&Limit>) -> Value {
        let mut causes = Causes::new();
        let mut rows = Vec::new();
        for (old, new) in pairs {
            let unknown = old.gas.as_ref().err().or(new.gas.as_ref().err());
            self.add((old, new), &mut causes);
            rows.push(json!({
                "test": new.key.test, "number": new.key.number, "old": old.total, "new": new.total,
                "change": new.total - old.total, "unknown": unknown,
                "failed": {"old": old.failed, "new": new.failed},
                "over_limit": limit.is_some_and(|limit| limit.exceeded(old.total, new.total)),
            }));
        }
        let mut causes: Vec<_> = causes.into_iter().collect();
        causes.sort_by_key(|(_, (sums, _))| -sums.values().sum::<i64>().abs());
        let causes: Vec<Value> =
            causes.iter().map(|(cause, (sums, calls))| self.cause(cause, sums, *calls)).collect();
        json!({"entry": name, "limit": limit.map(ToString::to_string), "calls": rows,
               "causes": causes})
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
fn keys(calls: &[Call], other: &BTreeMap<&Key, &Call>, failed: &[String]) -> Value {
    let only = calls.iter().filter(|call| !other.contains_key(&call.key));
    only.map(|call| {
        json!({"test": call.key.test, "entry": call.key.entry(), "number": call.key.number,
               "total": call.total, "test_failed": failed.contains(&call.key.test)})
    })
    .collect()
}

/// A call that succeeds in one version and fails in the other does something else, also if its test
/// passes.
fn turned(rows: &[Value]) -> Vec<String> {
    let word = |failed: &Value| match failed.as_bool() {
        Some(true) => Some("fails"),
        Some(false) => Some("succeeds"),
        None => None,
    };
    let text = |row: &Value| {
        let (old, new) = (word(&row["failed"]["old"])?, word(&row["failed"]["new"])?);
        let (test, number) = (row["test"].as_str()?, &row["number"]);
        (old != new).then(|| {
            format!(
                "in test {test}, call {number} {old} in the old version and {new} in the new one"
            )
        })
    };
    rows.iter().filter_map(text).collect()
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
fn shifted(old: &[Call], new: &[Call]) -> Option<String> {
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

pub(super) fn run(options: &Options) -> Made {
    let filter = &options.filter;
    let old = Project::read(&options.old, filter).context("the old version")?;
    let new = Project::read(&options.new, filter).context("the new version")?;
    if old.root == new.root {
        bail!("OLD and NEW are the same directory. Traces of one version replace the other's");
    }
    if let (Some(name), None) = (filter.unused(&new), filter.unused(&old)) {
        return Err(Problem::new(
            Code::UnknownEntryPoint,
            format!(
                "the new version has no call of the entry point `{name}`, and the old one has. It \
                 was removed or has another name, so there is nothing to compare"
            ),
            "use a name that both versions have",
        )
        .into());
    }
    filter.require_used(&new)?;
    let table = table(&old, &new)?;
    let calls = (old.calls(&table)?, new.calls(&table)?);
    let edits = Edits::between(&old.sources, &new.sources)?;
    let sides = Sides { old, new, edits };
    let before: BTreeMap<&Key, &Call> = calls.0.iter().map(|call| (&call.key, call)).collect();
    let after: BTreeMap<&Key, &Call> = calls.1.iter().map(|call| (&call.key, call)).collect();
    let mut entries: BTreeMap<String, Vec<(&Call, &Call)>> = BTreeMap::new();
    for (key, call) in &after {
        if let Some(old) = before.get(key) {
            entries.entry(key.entry()).or_default().push((old, call));
        }
    }
    let limits = &options.max_increase;
    Limit::check(limits, &entries.keys().map(String::as_str).collect::<Vec<_>>())?;
    let mut entries: Vec<Value> = entries
        .iter()
        .map(|(name, pairs)| sides.entry(name, pairs, Limit::of(limits, name)))
        .collect();
    let through: Vec<Vec<Option<Value>>> = entries
        .iter()
        .map(|entry| list(entry, "causes").iter().map(|cause| follow(&entries, cause)).collect())
        .collect();
    for (entry, through) in entries.iter_mut().zip(through) {
        for (i, found) in through.into_iter().enumerate() {
            entry["causes"][i]["through"] = found.unwrap_or(Value::Null);
        }
    }
    let rows = || entries.iter().flat_map(|entry| list(entry, "calls"));
    let warnings = sides.warnings(&entries, &calls);
    // A test that already failed in the old version says nothing about the change.
    let gap = |project: &Project| !project.untraced.is_empty() || !project.failed.is_empty();
    let unknown = gap(&sides.old)
        || gap(&sides.new)
        || entries.is_empty()
        || rows().any(|row| !row["unknown"].is_null());
    let over = rows().filter(|row| row["over_limit"] == true).count();
    let verdict = if over > 0 || !sides.new.failed.is_empty() {
        Verdict::Finding
    } else if unknown {
        Verdict::Unknown
    } else {
        Verdict::Complete
    };
    let failed: Vec<Value> = [("new", &sides.new), ("old", &sides.old)]
        .iter()
        .flat_map(|(version, project)| {
            project.failed.iter().map(move |test| json!({"test": test, "version": version}))
        })
        .collect();
    let mut missing = untraced(&sides.old);
    if let (Value::Array(all), Value::Array(more)) = (&mut missing, untraced(&sides.new)) {
        all.extend(more);
        let mut seen = BTreeSet::new();
        all.retain(|row| seen.insert(row.to_string()));
    }
    let report = json!({
        "format": FORMAT, "result": verdict.name(), "prices": prices(&table),
        "profiles": {"old": sides.old.profiles(), "new": sides.new.profiles()},
        "basis": {"total": TOTAL,
                  "change": "measured: the causes add up to the change of the measured calls",
                  "classes": "compared: the sizes were counted in both classes. The limit is \
                              reported: a constant of the Starknet version"},
        "calls_over_limit": over, "entries": entries, "classes": sides.classes(&calls),
        "new_calls": keys(&calls.1, &before, &sides.old.failed),
        "removed_calls": keys(&calls.0, &after, &sides.new.failed),
        "failed_tests": failed, "untraced": missing, "warnings": warnings, "next": next(verdict, &sides.new.failed),
    });
    Ok((verdict, report))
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

fn entry(row: &Value, limit: usize, out: &mut String) {
    let calls = list(row, "calls");
    let changed: Vec<&Value> = calls.iter().filter(|call| int(&call["change"]) != 0).collect();
    let name = row["entry"].as_str().unwrap_or("?");
    if changed.is_empty() {
        let _ = writeln!(out, "\n{name}  no change in {} calls", calls.len());
    } else {
        let _ = writeln!(out, "\n{name}  {} of {} calls changed", changed.len(), calls.len());
    }
    // Many tests make the same call. One row stands for all with the same gas.
    let mut rows: Vec<(&Value, usize)> = Vec::new();
    for call in changed {
        let same = |row: &&mut (&Value, usize)| {
            ["old", "new"].iter().all(|side| row.0[side] == call[side])
        };
        match rows.iter_mut().find(same) {
            Some(row) => row.1 += 1,
            None => rows.push((call, 1)),
        }
    }
    rows.sort_by_key(|(call, _)| call["over_limit"] != true);
    for (call, calls) in rows.iter().take(limit) {
        let (old, new) = (int(&call["old"]), int(&call["new"]));
        let more = if *calls > 1 {
            format!(" and {}", count(calls - 1, "equal call"))
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "  {:>13} -> {:>13}  {:>12} {:>9}  {} #{}{more}{}",
            number(old),
            number(new),
            signed(new - old),
            percent(old, new),
            call["test"].as_str().unwrap_or("?"),
            call["number"],
            if call["over_limit"] == true { "  OVER THE LIMIT" } else { "" }
        );
    }
    if rows.len() > limit {
        let more: usize = rows[limit..].iter().map(|(_, calls)| calls).sum();
        let _ = writeln!(out, "  ... {} (--lines, --json)", count(more, "more call"));
    }
    let unknown: BTreeSet<&str> =
        calls.iter().filter_map(|call| call["unknown"].as_str()).collect();
    for why in unknown {
        let _ = writeln!(out, "  causes unknown for some calls: {why}");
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
        let found = turned(&rows);
        assert_eq!(
            found,
            ["in test t, call 2 succeeds in the old version and fails in the new one"]
        );
    }

    #[test]
    fn prints_percent() {
        assert_eq!(percent(1000, 1011), "+1.10%");
        assert_eq!(percent(1000, 995), "-0.50%");
        assert_eq!(percent(0, 5), "");
    }
}
