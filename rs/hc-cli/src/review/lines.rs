//! What the page takes from the reports of the parts: the answers that somebody has to look at, and one
//! fact for each way in which the rest is known.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Result, ensure};
use serde_json::{Value, json};

use super::part::{Part, State};
use crate::diff::class::Class;
use crate::exit::FINDING;
use crate::upgrade::{self, code, interface};
use crate::{same, upgrade::report as storage_report};

/// The answers that a line of `--accept` can name.
pub(super) const RESULTS: [&str; 9] = [
    "different",
    "not decided",
    "no counterpart",
    "breaking",
    "changed",
    "removed",
    "unknown",
    "too large",
    "over the limit",
];
/// The answers that say no. Everything else is unknown, also a word that nobody knows here.
const FINDINGS: [&str; 7] =
    ["different", "breaking", "changed", "removed", "too large", "over the limit", "test failed"];
/// How a part can be known, from the strongest on.
pub(super) const BASES: [&str; 6] =
    ["proved", "measured", "compared", "estimated", "reported", "unknown"];

pub(super) fn list(value: &Value) -> impl Iterator<Item = &Value> {
    value.as_array().into_iter().flatten()
}

pub(super) fn text(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

/// A word of the table of the conventions, or `unknown`.
fn basis(word: &str) -> &'static str {
    BASES.into_iter().find(|known| *known == word).unwrap_or("unknown")
}

/// Something that a part says about much of the contract.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Fact {
    basis: &'static str,
    text: String,
}

impl Fact {
    fn new(basis: &'static str, text: impl Into<String>) -> Self {
        Self { basis, text: text.into() }
    }

    pub(super) fn json(&self) -> Value {
        json!({ "basis": self.basis, "text": self.text })
    }
}

/// An answer that somebody has to look at.
struct Line<'a> {
    kind: &'a str,
    name: String,
    result: &'a str,
    basis: &'static str,
    text: String,
    /// The fingerprint of the answer and of what it rests on. Nobody can accept a line without one.
    mark: Option<String>,
}

impl Line<'_> {
    fn json(self, part: &Part, contract: &str) -> Value {
        let weight = if FINDINGS.contains(&self.result) { "finding" } else { "unknown" };
        let what = [contract, self.kind, &self.name].join(" ");
        let line =
            self.mark.as_ref().map(|mark| format!("{} = {} {mark}", what.trim_end(), self.result));
        json!({
            "part": part.title(), "contract": contract, "kind": self.kind, "name": self.name,
            "result": self.result, "weight": weight, "basis": self.basis, "text": self.text,
            "mark": self.mark, "accept_line": line, "accepted": null, "next": null,
        })
    }
}

fn mark(contract: &str, kind: &str, name: &str, result: &str, about: &str) -> String {
    upgrade::mark(&[contract, kind, name, result, about])
}

/// Both versions of a class, for the fingerprints. `row` has the paths and the digests of a report, and the
/// files have to be the ones that this report is about.
struct Sides([Option<Class>; 2]);

impl Sides {
    fn read(row: &Value) -> Result<Self> {
        let side = |key: &str| -> Result<Option<Class>> {
            let Some(path) = row[key].as_str() else { return Ok(None) };
            let class = Class::read(Path::new(path))?;
            let same = class.identity["file_sha256"] == row["identity"][key]["file_sha256"];
            ensure!(same, "{path} changed while the command ran. Run it again");
            Ok(Some(class))
        };
        Ok(Self([side("old")?, side("new")?]))
    }

    fn both(&self, of: impl Fn(&Class) -> String) -> String {
        let sides = self.0.each_ref().map(|side| side.as_ref().map_or_else(|| "-".into(), &of));
        sides.join(" is now ")
    }

    /// All code that an entry point reaches.
    fn code(&self, kind: &str, selector: &str) -> String {
        self.both(|class| code::entry(class, kind, selector).unwrap_or_else(|| "-".into()))
    }

    /// The parts of the ABI that a name leads to.
    fn form(&self, name: &str) -> String {
        self.both(|class| interface::form(&class.seen["abi"], name))
    }
}

type Rows = Vec<Value>;

/// The lines of one contract, in the form that `Expected::accept` reads.
fn row(contract: &str, path: &Value, findings: &[Value]) -> Value {
    json!({ "name": contract, "path": path, "findings": findings })
}

fn behaviour(part: &Part, rows: &mut Rows) -> Result<()> {
    for class in list(&part.report["classes"]) {
        let name = text(&class["name"]);
        let lonely = class["result"] == "no counterpart" || same::is_empty(class);
        let open = || list(&class["entry_points"]).filter(|row| !is_same(row));
        if !lonely && list(&class["entry_points"]).next().is_none() {
            // Neither an entry point nor a reason for that.
            rows.push(row(name, &Value::Null, &[strange(part, name)]));
            continue;
        }
        if !lonely && open().next().is_none() {
            continue;
        }
        let sides = Sides::read(class)?;
        let mut lines = vec![];
        let points = if lonely { vec![class] } else { open().collect() };
        for point in points {
            // A class that is gone is an answer. Nobody knows anything about a new one.
            let gone = class["result"] == "no counterpart" && class["only_in"] == "old";
            let result = if gone { "removed" } else { text(&point["result"]) };
            let known = RESULTS.into_iter().find(|known| *known == result).unwrap_or("unknown");
            let basis = match known {
                "different" => basis(text(&point["basis"])),
                "no counterpart" | "removed" => "compared",
                _ => "unknown",
            };
            let (kind, title, about) = if lonely {
                ("class", String::new(), sides.both(|class| class.seen.to_string()))
            } else {
                let (kind, selector) = (text(&point["kind"]), text(&point["selector"]));
                let title = match kind {
                    "external" => text(&point["name"]).to_owned(),
                    kind => format!("{kind} {}", text(&point["name"])),
                };
                ("behaviour", title, format!("{kind} {selector} {}", sides.code(kind, selector)))
            };
            let mark = Some(mark(name, kind, &title, known, &about));
            let text = same::markdown::reason(point);
            lines.push(
                Line { kind, name: title, result: known, basis, text, mark }.json(part, name),
            );
        }
        rows.push(row(name, &Value::Null, &lines));
    }
    Ok(())
}

/// Only an answer with a known basis is as good as `same`.
fn is_same(row: &Value) -> bool {
    same::settled(row) && matches!(text(&row["basis"]), "proved" | "compared")
}

fn interfaces(part: &Part, storage: bool, rows: &mut Rows) -> Result<()> {
    let judged = &part.report["max_casm"];
    for class in list(&part.report["classes"]) {
        let name = text(&class["name"]);
        let abi = &class["abi"];
        let changes: Vec<&Value> =
            list(&abi["changes"]).filter(|change| !harmless(change)).collect();
        // The storage part says more about these types.
        let stored: Vec<&Value> =
            list(&abi["types"]).filter(|ty| !storage && ty["stored"] == true).collect();
        let mut lines = vec![];
        if !changes.is_empty() || !stored.is_empty() || abi["result"] == "unknown" {
            let sides = Sides::read(class)?;
            let mut push = |title: String, result, basis, text: String, about: String| {
                let mark = Some(mark(name, "abi", &title, result, &about));
                lines.push(
                    Line { kind: "abi", name: title, result, basis, text, mark }.json(part, name),
                );
            };
            for change in changes {
                let item = text(&change["name"]);
                let breaking = change["effect"] == "breaking";
                let (result, basis) =
                    if breaking { ("breaking", "compared") } else { ("unknown", "unknown") };
                let title = [&change["item"], &change["name"], &change["what"]].map(text).join(" ");
                let forms = [("old", &change["old"]), ("new", &change["new"])];
                let forms = forms
                    .iter()
                    .filter_map(|(side, form)| Some(format!("{side}: {}", form.as_str()?)));
                let forms = forms.collect::<Vec<_>>().join(", ");
                let why = [text(&change["why"]).to_owned(), forms];
                let why =
                    why.into_iter().filter(|part| !part.is_empty()).collect::<Vec<_>>().join(". ");
                let last = item.rsplit('.').next().unwrap_or(item);
                push(title, result, basis, why, format!("{change} {}", sides.form(last)));
            }
            for ty in stored {
                let title = format!("type {}", text(&ty["name"]));
                let why = "the contract keeps this type in storage, and its parts changed. Nobody compared the storage";
                push(
                    title,
                    "unknown",
                    "unknown",
                    why.into(),
                    format!("{ty} {}", sides.form(text(&ty["name"]))),
                );
            }
            if abi["result"] == "unknown" {
                let about = sides.both(|class| class.seen["abi"].to_string());
                push(String::new(), "unknown", "unknown", text(&abi["reason"]).to_owned(), about);
            }
        }
        for over in list(&judged["over"]).filter(|over| over["name"] == class["name"]) {
            let felts =
                format!("{} felts of CASM, and Starknet takes {}", over["felts"], judged["felts"]);
            let mark = Some(mark(name, "size", "", "too large", &felts));
            let line = Line {
                kind: "size",
                name: String::new(),
                result: "too large",
                basis: "reported",
                text: felts,
                mark,
            };
            lines.push(line.json(part, name));
        }
        if list(&judged["unknown"]).any(|unknown| *unknown == class["name"]) {
            let why = text(&class["size"]["casm_felts"]["reason"]).to_owned();
            let line = Line {
                kind: "size",
                name: String::new(),
                result: "unknown",
                basis: "unknown",
                text: why,
                mark: None,
            };
            lines.push(line.json(part, name));
        }
        rows.push(row(name, &Value::Null, &lines));
    }
    Ok(())
}

/// Old programs go on as before. Everything else needs a reader, also a word that nobody knows here.
fn harmless(change: &Value) -> bool {
    matches!(text(&change["effect"]), "compatible" | "renamed")
}

/// These findings come from an analysis of the code and not from two declarations.
fn storage_basis(kind: &str, result: &str) -> &'static str {
    match (kind, result) {
        (_, "unknown") => "unknown",
        ("storage" | "entry" | "event" | "contract", _) => "compared",
        _ => "estimated",
    }
}

fn storage(part: &Part, rows: &mut Rows) {
    for contract in list(&part.report["contracts"]) {
        let name = text(&contract["name"]);
        let lines = list(&contract["findings"]).map(|finding| {
            let result = text(&finding["result"]);
            let result = RESULTS.into_iter().find(|known| *known == result).unwrap_or("unknown");
            let kind = text(&finding["kind"]);
            // The mark of the command itself, so a file for it works here too.
            let mark = finding["mark"].as_str().map(str::to_owned);
            Line {
                kind,
                name: text(&finding["name"]).to_owned(),
                result,
                basis: storage_basis(kind, result),
                text: text(&finding["text"]).to_owned(),
                mark,
            }
            .json(part, name)
        });
        rows.push(row(name, &contract["path"], &lines.collect::<Vec<_>>()));
    }
}

/// The new totals are measured. Against a saved report they are only compared with its numbers.
fn gas_basis(report: &Value) -> &'static str {
    if report["saved_report"] == false { "measured" } else { "compared" }
}

fn gas(part: &Part, limited: bool, rows: &mut Rows) {
    let known = gas_basis(&part.report);
    for entry in list(&part.report["entries"]) {
        let full = text(&entry["entry"]);
        let (contract, name) = full.rsplit_once('.').unwrap_or(("-", full));
        let mut lines = vec![];
        for call in list(&entry["calls"]) {
            let what = format!("call {} in test {}", call["number"], text(&call["test"]));
            let limit = if call["failed"]["old"] == true && call["failed"]["new"] == true {
                &entry["limit_of_panics"]
            } else {
                &entry["limit"]
            };
            let numbers = format!(
                "{what}: {} is {} now. The limit is {}",
                call["old"],
                call["new"],
                text(limit)
            );
            let line = if call["over_limit"] == true {
                let mark = Some(mark(contract, "gas", name, "over the limit", &numbers));
                Line {
                    kind: "gas",
                    name: name.into(),
                    result: "over the limit",
                    basis: known,
                    text: numbers,
                    mark,
                }
            } else if !call["unknown"].is_null() {
                let why = format!("{what}: {}", text(&call["unknown"]));
                Line {
                    kind: "gas",
                    name: name.into(),
                    result: "unknown",
                    basis: "unknown",
                    text: why,
                    mark: None,
                }
            } else {
                continue;
            };
            lines.push(line.json(part, contract));
        }
        rows.push(row(contract, &Value::Null, &lines));
    }
    if limited {
        lost_calls(part, rows);
    }
    let mut lines = vec![];
    let mut test = |name: &str, result, basis, text: String| {
        lines.push(
            Line { kind: "test", name: name.into(), result, basis, text, mark: None }
                .json(part, "-"),
        );
    };
    for failed in list(&part.report["failed_tests"]) {
        let name = text(&failed["test"]);
        if failed["version"] == "new" {
            test(name, "test failed", "measured", "it fails in the new version".into());
        } else {
            test(
                name,
                "unknown",
                "unknown",
                "it failed in the old version, so nothing was compared".into(),
            );
        }
    }
    for lost in list(&part.report["untraced"]) {
        test(text(&lost["test"]), "unknown", "unknown", text(&lost["reason"]).to_owned());
    }
    rows.push(row("-", &Value::Null, &lines));
}

/// Calls that only the old version has. Without a line, a test that is gone takes its limit with it.
fn lost_calls(part: &Part, rows: &mut Rows) {
    let mut tests: BTreeMap<(&str, &str), Vec<String>> = BTreeMap::new();
    // A test that fails has a line of its own.
    for call in list(&part.report["removed_calls"]).filter(|call| call["test_failed"] != true) {
        let gas = format!("call {} with {} gas", call["number"], call["total"]);
        tests.entry((text(&call["entry"]), text(&call["test"]))).or_default().push(gas);
    }
    for ((full, test), calls) in tests {
        let (contract, name) = full.rsplit_once('.').unwrap_or(("-", full));
        let why = format!(
            "{} only in the old version, so nothing compared the gas. The test: {test}: {}",
            plural(calls.len() as u64, "call is", "calls are"),
            calls.join(", ")
        );
        let mark = Some(mark(contract, "gas", name, "unknown", &why));
        let line = Line {
            kind: "gas",
            name: name.into(),
            result: "unknown",
            basis: "unknown",
            text: why,
            mark,
        };
        rows.push(row(contract, &Value::Null, &[line.json(part, contract)]));
    }
}

/// A part that says no or unknown, and this page does not see why.
fn strange(part: &Part, contract: &str) -> Value {
    let text = format!(
        "hc {} answers {}, and this page has no line for it. Read the report of this part",
        part.command, part.report["result"]
    );
    let line = Line {
        kind: "part",
        name: part.title().into(),
        result: "unknown",
        basis: "unknown",
        text,
        mark: None,
    };
    let mut line = line.json(part, contract);
    if part.report["exit_code"] == FINDING {
        line["weight"] = json!("finding");
    }
    line
}

/// A part without a report.
fn missing(part: &Part) -> Value {
    let text = part.reason.clone().unwrap_or_default();
    let line = Line {
        kind: "part",
        name: part.title().into(),
        result: part.state.word(),
        basis: "unknown",
        text,
        mark: None,
    };
    let mut line = line.json(part, "-");
    if part.state == State::Failed && !part.unsupported {
        line["weight"] = json!("failed");
    }
    line["next"] = json!(part.next);
    line
}

/// The exit code of the command says whether something is open, and whether it is a finding. The lines have to
/// say as much.
fn covers(rows: &[Value], code: &Value) -> bool {
    let mut weights =
        rows.iter().flat_map(|row| list(&row["findings"])).map(|line| &line["weight"]);
    if *code == 0 {
        true
    } else if *code == FINDING {
        weights.any(|weight| weight == "finding")
    } else {
        weights.next().is_some()
    }
}

/// All answers that need a reader, by part and contract. `limited`: the user gave a limit for the gas.
pub(super) fn all(parts: &[Part], limited: bool) -> Result<Vec<Value>> {
    let storage_known =
        parts.iter().any(|p| p.command == "upgrade-check" && p.state == State::Complete);
    let mut out = vec![];
    for part in parts.iter().filter(|part| part.asked()) {
        let mut rows = vec![];
        if part.state != State::Complete {
            out.push(row("-", &Value::Null, &[missing(part)]));
            continue;
        }
        match part.command {
            "same" => behaviour(part, &mut rows)?,
            "diff" => interfaces(part, storage_known, &mut rows)?,
            "upgrade-check" => storage(part, &mut rows),
            _ => gas(part, limited, &mut rows),
        }
        if !covers(&rows, &part.report["exit_code"]) {
            rows.push(row("-", &Value::Null, &[strange(part, "-")]));
        }
        out.extend(rows);
    }
    Ok(out)
}

/// `3 same, 1 changed`, without the words that do not occur.
fn tally(counts: &BTreeMap<&str, u64>) -> String {
    let some: Vec<String> =
        counts.iter().filter(|(_, n)| **n > 0).map(|(word, n)| format!("{n} {word}")).collect();
    some.join(", ")
}

fn plural(n: u64, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

/// The words of `rows` with their number, by the way in which each one is known.
fn by_basis<'a>(rows: impl Iterator<Item = (&'static str, &'a str)>, what: &str) -> Vec<Fact> {
    let mut groups: BTreeMap<usize, BTreeMap<&str, u64>> = BTreeMap::new();
    for (basis, word) in rows {
        let at = BASES.iter().position(|known| *known == basis).unwrap_or(BASES.len() - 1);
        *groups.entry(at).or_default().entry(word).or_default() += 1;
    }
    groups
        .iter()
        .map(|(at, counts)| Fact::new(BASES[*at], format!("{what}: {}", tally(counts))))
        .collect()
}

fn size(classes: &Value) -> Option<Fact> {
    let felts = |class: &Value| class["size"]["casm_felts"]["new"].as_u64();
    let largest = list(classes).max_by_key(|class| felts(class))?;
    let (now, limit) = (felts(largest)?, &largest["size"]["casm_limit"]["felts"]);
    let before = &largest["size"]["casm_felts"]["old"];
    let name = text(&largest["name"]);
    let text = if before.is_null() {
        format!("the largest class is {name} with {now} felts of CASM. Starknet takes {limit}")
    } else {
        format!(
            "the largest class is {name} with {now} felts of CASM, and before {before}. Starknet takes {limit}"
        )
    };
    Some(Fact::new("reported", text))
}

/// What a whole report says, with one line for each way in which it is known.
pub(super) fn facts(part: &Part) -> Vec<Fact> {
    if part.state != State::Complete {
        return vec![];
    }
    let report = &part.report;
    match part.command {
        "same" => {
            let points = list(&report["classes"]).flat_map(|class| list(&class["entry_points"]));
            let rows = points.map(|row| {
                let basis = match text(&row["result"]) {
                    "not decided" => "unknown",
                    "no counterpart" => "compared",
                    _ => basis(text(&row["basis"])),
                };
                (basis, text(&row["result"]))
            });
            by_basis(rows, "entry points")
        }
        "diff" => {
            let classes = || list(&report["classes"]);
            let points = classes().flat_map(|class| list(&class["entry_points"]));
            let mut out = by_basis(
                points.map(|row| ("compared", text(&row["result"]))),
                "code of the entry points",
            );
            let changes = classes().flat_map(|class| list(&class["abi"]["changes"]));
            let changes: Vec<&Value> = changes.collect();
            if changes.is_empty() {
                let known = classes().filter(|class| class["abi"]["result"] == "equal").count();
                if known > 0 {
                    out.push(Fact::new(
                        "compared",
                        format!("equal ABI: {}", plural(known as u64, "class", "classes")),
                    ));
                }
            } else {
                let rows = changes.iter().map(|row| {
                    let effect = text(&row["effect"]);
                    (if effect == "unknown" { "unknown" } else { "compared" }, effect)
                });
                out.extend(by_basis(rows, "changes of the ABI"));
            }
            out.extend(size(&report["classes"]));
            out
        }
        "upgrade-check" => {
            let rows = list(&report["contracts"]).flat_map(|contract| list(&contract["variables"]));
            let rows = rows.map(|row| {
                let result = text(&row["result"]);
                (if result == "unknown" { "unknown" } else { "compared" }, result)
            });
            by_basis(rows, "variables")
        }
        _ => {
            let known = gas_basis(report);
            let calls = list(&report["entries"]).flat_map(|entry| list(&entry["calls"]));
            let rows = calls.map(|call| {
                let (Some(old), Some(new)) = (call["old"].as_i64(), call["new"].as_i64()) else {
                    return ("unknown", "unknown");
                };
                (
                    known,
                    match new.cmp(&old) {
                        Ordering::Greater => "dearer",
                        Ordering::Less => "cheaper",
                        Ordering::Equal => "with the old gas",
                    },
                )
            });
            by_basis(rows, "calls in the tests")
        }
    }
}

/// What a reader has to know next to the answers.
pub(super) fn notes(part: &Part) -> Vec<String> {
    let report = &part.report;
    match (part.state, part.command) {
        (State::Complete, "same") => list(&report["classes"])
            .flat_map(|class| {
                let warnings = same::report::class_warnings(class).into_iter();
                warnings.map(|text| format!("{}: {text}", self::text(&class["name"])))
            })
            .collect(),
        (State::Complete, "upgrade-check") => storage_report::notes(report),
        (State::Complete, "gas diff") => {
            let mut out: Vec<String> =
                list(&report["warnings"]).map(|warning| text(warning).to_owned()).collect();
            // A test that fails has a line of its own.
            for (key, side) in [("removed_calls", "old"), ("new_calls", "new")] {
                let calls = list(&report[key]).filter(|call| call["test_failed"] != true);
                let tests: Vec<&str> = calls.map(|call| text(&call["test"])).collect();
                if !tests.is_empty() {
                    let calls = plural(tests.len() as u64, "call is", "calls are");
                    let tests = tests.into_iter().collect::<BTreeSet<_>>();
                    let tests = tests.into_iter().collect::<Vec<_>>().join(", ");
                    out.push(format!(
                        "{calls} only in the {side} version, so nothing compared the gas. The tests: {tests}"
                    ));
                }
            }
            out
        }
        _ => vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_strange_word_is_never_good() {
        assert_eq!(basis("proven"), "unknown");
        assert!(!is_same(&json!({ "result": "same", "basis": "estimated" })));
        assert!(!is_same(&json!({ "result": "same" })));
        assert!(is_same(&json!({ "result": "same", "basis": "proved" })));
        assert!(!harmless(&json!({ "effect": "?" })));
        assert_eq!(gas_basis(&json!({})), "compared");
    }

    #[test]
    fn the_lines_say_as_much_as_the_exit_code() {
        let rows = |weight: &str| [row("a", &Value::Null, &[json!({ "weight": weight })])];
        assert!(covers(&[], &json!(0)));
        assert!(!covers(&[], &json!(3)) && !covers(&[], &json!(1)));
        assert!(covers(&rows("unknown"), &json!(3)) && !covers(&rows("unknown"), &json!(1)));
        assert!(covers(&rows("finding"), &json!(1)));
    }

    #[test]
    fn strengths_have_counts_of_their_own() {
        let rows = [
            ("proved", "same"),
            ("compared", "same"),
            ("proved", "same"),
            ("measured", "different"),
        ];
        let facts = by_basis(rows.into_iter(), "x");
        let shown: Vec<_> = facts.iter().map(|fact| (fact.basis, fact.text.as_str())).collect();
        assert_eq!(
            shown,
            [("proved", "x: 2 same"), ("measured", "x: 1 different"), ("compared", "x: 1 same")]
        );
    }

    #[test]
    fn every_answer_that_says_no_can_be_accepted_or_is_a_test() {
        assert!(FINDINGS.iter().all(|word| RESULTS.contains(word) || *word == "test failed"));
    }
}
