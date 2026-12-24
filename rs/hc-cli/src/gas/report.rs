//! The report of `hc gas` as JSON, and the text for people, which is made only from the JSON.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::path::Path;

use anyhow::Context;
use serde_json::{Map, Value, json};

use super::prices::Prices;
use super::project::{Call, Filter, Project};
use super::source::Place;
use super::walk::{Gas, Kind};
use super::{Made, Verdict};

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
pub(super) const FORMAT: &str = "hc-gas/v1";

/// Gas of one source line.
#[derive(Clone, Debug, Default)]
struct Line {
    kinds: BTreeMap<Kind, i64>,
    /// Gas of this line and of all that it calls, without the gas for lines that did not run.
    inclusive: i64,
}

pub(super) fn kinds(sums: &BTreeMap<Kind, i64>) -> Value {
    let row = Kind::ALL
        .iter()
        .map(|kind| (kind.name().to_owned(), json!(sums.get(kind).copied().unwrap_or(0))));
    Value::Object(row.collect::<Map<_, _>>())
}

pub(super) fn sum<'a>(gas: impl IntoIterator<Item = &'a Gas>) -> BTreeMap<Kind, i64> {
    let mut sums = BTreeMap::new();
    for (&(_, kind), &amount) in gas.into_iter().flatten() {
        *sums.entry(kind).or_default() += amount;
    }
    sums
}

/// Gas belongs to the innermost line of its chain. The lines around it count it as inclusive.
fn by_line(project: &Project, calls: &[&Gas]) -> Vec<(Option<Place>, Line)> {
    let mut lines: BTreeMap<Option<Place>, Line> = BTreeMap::new();
    for (&(chain, kind), &amount) in calls.iter().copied().flatten() {
        let places = project.sources.chain(chain);
        let own = lines.entry(project.sources.shown(chain).map(|at| places[at])).or_default();
        *own.kinds.entry(kind).or_default() += amount;
        if kind != Kind::NotRun {
            for &place in places {
                lines.entry(Some(place)).or_default().inclusive += amount;
            }
        }
    }
    let mut rows: Vec<_> = lines.into_iter().collect();
    rows.sort_by_key(|(place, line)| (-line.kinds.values().sum::<i64>(), *place));
    rows
}

/// Source text of a line, for reading only.
#[derive(Default)]
pub(super) struct Texts(HashMap<u32, Vec<String>>);

impl Texts {
    pub(super) fn line(&mut self, project: &Project, place: Place) -> Option<String> {
        let lines = self.0.entry(place.file).or_insert_with(|| {
            let path = &project.sources.files[place.file as usize].path;
            let text = std::fs::read_to_string(path).unwrap_or_default();
            text.lines().map(|line| line.trim().to_owned()).collect()
        });
        lines.get(place.line as usize - 1).cloned()
    }
}

fn line(project: &Project, texts: &mut Texts, place: Option<Place>, line: &Line) -> Value {
    json!({
        "file": place.map(|at| &project.sources.files[at.file as usize].name),
        "line": place.map(|at| at.line),
        "text": place.and_then(|at| texts.line(project, at)),
        "gas": kinds(&line.kinds),
        "inclusive": line.inclusive,
    })
}

fn call(call: &Call) -> Value {
    let (gas, unknown) = match &call.gas {
        Ok(gas) => (kinds(&sum([gas])), Value::Null),
        Err(reason) => (Value::Null, json!(reason)),
    };
    json!({"test": call.key.test, "number": call.key.number, "total": call.total,
           "ran": call.class.is_some() || call.gas.is_err(), "gas": gas, "unknown": unknown})
}

pub(super) fn prices(prices: &Prices) -> Value {
    json!({"starknet": prices.starknet, "source": prices.source,
           "max_class_felts": prices.max_class_felts})
}

/// Foundry's report has no single call, only these numbers for each test and entry point.
pub(super) const TOTAL: &str = "compared: the number of calls and their least, greatest and mean \
                                gas agree with the gas report of Starknet Foundry";

/// What each kind of number rests on.
fn basis() -> Value {
    json!({
        "total": TOTAL,
        "gas": "measured: from the machine trace, and the sum was compared with the total",
        "not_run": "measured: paid by the call for lines that it did not run. If the call gets a \
                    part back, a rule of this report takes the same share from each of these lines",
    })
}

pub(super) fn untraced(project: &Project) -> Value {
    project.untraced.iter().map(|(test, why)| json!({"test": test, "reason": why})).collect()
}

/// Fuzz tests of one or two versions.
pub(super) fn fuzzed(projects: &[&Project]) -> Value {
    let names: BTreeSet<_> = projects.iter().flat_map(|project| &project.fuzzed).collect();
    json!(names)
}

pub(super) fn run(path: &Path, filter: &Filter) -> Made {
    let project = Project::read(path, filter)?;
    filter.require_used(&project)?;
    let table = project.prices.first().context("no price table")?;
    let calls = project.calls(table)?;
    let mut entries: BTreeMap<String, Vec<&Call>> = BTreeMap::new();
    for call in &calls {
        entries.entry(call.key.entry()).or_default().push(call);
    }
    let mut texts = Texts::default();
    let rows: Vec<Value> = entries
        .iter()
        .map(|(name, calls)| {
            let known: Vec<&Gas> = calls.iter().filter_map(|call| call.gas.as_ref().ok()).collect();
            let lines: Vec<Value> = by_line(&project, &known)
                .into_iter()
                .map(|(place, row)| line(&project, &mut texts, place, &row))
                .collect();
            json!({
                "entry": name, "measured_calls": known.len(), "gas": kinds(&sum(known)),
                "calls": calls.iter().map(|c| call(c)).collect::<Vec<_>>(), "lines": lines,
            })
        })
        .collect();
    let unknown = calls.iter().any(|call| call.gas.is_err()) || !project.untraced.is_empty();
    let verdict = if unknown || calls.is_empty() { Verdict::Unknown } else { Verdict::Complete };
    let report = json!({
        "format": FORMAT, "result": verdict.name(), "basis": basis(), "tests": project.tests,
        "prices": prices(table), "profiles": project.profiles(), "entries": rows,
        "untraced": untraced(&project), "fuzz_tests": fuzzed(&[&project]), "warnings": [],
        "next": next(verdict),
    });
    Ok((verdict, report))
}

/// What to do about calls that could not be measured. `hc gas diff` has more to say about a finding.
pub(super) fn next(verdict: Verdict) -> Option<&'static str> {
    match verdict {
        Verdict::Complete => None,
        Verdict::Finding => Some(
            "look at the edits in `causes` of each call over the limit, or accept them with a higher \
             --max-increase",
        ),
        Verdict::Unknown => Some(
            "read the reasons after `unknown`. --test and --entry leave out what cannot be measured, \
             and --run makes new traces",
        ),
    }
}

/// A number with a space after each group of three digits.
pub(super) fn number(value: i64) -> String {
    let digits = value.unsigned_abs().to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(' ');
        }
        out.push(c);
    }
    if value < 0 { format!("-{out}") } else { out }
}

pub(super) fn int(value: &Value) -> i64 {
    value.as_i64().unwrap_or(0)
}

pub(super) fn list<'a>(value: &'a Value, key: &str) -> &'a [Value] {
    value[key].as_array().map_or(&[], Vec::as_slice)
}

pub(super) fn place(row: &Value) -> String {
    match (row["file"].as_str(), row["line"].as_u64()) {
        (Some(file), Some(line)) => format!("{file}:{line}"),
        _ => "(no single line)".into(),
    }
}

/// The fuzz tests of a report. They are no gap that a user could close, so they do not make it unknown.
pub(super) fn not_measured(report: &Value) -> Option<String> {
    let tests = list(report, "fuzz_tests").len();
    let why = "Foundry saves no trace of a test with many inputs";
    (tests > 0).then(|| format!("not measured: {}. {why}", count(tests, "fuzz test")))
}

/// Unknown parts and warnings, which every text report ends with.
pub(super) fn gaps(report: &Value, out: &mut String) {
    let untraced = list(report, "untraced");
    for row in untraced.iter().take(10) {
        let (test, why) = (row["test"].as_str(), row["reason"].as_str());
        let _ = writeln!(out, "unknown: test {}: {}", test.unwrap_or("?"), why.unwrap_or("?"));
    }
    if untraced.len() > 10 {
        let _ = writeln!(out, "unknown: {} more tests, see --json", untraced.len() - 10);
    }
    if let Some(line) = not_measured(report) {
        let _ = writeln!(out, "{line}");
    }
    for warning in list(report, "warnings") {
        let _ = writeln!(out, "warning: {}", warning.as_str().unwrap_or("?"));
    }
}

/// `1 call`, `2 calls`.
pub(super) fn count(number: usize, name: &str) -> String {
    format!("{number} {name}{}", if number == 1 { "" } else { "s" })
}

/// The Scarb profiles of a report, for its first lines.
pub(super) fn profiles(value: &Value) -> String {
    let names: Vec<&str> =
        value.as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    if names.is_empty() { "unknown".into() } else { names.join(" and ") }
}

fn entry(row: &Value, limit: usize, out: &mut String) {
    let calls = list(row, "calls");
    let known = int(&row["measured_calls"]);
    let _ = writeln!(
        out,
        "\n{}  ({})",
        row["entry"].as_str().unwrap_or("?"),
        count(calls.len(), "call")
    );
    let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
    for why in calls.iter().filter_map(|call| call["unknown"].as_str()) {
        *reasons.entry(why).or_default() += 1;
    }
    for (why, number) in reasons {
        let _ = writeln!(out, "  unknown for {}: {why}", count(number, "call"));
    }
    let idle = calls.iter().filter(|call| call["ran"] == false).count();
    if idle > 0 {
        let _ = writeln!(
            out,
            "  {} ran no code and cost no gas, for example because this entry point does not exist",
            count(idle, "call")
        );
    }
    if known == int(&json!(idle)) {
        return;
    }
    let mean = |value: &Value| number(int(value).div_euclid(known));
    let all: i64 = Kind::ALL.iter().map(|kind| int(&row["gas"][kind.name()])).sum();
    let _ = writeln!(out, "  gas for one call (mean)  {:>13}", number(all.div_euclid(known)));
    for kind in Kind::ALL {
        let value = &row["gas"][kind.name()];
        if int(value) != 0 {
            let name = if kind == Kind::NotRun { "lines that did not run" } else { kind.name() };
            let _ = writeln!(out, "    {name:<22} {:>13}", mean(value));
        }
    }
    let lines = list(row, "lines");
    let _ = writeln!(out, "  {:>12} {:>13} {:>12}  line", "gas", "with calls", "not run");
    for line in lines.iter().take(limit) {
        let own: i64 = Kind::ALL[..6].iter().map(|kind| int(&line["gas"][kind.name()])).sum();
        let _ = writeln!(
            out,
            "  {:>12} {:>13} {:>12}  {}  {}",
            number(own.div_euclid(known)),
            mean(&line["inclusive"]),
            mean(&line["gas"]["not_run"]),
            place(line),
            line["text"].as_str().unwrap_or("")
        );
    }
    if lines.len() > limit {
        let _ = writeln!(out, "  ... {} more lines (--lines, --json)", lines.len() - limit);
    }
}

pub(super) fn text(report: &Value, limit: usize) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "hc gas: {}, {} tests, Scarb profile {}\n{TOTAL} (prices of Starknet {})\n\
         measured: the gas of each line, from the saved traces",
        report["result"].as_str().unwrap_or("?"),
        report["tests"],
        profiles(&report["profiles"]),
        report["prices"]["starknet"].as_str().unwrap_or("?"),
    );
    for row in list(report, "entries") {
        entry(row, limit, &mut out);
    }
    gaps(report, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn groups_digits() {
        assert_eq!(number(0), "0");
        assert_eq!(number(-1_234_567), "-1 234 567");
        assert_eq!(number(100), "100");
    }

    #[test]
    fn a_report_without_lines_is_text_too() {
        let report = json!({"format": FORMAT, "result": "unknown", "tests": 1,
            "prices": {"starknet": "0.14.2"},
            "entries": [{"entry": "A.f", "measured_calls": 0,
                         "calls": [{"unknown": "no class"}], "lines": []}],
            "untraced": [{"test": "t", "reason": "fuzz"}]});
        let text = text(&report, 5);
        assert!(text.contains("unknown for 1 call: no class"));
        assert!(text.contains("unknown: test t: fuzz"));
    }
}
