//! The report of `hc gas` as JSON, and the text for people, which is made only from the JSON.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde_json::{Map, Value, json};

use super::advise::tree::{self, Function};
use super::prices::Prices;
use super::project::{Call, Filter, Project};
use super::source::Place;
use super::walk::{Gas, Kind};
use super::{Made, Verdict};

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
pub(super) const FORMAT: &str = "hc-gas/v1";

/// Functions in the text for each entry point. The rest is in the JSON report.
const FUNCTIONS: usize = 12;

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

/// The functions of the source files that have gas.
struct Functions(Vec<Vec<Function>>);

impl Functions {
    /// A file that is gone has none.
    fn read(project: &Project, calls: &[Call]) -> Result<Self> {
        let chains = calls.iter().filter_map(|call| call.gas.as_ref().ok()).flat_map(Gas::keys);
        let used: BTreeSet<usize> = chains
            .flat_map(|&(chain, _)| project.sources.chain(chain))
            .map(|place| place.file as usize)
            .collect();
        let files = &project.sources.files;
        let used: Vec<usize> = used.into_iter().filter(|&at| files[at].path.is_file()).collect();
        let mut out: Vec<Vec<Function>> = files.iter().map(|_| Vec::new()).collect();
        if !used.is_empty() {
            let paths: Vec<PathBuf> = used.iter().map(|&at| files[at].path.clone()).collect();
            for (at, functions) in used.into_iter().zip(tree::functions(&paths)?) {
                out[at] = functions;
            }
        }
        Ok(Self(out))
    }

    /// The function around a line, as its file and its number in the file.
    fn of(&self, place: Place) -> Option<(u32, usize)> {
        let line = place.line as usize;
        let around = |one: &Function| one.lines.0 <= line && line <= one.lines.1;
        self.0[place.file as usize].iter().rposition(around).map(|at| (place.file, at))
    }

    /// Gas of each function: of its own lines, and with all that it calls. The dearest is the first.
    fn rows(&self, project: &Project, calls: &[&Gas]) -> Vec<Value> {
        let mut sums: BTreeMap<(u32, usize), (i64, i64)> = BTreeMap::new();
        for (&(chain, kind), &amount) in calls.iter().copied().flatten() {
            if kind == Kind::NotRun {
                continue;
            }
            let places = project.sources.chain(chain);
            let shown = project.sources.shown(chain).and_then(|at| self.of(places[at]));
            if let Some(function) = shown {
                sums.entry(function).or_default().0 += amount;
            }
            // A function that calls itself has this gas once.
            for function in places.iter().filter_map(|&at| self.of(at)).collect::<BTreeSet<_>>() {
                sums.entry(function).or_default().1 += amount;
            }
        }
        let mut rows: Vec<_> = sums.into_iter().collect();
        rows.sort_by_key(|&(function, (own, all))| (-all, -own, function));
        rows.into_iter()
            .map(|((file, at), (own, all))| {
                let function = &self.0[file as usize][at];
                json!({
                    "function": function.name, "file": project.sources.files[file as usize].name,
                    "line": function.lines.0, "own": own, "inclusive": all,
                })
            })
            .collect()
    }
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

fn call(call: &Call, keccak: Option<&Value>) -> Value {
    let (gas, unknown) = match &call.gas {
        Ok(gas) => (kinds(&sum([gas])), Value::Null),
        Err(reason) => (Value::Null, json!(reason)),
    };
    json!({"test": call.key.test, "number": call.key.number, "total": call.total,
           "ran": call.class.is_some() || call.gas.is_err(), "failed": call.failed,
           "gas": gas, "unknown": unknown, "keccak": keccak})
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
        "keccak": "measured: invocations and sites from the Sierra walk, rounds from Foundry excluding nested calls. Round gas is included in hashes.",
        "gas": "measured: from the machine trace, and the sum was compared with the total",
        "not_run": "measured: paid by the call for lines that it did not run. If the call gets a \
                    part back, a rule of this report takes the same share from each of these lines",
    })
}

pub(super) fn untraced(project: &Project) -> Value {
    project.untraced.iter().map(|(test, why)| json!({"test": test, "reason": why})).collect()
}

/// Tests that Foundry reports as failed. They have no gas.
pub(super) fn failed_tests(project: &Project) -> Value {
    project.failed.iter().map(|test| json!({"test": test})).collect()
}

/// The classes that these calls ran, by contract. With the hash a reader can see that another report is about
/// the same class.
pub(super) fn classes<'a>(project: &Project, calls: impl IntoIterator<Item = &'a Call>) -> Value {
    let class = |call: &'a Call| {
        let hash = project.classes.get(call.class.as_ref()?)?.hash.as_deref();
        Some((&call.key.contract, hash))
    };
    let found: BTreeSet<_> = calls.into_iter().filter_map(class).collect();
    found
        .into_iter()
        .map(|(contract, hash)| json!({"contract": contract, "class_hash": hash}))
        .collect()
}

/// The calls that the sums of an entry point have, and whether they failed. A call that ends early
/// with a panic is no example of what a call costs, so it only counts if no call succeeds.
fn summed<'a>(calls: &[&'a Call]) -> (Vec<&'a Gas>, bool) {
    let of = |failed: bool| {
        let calls = calls.iter().filter(move |call| call.failed == Some(failed));
        calls.filter_map(|call| call.gas.as_ref().ok()).collect::<Vec<&Gas>>()
    };
    let good = of(false);
    if good.is_empty() { (of(true), true) } else { (good, false) }
}

pub(super) fn run(path: &Path, filter: &Filter) -> Made {
    let project = Project::read(path, filter)?;
    filter.require_used(&project)?;
    let table = project.prices.first().context("no price table")?;
    let calls = project.calls(table)?;
    let functions = Functions::read(&project, &calls)?;
    let mut hashes = BTreeMap::new();
    for (key, walked, rounds) in project.keccak() {
        let mut sites = BTreeMap::<Option<Place>, u64>::new();
        for site in walked.sites.iter().filter(|s| s.name == "Keccak") {
            let place =
                project.sources.shown(site.chain).map(|i| project.sources.chain(site.chain)[i]);
            *sites.entry(place).or_default() += 1;
        }
        let invocations = sites.values().sum::<u64>();
        let lines: Vec<_> = sites
            .into_iter()
            .map(|(p, count)| {
                json!({
                    "file": p.map(|at| &project.sources.files[at.file as usize].name),
                    "line": p.map(|at| at.line), "invocations": count
                })
            })
            .collect();
        hashes.insert(
            key,
            json!({
                "invocations": invocations, "rounds": rounds, "sites": lines,
                "round_gas": rounds * table.syscall("KeccakRound")?.base
            }),
        );
    }
    let mut entries: BTreeMap<String, Vec<&Call>> = BTreeMap::new();
    for call in &calls {
        entries.entry(call.key.entry()).or_default().push(call);
    }
    let mut texts = Texts::default();
    let rows: Vec<Value> = entries
        .iter()
        .map(|(name, calls)| {
            let (known, failed) = summed(calls);
            let by_function = functions.rows(&project, &known);
            let lines: Vec<Value> = by_line(&project, &known)
                .into_iter()
                .map(|(place, row)| line(&project, &mut texts, place, &row))
                .collect();
            json!({
                "entry": name, "measured_calls": known.len(),
                "of_failed_calls": failed && !known.is_empty(), "gas": kinds(&sum(known)),
                "calls": calls.iter().map(|c| call(c, hashes.get(&c.key))).collect::<Vec<_>>(), "lines": lines,
                "functions": by_function,
            })
        })
        .collect();
    let verdict = project.verdict(&calls);
    let report = json!({
        "format": FORMAT, "result": verdict.name(), "basis": basis(), "tests": project.tests,
        "prices": prices(table), "profiles": project.profiles(), "entries": rows,
        "classes": classes(&project, &calls),
        "failed_tests": failed_tests(&project), "untraced": untraced(&project),
        "fuzz_tests": project.fuzzed, "warnings": project.warnings,
        "next": next(verdict, &project.failed),
    });
    Ok((verdict, report))
}

pub(super) const FAILED: &str = "correct the tests in `failed_tests` or the change that broke them, and run \
                                 all tests again";

/// What to do about calls that could not be measured. `hc gas diff` has more to say about a finding.
pub(super) fn next(verdict: Verdict, failed: &[String]) -> Option<&'static str> {
    if !failed.is_empty() {
        return Some(FAILED);
    }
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

/// Failed tests come before all numbers, because the numbers do not have them.
pub(super) fn failures(rows: &[Value], out: &mut String) {
    for row in rows.iter().take(10) {
        let test = row["test"].as_str().unwrap_or("?");
        let version = match row["version"].as_str() {
            Some(version) => format!(" in the {version} version"),
            None => String::new(),
        };
        let _ = writeln!(out, "failed: test {test} does not pass{version}, so it has no gas here");
    }
    if rows.len() > 10 {
        let _ = writeln!(out, "failed: {} more tests, see --json", rows.len() - 10);
    }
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

fn keccak_summary(calls: &[Value], all_failed: bool, known: i64, out: &mut String) {
    let hash_sum = |field: &str| {
        calls
            .iter()
            .filter(|c| c["failed"] == all_failed)
            .map(|c| int(&c["keccak"][field]))
            .sum::<i64>()
    };
    let invokes = hash_sum("invocations");
    if invokes > 0 {
        let _ = writeln!(
            out,
            "      Keccak: {} invocations, {} rounds across {known} calls, {} round gas per call (mean, included above)",
            number(invokes),
            number(hash_sum("rounds")),
            number(hash_sum("round_gas").div_euclid(known))
        );
    }
}

fn entry(row: &Value, limit: usize, out: &mut String) {
    let calls = list(row, "calls");
    let known = int(&row["measured_calls"]);
    let mut failed: Vec<i64> = calls
        .iter()
        .filter(|call| call["failed"] == true)
        .map(|call| int(&call["total"]))
        .collect();
    failed.sort_unstable();
    let name = row["entry"].as_str().unwrap_or("?");
    let _ = write!(out, "\n{name}  ({}", count(calls.len(), "call"));
    let _ = match failed.len() {
        0 => writeln!(out, ")"),
        1 => writeln!(out, ", 1 of them ends with a panic)"),
        many => writeln!(out, ", {many} of them end with a panic)"),
    };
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
    let all_failed = row["of_failed_calls"] == true;
    let which = if all_failed || failed.is_empty() {
        "gas for one call (mean)".to_owned()
    } else {
        format!("mean of {known} that succeed")
    };
    let _ = writeln!(out, "  {which:<24} {:>13}", number(all.div_euclid(known)));
    for kind in Kind::ALL {
        let value = &row["gas"][kind.name()];
        if int(value) != 0 {
            let name = if kind == Kind::NotRun { "lines that did not run" } else { kind.name() };
            let _ = writeln!(out, "    {name:<22} {:>13}", mean(value));
        }
    }
    keccak_summary(calls, all_failed, known, out);
    if let (Some(&least), Some(&most), false) = (failed.first(), failed.last(), all_failed) {
        let range = if least == most {
            number(least)
        } else {
            format!("{} to {}", number(least), number(most))
        };
        let _ = writeln!(out, "  not in it: calls that end with a panic, {range} gas");
    }
    let functions = list(row, "functions");
    if functions.len() > 1 {
        let _ = writeln!(out, "  {:>12} {:>13}  function", "gas", "with calls");
        for one in functions.iter().take(limit.min(FUNCTIONS)) {
            let _ = writeln!(
                out,
                "  {:>12} {:>13}  {}  {}",
                mean(&one["own"]),
                mean(&one["inclusive"]),
                one["function"].as_str().unwrap_or("?"),
                place(one)
            );
        }
        if functions.len() > limit.min(FUNCTIONS) {
            let more = functions.len() - limit.min(FUNCTIONS);
            let _ = writeln!(out, "  ... {more} more functions (--json)");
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
    let result = report["result"].as_str().unwrap_or("?");
    let tests = report["tests"].as_u64().and_then(|tests| usize::try_from(tests).ok());
    let _ = write!(out, "hc gas: {result}, {}", count(tests.unwrap_or(0), "test"));
    if list(report, "entries").is_empty() {
        out.push('\n');
    } else {
        let _ = writeln!(
            out,
            ", Scarb profile {}\n{TOTAL} (prices of Starknet {})\n\
             measured: the gas of each line, from the saved traces",
            profiles(&report["profiles"]),
            report["prices"]["starknet"].as_str().unwrap_or("?"),
        );
    }
    failures(list(report, "failed_tests"), &mut out);
    for row in list(report, "entries") {
        entry(row, limit, &mut out);
    }
    for (i, class) in list(report, "classes").iter().enumerate() {
        out.push_str(if i == 0 { "\nclass hashes\n" } else { "" });
        let [contract, hash] = ["contract", "class_hash"].map(|key| class[key].as_str());
        let _ = writeln!(
            out,
            "  {}: {}",
            contract.unwrap_or("?"),
            hash.unwrap_or("not known without an ABI")
        );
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

    #[test]
    fn a_call_that_fails_is_not_in_the_mean() {
        let call = |total, failed| json!({"total": total, "failed": failed, "unknown": null});
        let mut row = json!({"entry": "A.f", "measured_calls": 2, "of_failed_calls": false,
            "gas": {"storage": 600}, "lines": [],
            "calls": [call(200, false), call(9, true), call(400, false), call(5, true)]});
        let show = |row: &Value| {
            let mut out = String::new();
            entry(row, 5, &mut out);
            out
        };
        let text = show(&row);
        assert!(text.contains("A.f  (4 calls, 2 of them end with a panic)"), "{text}");
        assert!(text.contains("mean of 2 that succeed             300"), "{text}");
        assert!(text.contains("calls that end with a panic, 5 to 9 gas"), "{text}");
        row["calls"] = json!([call(9, true), call(5, true)]);
        (row["of_failed_calls"], row["gas"]["storage"]) = (json!(true), json!(14));
        let text = show(&row);
        assert!(text.contains("gas for one call (mean)              7"), "{text}");
        assert!(!text.contains("not in it"), "{text}");
    }
}
