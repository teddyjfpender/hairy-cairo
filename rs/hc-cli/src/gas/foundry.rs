//! Read what Starknet Foundry saved: the traces of the tests and its gas report.
//!
//! The trace of a call leaves out what its system calls cost, and the report has only totals. So
//! `hc gas` needs both, and Foundry's own total of a call is computed from both.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Output;

use anyhow::{Context, Result, bail};
use serde::Deserialize;

use super::prices::Prices;
use crate::problem::{Code, Problem};

/// Directory that Foundry writes traces to, and the name of the saved report in it.
pub(crate) const TRACES: &str = "snfoundry_trace";
pub(super) const REPORT: &str = "gas-report.txt";

/// Foundry's names for the test itself.
const TEST_CODE: &str = "SNFORGE_TEST_CODE";

#[derive(Debug, Deserialize)]
pub(super) struct Trace {
    pub(super) entry_point: EntryPoint,
    #[serde(rename = "used_execution_resources")]
    pub(super) resources: Resources,
    nested_calls: Vec<Node>,
    pub(super) cairo_execution_info: Option<Execution>,
}

#[derive(Debug, Deserialize)]
enum Node {
    EntryPointCall(Box<Trace>),
    DeployWithoutConstructor,
}

#[derive(Debug, Deserialize)]
pub(super) struct EntryPoint {
    pub(super) class_hash: Option<String>,
    #[serde(rename = "entry_point_selector")]
    selector: String,
    contract_name: Option<String>,
    function_name: Option<String>,
    #[serde(default)]
    events_summary: Option<Vec<Event>>,
}

#[derive(Clone, Copy, Debug, Deserialize)]
pub(super) struct Event {
    keys_len: i64,
    data_len: i64,
}

impl Event {
    pub(super) fn gas(&self, prices: &Prices) -> i64 {
        self.keys_len * prices.event_key_felt + self.data_len * prices.event_data_felt
    }
}

#[derive(Debug, Deserialize)]
pub(super) struct Resources {
    #[serde(rename = "vm_resources")]
    machine: VmResources,
    gas_consumed: Option<i64>,
    /// Contains the system calls of inner calls too.
    syscall_counter: Option<BTreeMap<String, Usage>>,
}

#[derive(Debug, Deserialize)]
struct VmResources {
    n_steps: u64,
}

#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
pub(super) struct Usage {
    pub(super) call_count: i64,
    pub(super) linear_factor: i64,
}

#[derive(Debug, Deserialize)]
pub(super) struct Execution {
    pub(super) source_sierra_path: PathBuf,
    pub(super) casm_level_info: Casm,
}

#[derive(Debug, Deserialize)]
pub(super) struct Casm {
    pub(super) run_with_call_header: bool,
    pub(super) vm_trace: Vec<Step>,
    pub(super) program_offset: Option<usize>,
}

/// One machine step. The other registers are not needed.
#[derive(Debug, Deserialize)]
pub(super) struct Step {
    pub(super) pc: usize,
}

impl Trace {
    pub(super) fn read(path: &Path) -> Result<Self> {
        let file = std::fs::File::open(path)?;
        serde_json::from_reader(std::io::BufReader::new(file))
            .context("this file does not have the form of a Foundry trace")
    }

    /// Inner calls in order. A deployment without a constructor runs nothing.
    pub(super) fn inner(&self) -> impl ExactSizeIterator<Item = Option<&Self>> {
        self.nested_calls.iter().map(|node| match node {
            Node::EntryPointCall(call) => Some(&**call),
            Node::DeployWithoutConstructor => None,
        })
    }

    pub(super) fn contract(&self) -> String {
        match (&self.entry_point.contract_name, &self.entry_point.class_hash) {
            (Some(name), _) => name.clone(),
            (None, Some(hash)) => format!("class {hash}"),
            (None, None) => "mocked call".into(),
        }
    }

    pub(super) fn function(&self) -> String {
        let point = &self.entry_point;
        point.function_name.clone().unwrap_or_else(|| point.selector.clone())
    }

    pub(super) fn selector(&self) -> &str {
        &self.entry_point.selector
    }

    pub(super) fn events(&self) -> &[Event] {
        self.entry_point.events_summary.as_deref().unwrap_or_default()
    }

    pub(super) fn is_mocked(&self) -> bool {
        self.entry_point.class_hash.is_none()
    }

    /// No code ran, so there is nothing to measure. The contract can have no such entry point: then
    /// Foundry has no machine trace and reports 0 gas. Code that runs always uses gas.
    pub(super) fn ran_nothing(&self) -> bool {
        self.cairo_execution_info.is_none()
            && self.nested_calls.is_empty()
            && self.events().is_empty()
            && self.resources.machine.n_steps == 0
            && self.resources.gas_consumed == Some(0)
            && self.resources.syscall_counter.as_ref().is_some_and(BTreeMap::is_empty)
    }

    /// Why Foundry has no complete gas number for this call.
    pub(super) fn gap(&self) -> Option<&'static str> {
        if self.resources.machine.n_steps > 0 {
            return Some("it was measured in Cairo steps. Use --tracked-resource sierra-gas");
        }
        if self.resources.gas_consumed.is_none()
            || self.resources.syscall_counter.is_none()
            || self.entry_point.events_summary.is_none()
        {
            return Some("this trace has no gas data. Use Starknet Foundry 0.53.0 or newer");
        }
        None
    }

    /// The system calls that this call made itself.
    pub(super) fn own_syscalls(&self) -> BTreeMap<&str, Usage> {
        let counted = self.resources.syscall_counter.iter().flatten();
        let mut own: BTreeMap<&str, Usage> =
            counted.map(|(name, usage)| (name.as_str(), *usage)).collect();
        for call in self.inner().flatten() {
            for (name, usage) in call.resources.syscall_counter.iter().flatten() {
                let total = own.entry(name).or_default();
                total.call_count -= usage.call_count;
                total.linear_factor -= usage.linear_factor;
            }
        }
        own.retain(|_, usage| *usage != Usage::default());
        own
    }

    /// What Foundry counted for this call and its inner calls.
    pub(super) fn bill(&self) -> Bill {
        let mut bill = Bill {
            computation: self.resources.gas_consumed.unwrap_or(0),
            syscalls: self.resources.syscall_counter.clone().unwrap_or_default(),
            ..Bill::default()
        };
        self.add_events(&mut bill);
        bill
    }

    fn add_events(&self, bill: &mut Bill) {
        for event in self.events() {
            bill.keys += event.keys_len;
            bill.data += event.data_len;
        }
        self.inner().flatten().for_each(|call| call.add_events(bill));
    }

    /// Every call that the test made, with inner calls after the call that made them.
    pub(super) fn calls(&self) -> Vec<&Self> {
        let mut all = Vec::new();
        for call in self.inner().flatten() {
            // Foundry's report stops at a mocked call too.
            if !call.is_mocked() {
                all.push(call);
                all.extend(call.calls());
            }
        }
        all
    }

    /// A test that ends with a call of an address without a contract has only that call.
    pub(super) fn is_lost(&self) -> bool {
        self.entry_point.contract_name.is_none()
            && self.entry_point.class_hash.is_none()
            && self.cairo_execution_info.is_none()
    }

    pub(super) fn is_test(&self) -> bool {
        self.entry_point.contract_name.as_deref() == Some(TEST_CODE)
    }
}

/// Foundry's numbers of one call. The price of the system calls is not in `computation`.
#[derive(Clone, Debug, Default)]
pub(super) struct Bill {
    computation: i64,
    syscalls: BTreeMap<String, Usage>,
    keys: i64,
    data: i64,
}

impl Bill {
    pub(super) fn total(&self, prices: &Prices) -> Result<i64> {
        let mut total = self.computation
            + self.keys * prices.event_key_felt
            + self.data * prices.event_data_felt;
        for (name, usage) in &self.syscalls {
            let price = prices.syscall(name)?;
            total += price.base * usage.call_count + price.per_felt * usage.linear_factor;
        }
        Ok(total)
    }
}

/// One line of Foundry's table: a function of a contract in one test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Row {
    pub(super) min: i64,
    pub(super) max: i64,
    average: i64,
    deviation: i64,
    pub(super) calls: usize,
}

impl Row {
    /// The same summary of numbers that Foundry prints.
    #[expect(clippy::cast_precision_loss, clippy::cast_possible_truncation)]
    fn of(gas: &[i64]) -> Self {
        let count = gas.len() as f64;
        let mean = gas.iter().map(|&x| x as f64).sum::<f64>() / count;
        let square = gas.iter().map(|&x| (x as f64 - mean).powi(2)).sum::<f64>() / count;
        Self {
            min: gas.iter().copied().min().unwrap_or(0),
            max: gas.iter().copied().max().unwrap_or(0),
            average: mean.round() as i64,
            deviation: square.sqrt().round() as i64,
            calls: gas.len(),
        }
    }

    /// Averages are floating point numbers in both programs, so their last digit can differ.
    fn agrees(&self, other: &Self) -> bool {
        (self.min, self.max, self.calls) == (other.min, other.max, other.calls)
            && (self.average - other.average).abs() <= 1
            && (self.deviation - other.deviation).abs() <= 1
    }
}

/// Foundry's table of one passed test, by contract and function.
pub(super) type Table = BTreeMap<(String, String), Row>;

/// The gas report that `snforge test --gas-report` printed.
#[derive(Debug, Default)]
pub(super) struct Report {
    /// Tests that ran with many inputs. Foundry saves no trace of them and prints a range of gas.
    pub(super) fuzzed: BTreeSet<String>,
    /// The tests that passed.
    pub(super) tests: BTreeMap<String, Table>,
    /// The tests that failed. Foundry prints no gas for them.
    pub(super) failed: BTreeSet<String>,
    /// How many tests a filter left out of the run.
    pub(super) left_out: usize,
    /// All tests ran to their end. A report without its last line comes from a run that was stopped.
    pub(super) ended: bool,
}

/// The number before a word in Foundry's last line, `Tests: 11 passed, 2 failed, 3 filtered out`.
fn counted(line: &str, word: &str) -> usize {
    let part = line.split([',', ':']).map(str::trim).find_map(|part| part.strip_suffix(word));
    part.and_then(|count| count.trim().parse().ok()).unwrap_or(0)
}

pub(super) fn plain(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            for c in chars.by_ref() {
                if c.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// The start of the first error of the compiler.
pub(super) fn first_error(output: &str) -> String {
    let text = plain(output);
    let lines = text.lines().skip_while(|line| !line.trim_start().starts_with("error"));
    let lines: Vec<&str> = lines.take(6).map(str::trim_end).collect();
    lines.join("\n").trim_end().to_owned()
}

/// Why Foundry ran no test: the first error of the compiler, or else its own messages.
pub(super) fn failure(done: &Output) -> Problem {
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    let (output, other) = (text(&done.stdout), text(&done.stderr));
    let error = first_error(&output);
    if !error.is_empty() {
        return Problem::new(
            Code::BuildFailed,
            format!("the project does not build:\n{error}"),
            "correct the source. `snforge test` prints all errors",
        );
    }
    // Foundry prints the cause on the error output, and what it was doing on the other one.
    let mut lines: Vec<String> = Vec::new();
    for line in plain(&(output.clone() + &other)).lines().map(str::trim) {
        // A program that is missing or too old has a line of its own before the error.
        let line = line.trim_start_matches(REFUSED).trim_start();
        let error = line.starts_with("[ERROR]") || line.contains(MINIMUM);
        if error && !lines.iter().any(|other| other == line) {
            lines.push(line.to_owned());
        }
    }
    if lines.is_empty() {
        let last = |text: &str| plain(text).trim().lines().last().map(str::to_owned);
        lines.push(last(&other).or_else(|| last(&output)).unwrap_or_else(|| "no output".into()));
    }
    let lines = lines.join("\n");
    let next = if lines.lines().any(|line| line.starts_with("Scarb ") && line.contains(MINIMUM)) {
        OLD_SCARB
    } else if lines.contains(COMPILER) {
        NEWER
    } else {
        "correct this, and run the command again"
    };
    Problem::new(
        Code::FoundryFailed,
        format!("snforge ran no test ({}):\n{lines}", done.status),
        next,
    )
}

/// Foundry's mark for a requirement that is not met, and its words for an old program.
const REFUSED: char = '\u{274c}';
const MINIMUM: &str = "satisfy minimal";
const OLD_SCARB: &str = "build the project with a Scarb that this Foundry takes. If the project needs its old Scarb, \
    set SNFORGE to the snforge of an older Foundry that takes it";

/// The program that Foundry uses for the machine code of a class.
const COMPILER: &str = "universal-sierra-compiler";
const NEWER: &str = "install the newest universal-sierra-compiler, or set UNIVERSAL_SIERRA_COMPILER to the \
    path of one that knows the Sierra version of your compiler";

/// Did a test run, or did the project not build?
pub(super) fn ran(output: &str) -> bool {
    let start =
        |line: &str| ["[PASS]", "[FAIL]"].iter().any(|word| line.trim_start().starts_with(word));
    plain(output).lines().any(start)
}

impl Report {
    pub(super) fn parse(output: &str) -> Result<Self> {
        let mut report = Self::default();
        let mut test: Option<String> = None;
        let mut contract: Option<String> = None;
        for line in plain(output).lines() {
            let line = line.trim();
            if let Some(rest) = line.strip_prefix("[PASS] ") {
                let name = rest.split_whitespace().next().unwrap_or_default().to_owned();
                if rest[name.len()..].trim_start().starts_with("(runs: ") {
                    report.fuzzed.insert(name.clone());
                }
                report.tests.entry(name.clone()).or_default();
                (test, contract) = (Some(name), None);
            } else if let Some(rest) = line.strip_prefix("[FAIL] ") {
                let name = rest.split_whitespace().next().unwrap_or_default().to_owned();
                report.failed.insert(name);
                (test, contract) = (None, None);
            } else if line.starts_with("Tests: ") {
                report.ended = true;
                report.left_out += counted(line, "filtered out");
                (test, contract) = (None, None);
            } else if line.starts_with("Collected ") && line.contains(" test(s) from ") {
                // The next package of a workspace.
                report.ended = false;
            } else if ["[IGNORE]", "[EXCLUDED]"].iter().any(|start| line.starts_with(start)) {
                (test, contract) = (None, None);
            } else if line.starts_with('╭') {
                contract = None;
            } else if let Some(rest) = line.strip_prefix('|').and_then(|s| s.strip_suffix('|')) {
                let Some(test) = &test else { continue };
                let cells: Vec<&str> = rest.split(['|', '┆']).map(str::trim).collect();
                let Some(name) = &contract else {
                    let title = cells[0];
                    contract = Some(title.strip_suffix(" Contract").unwrap_or(title).to_owned());
                    continue;
                };
                if let Some(hash) = cells[0].strip_prefix("(class hash: ") {
                    contract = Some(format!("class {}", hash.trim_end_matches(')')));
                    continue;
                }
                if cells[0] == "Function Name" || cells[0].starts_with("--") {
                    continue;
                }
                let row = row(&cells).with_context(|| format!("the gas report has: {line}"))?;
                let tests = report.tests.entry(test.clone()).or_default();
                tests.insert((name.clone(), cells[0].to_owned()), row);
            }
        }
        if report.tests.is_empty() && report.failed.is_empty() && !report.ended {
            bail!("the gas report names no test");
        }
        Ok(report)
    }

    /// The first row that does not follow from the trace of `test` with these prices, after the
    /// number of rows that do.
    pub(super) fn difference(
        &self,
        test: &str,
        trace: &Trace,
        prices: &Prices,
    ) -> Result<Option<(usize, String)>> {
        let mut gas: BTreeMap<(String, String), Vec<i64>> = BTreeMap::new();
        for call in trace.calls() {
            let total = call.bill().total(prices)?;
            gas.entry((call.contract(), call.function())).or_default().push(total);
        }
        let table = self.tests.get(test).with_context(|| format!("no report of test {test}"))?;
        for (rows, ((contract, function), amounts)) in gas.iter().enumerate() {
            let ours = Row::of(amounts);
            let found = table.get(&(contract.clone(), function.clone())).or_else(|| {
                let mut rows = table
                    .iter()
                    .filter(|((title, entry), _)| entry == function && shortens(title, contract));
                rows.next().filter(|_| rows.next().is_none()).map(|(_, row)| row)
            });
            match found {
                Some(row) if row.agrees(&ours) => {}
                Some(row) => {
                    return Ok(Some((
                        rows,
                        format!(
                            "test {test}, {contract}.{function}: the trace gives {}..{} gas in {} calls, \
                         and the gas report says {}..{} in {}",
                            ours.min, ours.max, ours.calls, row.min, row.max, row.calls
                        ),
                    )));
                }
                None => {
                    return Ok(Some((
                        rows,
                        format!("test {test}: the gas report has no row for {contract}.{function}"),
                    )));
                }
            }
        }
        if table.len() != gas.len() {
            return Ok(Some((
                gas.len(),
                format!(
                    "test {test}: the gas report has {} functions and the trace has {}",
                    table.len(),
                    gas.len()
                ),
            )));
        }
        Ok(None)
    }
}

/// Does Foundry's title name this class? It writes the hash with all zeros and leaves out the
/// middle: `class 0x04ad…6e4b`.
fn shortens(title: &str, contract: &str) -> bool {
    let parts = title.strip_prefix("class 0x").and_then(|hash| hash.split_once('…'));
    let (Some((first, last)), Some(hash)) = (parts, contract.strip_prefix("class 0x")) else {
        return false;
    };
    let hash = format!("{hash:0>64}");
    hash.starts_with(first) && hash.ends_with(last)
}

fn row(cells: &[&str]) -> Option<Row> {
    let [_, min, max, average, deviation, count] = cells else { return None };
    Some(Row {
        min: min.parse().ok()?,
        max: max.parse().ok()?,
        average: average.parse().ok()?,
        deviation: deviation.parse().ok()?,
        calls: count.parse().ok()?,
    })
}

/// The file that Foundry writes the trace of a test to.
pub(super) fn trace_file(directory: &Path, test: &str) -> PathBuf {
    directory.join(format!("{}.json", test.replace("::", "_")))
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\u{1b}[32m[PASS]\u{1b}[0m a_tests::pays (l1_gas: ~0, l2_gas: ~5)
╭----------------+-----+-----+-----+---------+---------╮
| Multi Contract |     |     |     |         |         |
+=====================================================+
| Function Name  | Min | Max | Avg | Std Dev | # Calls |
|----------------+-----+-----+-----+---------+---------|
| grant          | 10  | 30  | 20  | 10      | 2       |
╰----------------+-----+-----+-----+---------+---------╯

[FAIL] a_tests::breaks
╭----------------+-----+-----+-----+---------+---------╮
| Multi Contract |     |     |     |         |         |
Tests: 1 passed, 1 failed, 0 ignored, 12 filtered out
";

    #[test]
    fn reads_a_report() -> Result<()> {
        let report = Report::parse(TEXT)?;
        let table = &report.tests["a_tests::pays"];
        assert_eq!(report.tests.len(), 1);
        assert_eq!(report.failed, BTreeSet::from(["a_tests::breaks".to_owned()]));
        assert_eq!((report.left_out, report.ended), (12, true));
        assert_eq!(table[&("Multi".into(), "grant".into())], Row::of(&[10, 30]));
        Ok(())
    }

    #[test]
    fn finds_a_class_by_its_short_hash() {
        let class = "class 0x4ad3c1dc8413453db314497945b6903e1c766495a1e60492d44da9c2a986e4b";
        assert!(shortens("class 0x04ad…6e4b", class));
        for title in ["class 0x4ad3…6e4b", "class 0x0767…206a", "Token", "class 0x04ad"] {
            assert!(!shortens(title, class), "{title}");
        }
    }

    #[test]
    fn tells_a_build_error_from_a_test_that_fails() {
        let text = "Compiling a\n\u{1b}[31merror\u{1b}[0m: bad\n --> a\n\n";
        assert_eq!(first_error(text), "error: bad\n --> a");
        assert!(!ran(text) && ran(TEXT) && ran("[FAIL] a::b\n"));
        assert_eq!(first_error(TEXT), "");
    }

    #[test]
    fn a_fuzz_test_says_how_often_it_ran() -> Result<()> {
        let text = "[PASS] a::runs_twice (l1_gas: ~0, l2_gas: ~893330)\n[PASS] a::any (runs: 4, (l1_gas: \
                    {max: ~0, min: ~0}, l2_gas: {max: ~9, min: ~7}))\nTests: 2 passed\n";
        assert_eq!(Report::parse(text)?.fuzzed, BTreeSet::from(["a::any".to_owned()]));
        Ok(())
    }

    #[test]
    fn gives_the_reason_of_foundry_if_no_test_ran() {
        let failure = |stdout: &str, stderr: &str| {
            let (stdout, stderr) = (stdout.into(), stderr.into());
            failure(&Output { status: std::process::ExitStatus::default(), stdout, stderr })
        };
        let build = failure("error: bad\n --> a\n[ERROR] Failed to build\n", "");
        assert_eq!(build.code, Code::BuildFailed);
        let why = "[ERROR] No matching class found for version 1.10.0\n";
        let old = failure(
            "warn: unused\n[ERROR] Command universal-sierra-compiler failed\n",
            &format!("{why}{why}"),
        );
        assert_eq!(old.code, Code::FoundryFailed);
        assert!(old.reason.ends_with(&format!("failed\n{}", why.trim())), "{}", old.reason);
        assert!(old.next.is_some_and(|next| next.contains("UNIVERSAL_SIERRA_COMPILER")));
        let scarb = "Scarb Version 2.11.4 doesn't satisfy minimal 2.13.1";
        let text = format!(
            "Checking requirements\n\n\u{274c} {scarb}\n[ERROR] Requirements not satisfied\n"
        );
        let old = failure(&text, "");
        assert!(old.reason.contains(&format!("\n{scarb}\n[ERROR] Requirements")), "{}", old.reason);
        assert_eq!(old.next.as_deref(), Some(OLD_SCARB));
        let other = failure("Compiling a\n", "thread main panicked\nnote: a backtrace\n");
        assert!(other.reason.contains("note: a backtrace"), "{}", other.reason);
        assert!(failure("", "").reason.contains("no output"));
    }

    #[test]
    fn a_run_that_was_stopped_has_no_last_line() -> Result<()> {
        let (start, _) = TEXT.split_once("Tests: ").context("no last line")?;
        assert!(!Report::parse(start)?.ended);
        // The second package of a workspace did not end.
        let next = format!("{TEXT}Collected 3 test(s) from b package\n[PASS] b::c\n");
        assert!(!Report::parse(&next)?.ended);
        assert!(Report::parse(&(next + "Tests: 1 passed\n"))?.ended);
        Ok(())
    }

    #[test]
    fn refuses_text_without_a_test() {
        assert!(Report::parse("error: no such file").is_err());
        assert!(Report::parse(&TEXT.replace("| 10  |", "| ten |")).is_err());
    }
}
