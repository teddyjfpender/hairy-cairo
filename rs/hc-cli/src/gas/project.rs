//! Measure every call in the saved tests of one project, and compare it with Foundry's totals.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::rc::Rc;
use std::time::SystemTime;

use anyhow::{Context, Result, bail, ensure};

use super::Verdict;
use super::class::{Class, Unsupported};
use super::digests;
use super::foundry::{self, Bill, Event, REPORT, Report, TRACES, Trace, Usage, trace_file};
use super::prices::Prices;
use super::source::{Chain, NOWHERE, Sources};
use super::walk::{Gas, Kind, Walked, Walker};
use crate::places::profile;
use crate::problem::{Code, Problem};
use crate::process;

/// Which calls to measure.
#[derive(Clone, Debug, Default, clap::Args)]
pub(super) struct Filter {
    /// Only tests whose name contains this text. With `--run`, Foundry runs no others.
    #[arg(long, value_name = "TEXT")]
    pub(super) test: Option<String>,
    /// Only this entry point: `transfer` or `Token.transfer`. Can be given more than once.
    #[arg(long, value_name = "NAME")]
    pub(super) entry: Vec<String>,
    /// Run the tests first with Starknet Foundry, and save the traces and the gas report.
    #[arg(long)]
    pub(super) run: bool,
    /// With `--run`: build the tests with the release profile of Scarb, not with `dev`.
    #[arg(long, requires = "run")]
    pub(super) release: bool,
    /// Keep the columns of source places.
    #[arg(skip)]
    pub(super) exact: bool,
    /// More variables for the run of the tests.
    #[arg(skip)]
    pub(super) env: Vec<(String, OsString)>,
    /// Contracts whose class can be without source places.
    #[arg(skip)]
    pub(super) replaced: Vec<String>,
}

/// `name` is a function, or a contract with a function.
pub(super) fn means(name: &str, contract: &str, function: &str) -> bool {
    name == function
        || name.strip_suffix(function).and_then(|n| n.strip_suffix('.')) == Some(contract)
}

impl Filter {
    pub(super) fn selects(&self, contract: &str, function: &str) -> bool {
        self.entry.is_empty() || self.entry.iter().any(|name| means(name, contract, function))
    }

    /// The first name that no call of the project has.
    pub(super) fn unused(&self, project: &Project) -> Option<&str> {
        let used = |name: &&String| {
            project.names.iter().any(|(contract, function)| means(name, contract, function))
        };
        self.entry.iter().find(|name| !used(name)).map(String::as_str)
    }

    /// A gate for a name that no call has checks nothing.
    pub(super) fn require_used(&self, project: &Project) -> Result<()> {
        let Some(name) = self.unused(project) else { return Ok(()) };
        Err(Problem::new(
            Code::UnknownEntryPoint,
            format!("no saved call has the entry point `{name}`. {}", project.called()),
            "use one of these names, or add a test that calls it",
        )
        .into())
    }
}

/// A call as it was read, before the prices of the protocol are known.
#[derive(Debug)]
struct Raw {
    key: Key,
    class: Option<PathBuf>,
    bill: Bill,
    walked: Result<Walked, String>,
    own: BTreeMap<String, Usage>,
    events: Vec<Event>,
    /// Calls that this one made, with their entry points. A deployment without a constructor has
    /// none.
    inner: Vec<Option<(String, Bill)>>,
}

/// The same call in two versions of a project has the same key.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Key {
    pub(super) test: String,
    pub(super) contract: String,
    pub(super) function: String,
    /// Counts the calls of this function in this test, from 1.
    pub(super) number: usize,
}

impl Key {
    pub(super) fn entry(&self) -> String {
        format!("{}.{}", self.contract, self.function)
    }
}

#[derive(Debug)]
pub(super) struct Call {
    pub(super) key: Key,
    pub(super) class: Option<PathBuf>,
    /// Foundry's total, with the calls that this one made.
    pub(super) total: i64,
    /// Totals of the calls that this one made, by entry point.
    pub(super) callees: BTreeMap<String, i64>,
    /// The gas by lines, or the reason why it is not known. It adds up to `total`.
    pub(super) gas: Result<Gas, String>,
    /// The call ended with a panic. `None` if its way through the program is not known.
    pub(super) failed: Option<bool>,
}

/// A project with all that was read. The prices are chosen later.
#[derive(Debug)]
pub(super) struct Project {
    pub(super) root: PathBuf,
    pub(super) sources: Sources,
    pub(super) classes: BTreeMap<PathBuf, Rc<Class>>,
    raw: Vec<Raw>,
    /// Tables that give the totals of the gas report, newest first.
    pub(super) prices: Vec<Prices>,
    pub(super) tests: usize,
    /// Tests without a trace, with the reason.
    pub(super) untraced: Vec<(String, String)>,
    /// Fuzz tests. Foundry never saves a trace of one, so nothing of them can be compared.
    pub(super) fuzzed: Vec<String>,
    /// Tests that failed. Foundry has no gas for them.
    pub(super) failed: Vec<String>,
    pub(super) warnings: Vec<String>,
    /// Contract and function of every call, also of those that the filter leaves out.
    names: BTreeSet<(String, String)>,
}

/// Classes that were read, or the reason why not.
type Walkers = HashMap<PathBuf, Result<Walker, String>>;

fn reason(error: anyhow::Error) -> Result<String> {
    error.downcast::<Unsupported>().map(|unsupported| unsupported.0)
}

/// `only` is the text that the names of the tests must contain.
fn run_tests(root: &Path, filter: &Filter) -> Result<()> {
    let only = filter.test.as_deref();
    let program = std::env::var_os("SNFORGE").unwrap_or_else(|| "snforge".into());
    let mut command = Command::new(program);
    command
        .current_dir(root)
        .args(["test", "--save-trace-data", "--gas-report", "--tracked-resource", "sierra-gas"])
        .args(only)
        .args(filter.release.then_some("--release"))
        .envs(filter.env.iter().map(|(name, value)| (name, value)));
    let output = process::watched(&mut command).context("cannot run snforge (set SNFORGE)")?;
    let text = String::from_utf8_lossy(&output.stdout);
    // The traces and the report of an earlier run stay as they are.
    if !output.status.success() && !foundry::ran(&text) {
        return Err(foundry::failure(&output).into());
    }
    let (status, last) = (output.status, text.lines().last().unwrap_or("no output"));
    let report =
        Report::parse(&text).with_context(|| format!("snforge ended with {status}: {last}"))?;
    if !report.ended {
        return Err(Problem::new(
            Code::FoundryFailed,
            format!("snforge stopped before all tests ran ({status})"),
            format!("run `snforge test` in {} to see why it stops", root.display()),
        )
        .into());
    }
    if report.tests.is_empty() && report.failed.is_empty() {
        return Err(no_test(only).into());
    }
    let directory = root.join(TRACES);
    if !directory.is_dir() {
        // Foundry saves no trace of a test that fails.
        ensure!(report.tests.is_empty(), "snforge saved no traces ({status}): {last}");
        std::fs::create_dir(&directory)?;
    }
    std::fs::write(directory.join(REPORT), output.stdout).context("saving the gas report")
}

fn no_test(only: Option<&str>) -> Problem {
    let (reason, next) = match only {
        Some(text) => (
            format!("no test has a name with `{text}` in it"),
            "leave out --test, or give a part of a name that `snforge test` prints",
        ),
        None => (
            "the project has no test".to_owned(),
            "add a test that calls the contract, because the gas comes from the tests",
        ),
    };
    Problem::new(Code::UnknownTest, reason, next)
}

/// The step for a package without a whole saved run.
fn run_first(directory: &Path) -> String {
    let directory = process::word(&directory.display().to_string());
    format!(
        "run `hc gas {directory} --run`. It runs the tests with Starknet Foundry and saves the run"
    )
}

/// Why there is no saved gas report.
fn missing(root: &Path, directory: &Path, report: &Path) -> Problem {
    if root.join("Scarb.toml").is_file() {
        let reason = format!("no test run is saved: {} is missing", report.display());
        return Problem::new(Code::MissingTraces, reason, run_first(directory));
    }
    no_package(format!("{} is no Scarb package, because it has no Scarb.toml", root.display()))
}

/// The package or workspace that a class of the traces was built in, if this project is not a part of
/// it. Then the traces came with a copy of another directory. They have its paths, so a report would
/// name its files, and a patch would change them.
fn elsewhere(root: &Path, class: &Path) -> Option<PathBuf> {
    // <package>/target/<profile>/<class>
    let package = class.ancestors().nth(3)?;
    let real = package.canonicalize().unwrap_or_else(|_| package.to_path_buf());
    // A target directory of its own (SCARB_TARGET_DIR) is in no package.
    let built = real.join("Scarb.toml").is_file() || !class.is_file();
    (built && !root.starts_with(&real)).then_some(real)
}

fn no_package(reason: String) -> Problem {
    Problem::new(Code::Usage, reason, "give the directory of the package that has the tests")
}

impl Project {
    pub(super) fn read(directory: &Path, filter: &Filter) -> Result<Self> {
        let root = directory
            .canonicalize()
            .map_err(|error| no_package(format!("opening {}: {error}", directory.display())))?;
        if !root.is_dir() {
            let reason = format!("{} is not a directory", directory.display());
            let next = "give the directory of a Scarb package with its tests";
            return Err(Problem::new(Code::Usage, reason, next).into());
        }
        let start = SystemTime::now();
        if filter.run {
            run_tests(&root, filter)?;
        }
        let traces = root.join(TRACES);
        let path = traces.join(REPORT);
        let text = std::fs::read_to_string(&path).map_err(|_| missing(&root, directory, &path))?;
        let report = Report::parse(&text).with_context(|| format!("reading {}", path.display()))?;
        if !report.ended {
            let reason = format!(
                "{} ends before Foundry's last line, `Tests: ...`. The run was stopped, so some \
                 tests are missing",
                path.display()
            );
            return Err(Problem::new(Code::MissingTraces, reason, run_first(directory)).into());
        }
        let selected =
            |test: &&String| filter.test.as_ref().is_none_or(|text| test.contains(text.as_str()));
        let mut project = Self {
            sources: Sources::new(root.clone()),
            root,
            classes: BTreeMap::new(),
            raw: Vec::new(),
            prices: Prices::all()?,
            tests: 0,
            untraced: Vec::new(),
            fuzzed: Vec::new(),
            failed: report.failed.iter().filter(selected).cloned().collect(),
            warnings: Vec::new(),
            names: BTreeSet::new(),
        };
        project.sources.exact = filter.exact;
        let mut walkers = Walkers::new();
        for test in report.tests.keys().filter(selected) {
            if report.fuzzed.contains(test) {
                project.fuzzed.push(test.clone());
                continue;
            }
            let file = trace_file(&traces, test);
            if !file.is_file() {
                let why = "Foundry saved no trace";
                project.untraced.push((test.clone(), why.into()));
                continue;
            }
            let trace =
                Trace::read(&file).with_context(|| format!("reading {}", file.display()))?;
            project.tests += 1;
            project.add(test, &trace, &report, filter, &mut walkers)?;
        }
        // Fuzz tests alone measure nothing, and that must not look complete.
        if project.tests + project.untraced.len() + project.failed.len() == 0 {
            let why = "Foundry saves no trace of a fuzz test, and there is no other test";
            project.untraced.extend(project.fuzzed.drain(..).map(|test| (test, why.into())));
        }
        if project.tests + project.untraced.len() + project.failed.len() == 0 {
            return Err(no_test(filter.test.as_deref()).into());
        }
        if filter.test.is_none() && report.left_out > 0 {
            project.warnings.push(format!(
                "the saved run has not all tests. A filter left out {} of them",
                report.left_out
            ));
        }
        project.sources.find_attributes();
        project.sources.add_packages().context("looking for source files")?;
        if filter.run {
            digests::save(&project.root, &project.sources, start)?;
        }
        digests::check(&project.root, &project.sources, directory)?;
        // Foundry includes Keccak rounds in gas_consumed. The summary alone
        // cannot discriminate tables with different round prices. Reconcile
        // the statement walk as well, before diff or tune picks a common table.
        if project.prices.len() > 1 && project.raw.iter().any(|r| r.own.contains_key("Keccak")) {
            let tables = std::mem::take(&mut project.prices);
            let mut error = None;
            for table in tables {
                match project.calls(&table) {
                    Ok(_) => project.prices.push(table),
                    Err(e) => {
                        error.get_or_insert(e);
                    }
                }
            }
            if project.prices.is_empty() {
                return Err(error.context("no matching Keccak price table")?);
            }
        }
        Ok(project)
    }

    /// The entry points that the traces have, for a message.
    fn called(&self) -> String {
        const SHOWN: usize = 20;
        let names = self.names.iter().take(SHOWN).map(|(c, f)| format!("{c}.{f}"));
        let mut text = format!("The calls have: {}", names.collect::<Vec<_>>().join(", "));
        if self.names.len() > SHOWN {
            let _ = write!(text, " and {} more", self.names.len() - SHOWN);
        }
        if !self.untraced.is_empty() {
            let _ = write!(text, ". {} tests have no trace", self.untraced.len());
        }
        text
    }

    /// The Scarb profiles that built the classes of the calls.
    pub(super) fn profiles(&self) -> BTreeSet<String> {
        self.raw.iter().filter_map(|raw| profile(raw.class.as_ref()?)).collect()
    }

    fn add(
        &mut self,
        test: &str,
        trace: &Trace,
        report: &Report,
        filter: &Filter,
        walkers: &mut Walkers,
    ) -> Result<()> {
        if trace.is_lost() {
            let why = "Foundry saved a call that failed in place of the test";
            self.untraced.push((test.to_owned(), why.to_owned()));
            self.tests -= 1;
            return Ok(());
        }
        if !trace.is_test() {
            bail!("test {test}: the trace does not begin with the test");
        }
        let calls = trace.calls();
        if let Some(gap) = calls.iter().find_map(|call| call.gap()) {
            self.untraced.push((test.to_owned(), gap.to_owned()));
            self.tests -= 1;
            return Ok(());
        }
        // The table that explains most rows says best what is wrong.
        let mut last: Option<(usize, Result<String>)> = None;
        let mut left = Vec::new();
        for prices in std::mem::take(&mut self.prices) {
            match report.difference(test, trace, &prices) {
                Ok(None) => left.push(prices),
                Ok(Some((rows, why))) => {
                    if last.as_ref().is_none_or(|(most, _)| rows > *most) {
                        last = Some((rows, Ok(why)));
                    }
                }
                // An old table does not know every system call.
                Err(error) => last = last.or(Some((0, Err(error)))),
            }
        }
        self.prices = left;
        if self.prices.is_empty() {
            let difference = last.map_or_else(|| Ok("none".into()), |(_, why)| why)?;
            bail!(
                "the totals differ from the gas report with every known price table. \
                 Run the tests again, or this Foundry version has new prices. First difference: \
                 {difference}"
            );
        }
        let mut numbers: HashMap<(String, String), usize> = HashMap::new();
        for call in calls {
            let (contract, function) = (call.contract(), call.function());
            let number = numbers.entry((contract.clone(), function.clone())).or_default();
            *number += 1;
            self.names.insert((contract.clone(), function.clone()));
            if !filter.selects(&contract, &function) {
                continue;
            }
            let key = Key { test: test.to_owned(), contract, function, number: *number };
            let walked = self
                .walk(call, walkers, filter)
                .with_context(|| format!("test {test}, {}, call {}", key.entry(), key.number))?;
            self.raw.push(Raw {
                key,
                class: call.cairo_execution_info.as_ref().map(|i| i.source_sierra_path.clone()),
                bill: call.bill(),
                walked,
                own: call.own_syscalls().into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
                events: call.events().to_vec(),
                inner: call
                    .inner()
                    .map(|inner| {
                        let entry =
                            |call: &Trace| format!("{}.{}", call.contract(), call.function());
                        inner.map(|call| (entry(call), call.bill()))
                    })
                    .collect(),
            });
        }
        Ok(())
    }

    /// The outer error is a fault. The inner one says what is not supported.
    fn walk(
        &mut self,
        call: &Trace,
        walkers: &mut Walkers,
        filter: &Filter,
    ) -> Result<Result<Walked, String>> {
        if call.ran_nothing() {
            return Ok(Ok(Walked::default()));
        }
        let Some(info) = &call.cairo_execution_info else {
            return Ok(Err("Foundry has no source for this class. It can come from a fork".into()));
        };
        if info.casm_level_info.run_with_call_header
            || info.casm_level_info.program_offset.is_some()
        {
            return Ok(Err("the trace has an unknown layout".into()));
        }
        let path = &info.source_sierra_path;
        if !walkers.contains_key(path) {
            if let Some(other) = elsewhere(&self.root, path) {
                let reason = format!(
                    "the saved traces belong to {}. They came to {} with a copy of the directory",
                    other.display(),
                    self.root.display()
                );
                return Err(Problem::new(Code::StaleTraces, reason, run_first(&self.root)).into());
            }
            let bare = filter.replaced.contains(&call.contract());
            let walker = match Class::read(path, &mut self.sources, bare) {
                Ok(class) => {
                    let class = Rc::new(class);
                    self.classes.insert(path.clone(), Rc::clone(&class));
                    Ok(Walker::new(class))
                }
                Err(error) => Err(reason(error)?),
            };
            walkers.insert(path.clone(), walker);
        }
        let walker = match walkers.get_mut(path) {
            Some(Ok(walker)) => walker,
            Some(Err(reason)) => return Ok(Err(reason.clone())),
            None => bail!("a class was not kept"),
        };
        let Some(entry) = self.classes.get(path).and_then(|class| class.entry(call.selector()))
        else {
            bail!("the class {} has no entry point {}", path.display(), call.selector());
        };
        match walker.walk(entry, &info.casm_level_info.vm_trace, &mut self.sources) {
            Ok(gas) => Ok(Ok(gas)),
            Err(error) => reason(error).map(Err),
        }
    }

    /// All calls, with the prices of `prices`. Stops if a total differs from Foundry's.
    pub(super) fn calls(&self, prices: &Prices) -> Result<Vec<Call>> {
        for class in self.classes.values() {
            for (token, &price) in class.tokens.iter().zip(&class.prices) {
                if prices.builtins.get(token).is_some_and(|&other| other != price) {
                    bail!(
                        "cairo-lang and Starknet {} have different prices for {token}",
                        prices.starknet
                    );
                }
            }
        }
        self.raw.iter().map(|raw| self.price(raw, prices)).collect()
    }

    /// A test that fails is a finding, also if something else is unknown.
    pub(super) fn verdict(&self, calls: &[Call]) -> Verdict {
        if !self.failed.is_empty() {
            Verdict::Finding
        } else if calls.is_empty()
            || !self.untraced.is_empty()
            || calls.iter().any(|call| call.gas.is_err())
        {
            Verdict::Unknown
        } else {
            Verdict::Complete
        }
    }

    /// The contract and the class file of each measured call.
    pub(super) fn used(&self) -> BTreeSet<(&str, &Path)> {
        let calls =
            self.raw.iter().filter_map(|raw| Some((&raw.key.contract, raw.class.as_ref()?)));
        calls.map(|(contract, path)| (contract.as_str(), path.as_path())).collect()
    }

    /// Foundry counts rounds. A Sierra syscall can consume several rounds,
    /// or none, so count the actual invocations separately from the walk.
    pub(super) fn keccak(&self) -> impl Iterator<Item = (&Key, &Walked, i64)> {
        self.raw.iter().filter_map(|raw| {
            let walked = raw.walked.as_ref().ok()?;
            let rounds = raw.own.get("Keccak").map_or(0, |u| u.call_count);
            walked.sites.iter().any(|s| s.name == "Keccak").then_some((&raw.key, walked, rounds))
        })
    }

    /// The walks of the measured calls, in the order of [`Self::calls`].
    pub(super) fn walks(&self) -> impl Iterator<Item = Option<&Walked>> {
        self.raw.iter().map(|raw| raw.walked.as_ref().ok())
    }

    fn price(&self, raw: &Raw, prices: &Prices) -> Result<Call> {
        let total = raw.bill.total(prices)?;
        let gas = match &raw.walked {
            Ok(walked) => {
                let prepaid =
                    raw.class.as_ref().map_or(0, |path| self.classes[path].syscall_prepaid);
                let gas = raw.gas(walked, prepaid, prices)?;
                let sum: i64 = gas.values().sum();
                ensure!(
                    sum == total,
                    "test {}, {}, call {}: the lines add up to {sum} gas, and the trace gives \
                     {total}. No result can be trusted",
                    raw.key.test,
                    raw.key.entry(),
                    raw.key.number
                );
                Ok(gas)
            }
            Err(reason) => Err(reason.clone()),
        };
        let mut callees = BTreeMap::new();
        for (entry, bill) in raw.inner.iter().flatten() {
            *callees.entry(entry.clone()).or_default() += bill.total(prices)?;
        }
        let failed = raw.walked.as_ref().ok().map(|walked| walked.failed);
        Ok(Call { key: raw.key.clone(), class: raw.class.clone(), total, callees, gas, failed })
    }
}

impl Raw {
    /// Add what the protocol charges: system calls, event data and called contracts.
    fn gas(&self, walked: &Walked, prepaid: i64, prices: &Prices) -> Result<Gas> {
        let mut gas = walked.gas.clone();
        let mut by_name: BTreeMap<&str, Vec<(Chain, Kind)>> = BTreeMap::new();
        for site in &walked.sites {
            let price = prices.syscall(site.name)?;
            *gas.entry((site.chain, site.kind)).or_default() += price.base - prepaid;
            by_name.entry(site.name).or_default().push((site.chain, site.kind));
        }
        let none = Vec::new();
        for (name, sites) in &by_name {
            let used = self.own.get(*name).copied().unwrap_or_default();
            if *name == "Keccak" {
                // Foundry counts the rounds of the hash function.
                let round = prices.syscall("KeccakRound")?.base;
                spread(&mut gas, sites, used.call_count, round);
            } else {
                let per_felt = prices.syscall(name)?.per_felt;
                spread(&mut gas, sites, used.linear_factor, per_felt);
            }
        }
        let events = by_name.get("EmitEvent").unwrap_or(&none);
        let amounts = self.events.iter().map(|event| event.gas(prices));
        assign(&mut gas, events, Kind::Events, amounts.collect());
        // The order of the calls needs all kinds of calls together.
        let callers: Vec<(Chain, Kind)> = walked
            .sites
            .iter()
            .filter(|s| matches!(s.name, "CallContract" | "LibraryCall" | "Deploy" | "MetaTxV0"))
            .map(|s| (s.chain, s.kind))
            .collect();
        let amounts = self
            .inner
            .iter()
            .map(|call| call.as_ref().map_or(Ok(0), |(_, bill)| bill.total(prices)))
            .collect::<Result<Vec<_>>>()?;
        assign(&mut gas, &callers, Kind::Calls, amounts);
        gas.retain(|_, amount| *amount != 0);
        Ok(gas)
    }
}

/// Charge `units` that the trace counts only in sum. If the sites are on different lines, the
/// share of each line is not known.
fn spread(gas: &mut Gas, sites: &[(Chain, Kind)], units: i64, price: i64) {
    let Some(&(first, kind)) = sites.first() else { return };
    if units * price == 0 {
        return;
    }
    // Even equal totals do not prove one round per site: an empty
    // Keccak input and a two-block input also give two rounds in two calls.
    let chain = if sites.iter().all(|&(chain, _)| chain == first) { first } else { NOWHERE };
    *gas.entry((chain, kind)).or_default() += units * price;
}

/// Give amounts to sites in order. If their numbers differ, the lines are not known.
fn assign(gas: &mut Gas, sites: &[(Chain, Kind)], kind: Kind, amounts: Vec<i64>) {
    let known = sites.len() == amounts.len();
    for (i, amount) in amounts.into_iter().enumerate() {
        let chain = if known { sites[i].0 } else { NOWHERE };
        *gas.entry((chain, kind)).or_default() += amount;
    }
}

#[test]
fn aggregate_rounds_do_not_identify_the_line() {
    let mut gas = Gas::new();
    let a = (Chain(1), Kind::Hashes);
    let b = (Chain(2), Kind::Hashes);
    spread(&mut gas, &[a, b], 2, 42);
    assert_eq!(gas.get(&(NOWHERE, Kind::Hashes)), Some(&84));
    spread(&mut gas, &[a, a], 3, 42);
    assert_eq!(gas.get(&a), Some(&126));
}
