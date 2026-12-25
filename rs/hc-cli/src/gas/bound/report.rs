//! The report of `hc bound` as JSON, and the text for people, which is made only from the JSON.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

use anyhow::{Context, Result};
use serde_json::{Value, json};

use super::super::diff::signed;
use super::super::project::{Filter, Project};
use super::super::report::{list, number, place};
use super::super::source::{Chain, Sources};
use super::super::walk::Kind;
use super::super::{Made, Verdict};
use super::caps::{Caps, Path};
use super::count::{self, Cost, Counter, Item, Step};
use super::program::{Entry, Program};
use super::{Options, proof};
use crate::fresh;
use crate::problem::{Code, Problem};
use crate::report::Basis;

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
const FORMAT: &str = "hc-bound/v1";

/// Lines that the text names for the callers of one function.
const CALLERS: usize = 4;

/// What an item is called, its unit, and what a value for it means.
fn describe(program: &Program, item: Item) -> (String, &'static str, &'static str) {
    match item {
        Item::Loop(function) => {
            let f = &program.functions[function];
            let line = |&&at: &&usize| {
                program.sources.borrow().shown(program.class.statements[at].chain).is_some()
            };
            let at = f.order.iter().find(line).copied().unwrap_or(f.entry);
            (
                format!("loop@{}", program.place(at)),
                "times",
                "repetitions of this loop, or calls of this function by itself, in the whole \
                 call. A loop over n elements repeats n times",
            )
        }
        Item::Call(at) => (
            format!("call@{}", program.place(at)),
            "gas",
            "gas that the contracts called here use in the whole call",
        ),
        Item::Keys(at) => (
            format!("event-keys@{}", program.place(at)),
            "felts",
            "felts in the keys of all events from here",
        ),
        Item::Data(at) => (
            format!("event-data@{}", program.place(at)),
            "felts",
            "felts in the data of all events from here",
        ),
        Item::Rounds(at) => (
            format!("keccak@{}", program.place(at)),
            "rounds",
            "rounds of Keccak from here. One round takes 17 words of 64 bits",
        ),
        Item::Felts(at) => (
            format!("felts@{}", program.place(at)),
            "felts",
            "felts in the payload or the constructor calldata of all system calls from here",
        ),
    }
}

/// A name for the same item that does not change when lines move.
fn steady(program: &Program, item: Item) -> Option<String> {
    let kind = describe(program, item).0;
    let kind = kind.split('@').next()?.to_owned();
    let place = match item {
        Item::Loop(function) => program.functions[function].steady.clone()?,
        Item::Call(at) | Item::Keys(at) | Item::Data(at) | Item::Rounds(at) | Item::Felts(at) => {
            program.steady(at)?
        }
    };
    Some(format!("{kind}@{place}"))
}

/// How `rows` puts items together.
#[derive(Clone, Copy, PartialEq)]
enum Group {
    /// Items with one name are one parameter, with the highest price of them and of what is inside.
    Parameter,
    /// A row for each name and price, so that the count times the price is the gas.
    Price,
    /// A row for each name, for its count only.
    Count,
}

#[derive(Default)]
struct Row {
    name: String,
    unit: &'static str,
    meaning: &'static str,
    each: i64,
    /// Storage writes for each unit.
    writes: i64,
    count: i64,
    gas: i64,
    functions: Vec<usize>,
    /// Names without a line.
    steady: BTreeSet<String>,
    /// Repetitions and events inside of each unit, which its price has.
    inner: BTreeMap<Item, i64>,
}

fn rows<'a>(
    program: &Program,
    counter: &Counter<'_>,
    items: impl Iterator<Item = (&'a Item, i64)>,
    group: Group,
) -> Result<Vec<Row>> {
    let mut rows: BTreeMap<(String, i64), Row> = BTreeMap::new();
    for (&item, count) in items {
        let (name, unit, meaning) = describe(program, item);
        let mut each = counter.price(item)?;
        let price = if group == Group::Price { each } else { 0 };
        let row = rows.entry((name.clone(), price)).or_default();
        row.name = name;
        row.steady.extend(steady(program, item));
        if let Item::Loop(function) = item {
            row.functions.push(function);
            if group == Group::Parameter
                && let Some(cost) = counter.each.get(&function)
            {
                each = each.saturating_add(cost.gas);
                row.writes = row.writes.max(cost.writes);
                for (&item, &count) in cost.items.iter() {
                    let most = row.inner.entry(item).or_default();
                    *most = count.max(*most);
                }
            }
        }
        (row.unit, row.meaning) = (unit, meaning);
        row.each = row.each.max(each);
        row.count = row.count.saturating_add(count);
        row.gas = row.gas.saturating_add(count.saturating_mul(each));
    }
    Ok(rows.into_values().collect())
}

/// The call statements that a row counts, for tools that read traces.
fn calls(program: &Program, caps: &Caps, row: &Row) -> Vec<usize> {
    let counted = caps.counted(program).into_iter().map(|(at, _)| at);
    counted.filter(|&at| program.callee(at).is_some_and(|f| row.functions.contains(&f))).collect()
}

fn lines(sources: &Sources, path: &[(Chain, Kind, i64)]) -> Vec<Value> {
    let mut order: Vec<(Option<(String, u32)>, Kind)> = Vec::new();
    let mut sums: BTreeMap<(Option<(String, u32)>, Kind), i64> = BTreeMap::new();
    for &(chain, kind, gas) in path {
        let at = sources.shown(chain).map(|at| {
            let place = sources.chain(chain)[at];
            (sources.files[place.file as usize].name.clone(), place.line)
        });
        let key = (at, kind);
        if !sums.contains_key(&key) {
            order.push(key.clone());
        }
        *sums.entry(key).or_default() += gas;
    }
    order
        .into_iter()
        .map(|key| {
            let gas = sums[&key];
            let (at, kind) = key;
            json!({"file": at.as_ref().map(|at| &at.0), "line": at.as_ref().map(|at| at.1),
                   "kind": kind.name(), "gas": gas})
        })
        .collect()
}

struct Job<'a> {
    program: &'a Program,
    caps: Caps,
    options: &'a Options,
    proved: bool,
    ways: HashMap<*const Step, Path>,
    /// Names without a line that belong to more than one parameter.
    shared: BTreeSet<String>,
}

impl Job<'_> {
    fn basis(&self) -> &'static str {
        if self.proved { Basis::Proved.word() } else { Basis::Estimated.word() }
    }

    /// The names without a line that mean only this parameter.
    fn steady(&self, row: &Row) -> Vec<String> {
        row.steady.iter().filter(|name| !self.shared.contains(*name)).cloned().collect()
    }

    fn value(&self, name: &str, others: &[String]) -> Option<i64> {
        let mut set = self.options.set.iter().rev();
        set.find(|(key, _)| key == name || others.contains(key)).map(|(_, value)| *value)
    }

    /// The weakest basis of the parts of a limit. The entry charge and the prices of system calls are
    /// constants, so it is never better than reported.
    fn limit_basis(&self, entry: &Entry) -> Result<&'static str> {
        let function = self.program.by_entry.get(&entry.statement);
        let function = *function.context("an entry point is not a function")?;
        let sure = self.proved && !self.program.counts(function)?;
        Ok(if sure { Basis::Reported } else { Basis::Estimated }.word())
    }

    fn entry(&mut self, entry: &Entry, cost: &Cost, counter: &Counter<'_>) -> Result<Value> {
        let program = self.program;
        let known = rows(program, counter, cost.items.iter().map(|(k, v)| (k, *v)), Group::Price)?;
        let open =
            rows(program, counter, cost.unknown.iter().map(|item| (item, 0)), Group::Parameter)?;
        let cap = self.caps.cap[entry.statement];
        let fixed = program
            .class
            .entry_gas
            .checked_add(cap)
            .and_then(|gas| gas.checked_add(cost.gas))
            .filter(|_| cost.gas < i64::MAX)
            .context("the limit is too large")?;
        let feasible = program.class.entry_gas.saturating_add(cost.total);
        let mut limit = Some(fixed);
        let mut writes = Some(cost.writes);
        let mut parameters = Vec::new();
        for row in &open {
            let name = &row.name;
            let others = self.steady(row);
            let value = self.value(name, &others);
            let gas = value
                .map(|value| value.checked_mul(row.each).context("the value is too large"))
                .transpose()?;
            limit = limit
                .zip(gas)
                .map(|(sum, gas)| sum.checked_add(gas).context("the limit is too large"))
                .transpose()?;
            if row.writes > 0 {
                writes = writes
                    .zip(value)
                    .map(|(sum, value)| sum.saturating_add(value.saturating_mul(row.writes)));
            }
            let inner =
                rows(program, counter, row.inner.iter().map(|(k, v)| (k, *v)), Group::Count)?;
            let inner: Vec<Value> = inner
                .iter()
                .map(|row| json!({"name": row.name, "unit": row.unit, "count": row.count}))
                .collect();
            // A line of the project says enough. A function of a library does not.
            let mut from = BTreeSet::new();
            for &function in row.functions.iter().filter(|_| !is_line(program, name)) {
                from.extend(program.called_from(function));
            }
            let last =
                row.functions.iter().map(|&f| self.caps.cap[program.functions[f].entry]).max();
            parameters.push(json!({
                "name": name, "steady_names": others, "unit": row.unit, "meaning": row.meaning,
                "gas_each": row.each, "last_run": last, "called_from": from,
                "value": value, "gas": gas, "includes": inner, "statements": calls(program, &self.caps, row),
            }));
        }
        let mut paths = Vec::new();
        for row in open.iter().chain(&known) {
            for &function in &row.functions {
                let f = &program.functions[function];
                let path = self.caps.path(program, f.entry, true)?;
                paths.push(json!({
                    "name": describe(program, Item::Loop(function)).0,
                    "gas": self.caps.repeat[&f.group],
                    "lines": lines(&program.sources.borrow(), &path),
                }));
            }
        }
        let path = count::lines(program, cost.way.as_ref(), &mut self.ways)?;
        let on_path: i64 = path.iter().map(|&(_, _, gas)| gas).sum();
        let items: Vec<Value> = known
            .iter()
            .map(|row| {
                json!({"name": row.name, "unit": row.unit, "count": row.count, "gas_each": row.each,
                       "gas": row.gas, "statements": calls(program, &self.caps, row)})
            })
            .collect();
        let slot = program.prices.new_slot;
        Ok(json!({
            "entry": entry.name, "kind": entry.kind, "selector": entry.selector,
            "limit": limit, "limit_basis": self.limit_basis(entry)?, "conditional": parameters.iter().any(|one| !one["value"].is_null()),
            "fixed": fixed,
            "estimated_limit": limit.map(|limit| limit - fixed + feasible),
            "estimated_fixed": feasible,
            "parts": [
                {"what": "entry charge", "gas": program.class.entry_gas, "basis": Basis::Reported.word()},
                {"what": "the program without repetitions of loops", "gas": cap, "basis": self.basis()},
                {"what": "repetitions of loops, events and payloads", "gas": cost.gas, "basis": Basis::Estimated.word()},
            ],
            "counted": items, "parameters": parameters,
            "new_slots": {
                "at_most": writes, "basis": Basis::Estimated.word(), "gas_each": slot,
                "gas": writes.and_then(|writes| writes.checked_mul(slot)),
            },
            "path": lines(&program.sources.borrow(), &path),
            "path_not_run": feasible - on_path,
            "loops": paths,
        }))
    }
}

fn wanted<'a>(program: &'a Program, options: &Options) -> Result<Vec<&'a Entry>> {
    if options.entry.is_empty() {
        return Ok(program.entries.iter().collect());
    }
    let mut out = Vec::new();
    for wanted in &options.entry {
        let hex = wanted.strip_prefix("0x").map(|hex| hex.trim_start_matches('0'));
        let found: Vec<&Entry> = program
            .entries
            .iter()
            .filter(|entry| {
                entry.name.as_deref() == Some(wanted)
                    || hex.is_some_and(|hex| {
                        entry.selector.trim_start_matches("0x").trim_start_matches('0') == hex
                    })
            })
            .collect();
        if found.is_empty() {
            let names: Vec<&str> = program
                .entries
                .iter()
                .map(|entry| entry.name.as_deref().unwrap_or(&entry.selector))
                .collect();
            return Err(Problem::new(
                Code::UnknownEntryPoint,
                format!("the class has no entry point {wanted}. It has: {}", names.join(", ")),
                "use one of these names, or leave out --entry to see all entry points",
            )
            .into());
        }
        out.extend(found);
    }
    Ok(out)
}

fn basis() -> Value {
    json!({
        "proved": "hc-check accepted these numbers: a theorem in Lean says that the Sierra program \
                   takes at most this gas from its counter, under the listed assumptions",
        "estimated": "calculated by hc bound for all inputs, and not proved: how often a counted loop \
                      runs, the lengths of events, and the prices of system calls",
        "estimated_limit": "a limit that can be tighter, and that no proof covers. It leaves out \
                            paths that hc bound finds impossible",
        "reported": "a constant of the named Starknet version",
        "limit": "for a call that returns, with a value or a panic. The gas of the transaction \
                  around it, new storage slots and data gas are not in it. `limit_basis` is the \
                  weakest basis of its parts",
        "new_slots": "estimated: storage writes of this code. Those of called contracts are not \
                      counted",
        "conditional": "the limit holds only for calls that stay within the values given with \
                        --set. Nothing checked them",
    })
}

/// Whether the name of a parameter has a line of a file that the reader wrote or can open.
fn is_line(program: &Program, name: &str) -> bool {
    let place = name.split_once('@').map_or(name, |(_, place)| place);
    let file = place.rsplit_once(':').map_or("", |(file, _)| file);
    program.sources.borrow().find(file).is_some()
}

/// Names without a line that mean several parameters.
fn shared(program: &Program, costs: &[(&Entry, Cost)]) -> BTreeSet<String> {
    let mut names: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for &item in costs.iter().flat_map(|(_, cost)| cost.unknown.iter()) {
        if let Some(name) = steady(program, item) {
            names.entry(name).or_default().insert(describe(program, item).0);
        }
    }
    names.into_iter().filter(|(_, places)| places.len() > 1).map(|(name, _)| name).collect()
}

/// The name of a parameter that stays when lines move, if the report's own name does not.
fn other_name(parameter: &Value) -> Option<&str> {
    let steady = parameter["steady_names"][0].as_str()?;
    (parameter["name"] != steady).then_some(steady)
}

/// Every value of --set needs a parameter, so that a name that went out of use is noticed.
fn require_names(options: &Options, rows: &[Value]) -> Result<()> {
    let parameters = || rows.iter().flat_map(|row| list(row, "parameters"));
    let known = |name: &str| {
        parameters()
            .any(|one| one["name"] == *name || list(one, "steady_names").iter().any(|n| n == name))
    };
    let Some((name, _)) = options.set.iter().find(|(name, _)| !known(name)) else {
        return Ok(());
    };
    let kind = name.split('@').next().unwrap_or_default();
    let mut names: Vec<String> = parameters()
        .map(|one| {
            let other = other_name(one).map(|name| format!(" or {name}")).unwrap_or_default();
            format!("{}{other}", word(one, "name"))
        })
        .collect();
    // The likely ones first.
    names.sort_by_key(|one| (!one.starts_with(kind), one.clone()));
    names.dedup();
    let has = if names.is_empty() {
        "These entry points have no parameters".to_owned()
    } else {
        format!("The parameters are: {}", names.join("; "))
    };
    let next = if names.is_empty() {
        "leave out --set"
    } else {
        "give --set one of these names. A name with a function and without a line stays the same \
         when lines move"
    };
    let reason = format!("no parameter has the name {name}. {has}");
    Err(Problem::new(Code::UnknownParameter, reason, next).into())
}

/// The saved test run of the package fits other prices than the default ones.
fn other_prices(options: &Options, used: &str) -> Option<String> {
    if options.prices.is_some() {
        return None;
    }
    let class = options.class.canonicalize().ok()?;
    let is_package = |path: &&std::path::Path| {
        path.join("Scarb.toml").is_file() && path.join("snfoundry_trace/gas-report.txt").is_file()
    };
    let root = class.ancestors().skip(1).find(is_package)?;
    // Traces that cannot be read are the matter of `hc gas`.
    let project = Project::read(root, &Filter::default()).ok()?;
    let fits: Vec<&str> = project.prices.iter().map(|table| table.starknet.as_str()).collect();
    let first = fits.first().filter(|_| project.tests > 0 && !fits.contains(&used))?;
    Some(format!(
        "these are the prices of Starknet {used}, and the saved test run of this package has those of \
         {}. A measured call can cost more than a limit with other prices. To compare them, use \
         --prices {first}",
        fits.join(", ")
    ))
}

/// The row of the same entry point.
fn find<'a>(rows: &'a [Value], row: &Value) -> Option<&'a Value> {
    rows.iter().find(|other| other["selector"] == row["selector"] && other["kind"] == row["kind"])
}

/// The limits of one class.
struct Limits {
    class: Value,
    prices: Value,
    proof: proof::Proof,
    rows: Vec<Value>,
    warnings: Vec<String>,
}

fn limits(options: &Options, file: &std::path::Path) -> Result<Limits> {
    let source = fresh::Check::new(&options.fresh).file(file)?;
    let program = Program::read(file, super::prices(options.prices.as_deref())?)?;
    let entries = wanted(&program, options)?;
    let caps = Caps::new(&program)?;
    let proof = if options.no_check {
        proof::Proof::Missing("switched off by --no-check".into())
    } else {
        proof::check(&program, &caps)?
    };
    let mut costs = Vec::new();
    let mut counter = Counter::new(&program, &caps, options.runs);
    for entry in entries {
        let function = program.by_entry.get(&entry.statement);
        let function = *function.context("an entry point is not a function")?;
        costs.push((entry, counter.entry(function)?));
    }
    let proved = proof.accepted();
    let mut job = Job {
        program: &program,
        caps: Caps::new(&program)?,
        options,
        proved,
        ways: HashMap::new(),
        shared: shared(&program, &costs),
    };
    let rows = costs
        .iter()
        .map(|(entry, cost)| job.entry(entry, cost, &counter))
        .collect::<Result<Vec<_>>>()?;
    let mut warnings = Vec::new();
    warnings.extend(fresh::unproved(&file.display().to_string(), &source));
    warnings.extend(other_prices(options, &program.prices.starknet));
    if !program.has_places() && options.compare.is_none() {
        warnings.push(format!(
            "the class has no source places, so this report names functions. Add this to \
             Scarb.toml and build again:\n{}",
            crate::places::setting(file)
        ));
    }
    let loops = || rows.iter().flat_map(|row| list(row, "parameters"));
    if !program.has_names() && loops().any(|one| one["unit"] == "times") {
        let profile = crate::places::profile(file).unwrap_or_else(|| "dev".into());
        warnings.push(format!(
            "the class has no names of functions, so a loop can only have a line. For names that stay when lines \
             move, add this to Scarb.toml and build again. It changes only debug data:\n\
             [profile.{profile}.cairo]\nsierra-replace-ids = true"
        ));
    }
    let class = json!({
        "file": file.display().to_string(), "sha256": program.digest,
        "class_hash": program.class.hash,
        "compiler": program.class.compiler, "statements": program.class.statements.len(),
        "source_check": source,
    });
    let prices = super::super::report::prices(&program.prices);
    Ok(Limits { class, prices, proof, rows, warnings })
}

/// The gas for each unit of the loops, events and payloads without a known number, in both classes. A
/// steady name connects them, because an edit moves the lines.
fn repetitions(old: &Value, new: &Value) -> Vec<Value> {
    let name = |one: &Value| other_name(one).unwrap_or(word(one, "name")).to_owned();
    let mut rows: BTreeMap<String, [Option<&Value>; 2]> = BTreeMap::new();
    for (side, row) in [old, new].into_iter().enumerate() {
        // The gas of a called contract has no price of its own.
        for one in list(row, "parameters").iter().filter(|one| one["unit"] != "gas") {
            rows.entry(name(one)).or_default()[side] = Some(one);
        }
    }
    let row = |(name, sides): (String, [Option<&Value>; 2])| {
        let each = sides.map(|one| one.and_then(|one| one["gas_each"].as_i64()));
        let change = each[0].zip(each[1]).map(|(old, new)| new - old);
        let unit = sides.iter().flatten().next().map(|one| one["unit"].clone());
        json!({"name": name, "unit": unit, "old": each[0], "new": each[1], "change": change})
    };
    rows.into_iter().map(row).collect()
}

/// The limits of the same entry points in another class. With `all`, also those that only the other
/// class has.
fn with_old(old: &Limits, new: &[Value], all: bool) -> Value {
    let parameters = |row: &Value| {
        let each = |one: &Value| {
            json!({"name": one["name"], "steady_names": one["steady_names"],
                                        "unit": one["unit"], "gas_each": one["gas_each"]})
        };
        list(row, "parameters").iter().map(each).collect::<Vec<_>>()
    };
    let row = |old: Option<&Value>, new: Option<&Value>| {
        let name = new.or(old).unwrap_or(&Value::Null);
        let change = old.zip(new).map(|(old, new)| int(&new["fixed"]) - int(&old["fixed"]));
        json!({
            "entry": name["entry"], "selector": name["selector"], "kind": name["kind"],
            "old": old.map(|old| &old["fixed"]), "new": new.map(|new| &new["fixed"]), "change": change,
            "old_parameters": old.map(parameters), "new_parameters": new.map(parameters),
            "repetitions": old.zip(new).map(|(old, new)| repetitions(old, new)),
        })
    };
    let gone = old.rows.iter().filter(|row| all && find(new, row).is_none());
    let entries: Vec<Value> = new
        .iter()
        .map(|new| row(find(&old.rows, new), Some(new)))
        .chain(gone.map(|old| row(Some(old), None)))
        .collect();
    json!({
        "class": old.class, "proof": old.proof.report(), "entries": entries,
        "basis": "compared: two upper limits, each without the parameters. The gas of a call can \
                  change by another amount",
    })
}

pub(super) fn run(options: &Options) -> Made {
    let Limits { class, prices, proof, rows, mut warnings } = limits(options, &options.class)?;
    require_names(options, &rows)?;
    let old = options.compare.as_ref().map(|old| {
        // The other class can lack an entry point, so all of them are read.
        let options = Options { entry: Vec::new(), ..options.clone() };
        limits(&options, old).with_context(|| format!("reading {}", old.display()))
    });
    let old = old.transpose()?;
    for warning in old.iter().flat_map(|old| &old.warnings) {
        if !warnings.contains(warning) {
            warnings.push(warning.clone());
        }
    }
    let limits: Vec<Option<i64>> = rows.iter().map(|row| row["limit"].as_i64()).collect();
    let above = options.max.is_some_and(|max| {
        rows.iter().any(|row| row["fixed"].as_i64() > Some(max))
            || limits.iter().any(|&limit| limit > Some(max))
    });
    let verdict = if above {
        Verdict::Finding
    } else if limits.iter().any(Option::is_none) {
        Verdict::Unknown
    } else {
        Verdict::Complete
    };
    let conditional = rows.iter().any(|row| row["conditional"] == true);
    let next = match (&old, verdict) {
        (Some(_), Verdict::Complete | Verdict::Unknown) => Some(
            "measure your own calls with `hc gas diff DIR --run --replace CONTRACT=FILE`, because a limit is not the gas of a call"
                .into(),
        ),
        _ => next(verdict, conditional, &rows),
    };
    let report = json!({
        "format": FORMAT, "result": verdict.name(), "basis": basis(),
        "next": next, "conditional": conditional,
        "class": class, "prices": prices, "max": options.max,
        "proof": proof.report(), "compared": old.map(|old| with_old(&old, &rows, options.entry.is_empty())),
        "entries": rows, "warnings": warnings,
    });
    Ok((verdict, report))
}

/// The names of the parameters with or without a value, for a message.
fn names(rows: &[Value], set: bool) -> String {
    let mut names = Vec::new();
    for each in rows.iter().flat_map(|row| list(row, "parameters")) {
        let name = each["steady_names"][0].as_str().unwrap_or(word(each, "name"));
        if each["value"].is_null() != set && !names.contains(&name) {
            names.push(name);
        }
    }
    names.join(", ")
}

/// What to do with the report, or nothing if there is a limit for all inputs.
fn next(verdict: Verdict, conditional: bool, rows: &[Value]) -> Option<String> {
    match verdict {
        Verdict::Finding => Some(
            "make the lines in `path` cheaper, for example with `hc advise`, or accept the limit \
             with a higher --max"
                .into(),
        ),
        Verdict::Unknown => Some(format!(
            "add --set 'NAME=VALUE' for each of these, with the most that you know to be possible, for \
             example because the contract checks it: {}",
            names(rows, false)
        )),
        Verdict::Complete if conditional => Some(format!(
            "make sure that no call goes above the values of --set, because nothing checked them: \
             {}",
            names(rows, true)
        )),
        Verdict::Complete => None,
    }
}

fn int(value: &Value) -> i64 {
    value.as_i64().unwrap_or(0)
}

fn word<'a>(value: &'a Value, key: &str) -> &'a str {
    value[key].as_str().unwrap_or("?")
}

fn path(title: &str, rows: &[Value], limit: usize, out: &mut String) {
    let _ = writeln!(out, "  {title}");
    let mut most: Vec<&Value> = rows.iter().collect();
    most.sort_by_key(|row| -int(&row["gas"]));
    most.truncate(limit);
    // The lines with the most gas, in the order of the path.
    let shown = rows.iter().filter(|row| most.iter().any(|top| std::ptr::eq(*top, *row)));
    for row in shown {
        let _ = writeln!(
            out,
            "    {:>13}  {}  ({})",
            number(int(&row["gas"])),
            place(row),
            word(row, "kind")
        );
    }
    if rows.len() > limit {
        let rest: i64 = rows.iter().map(|row| int(&row["gas"])).sum::<i64>()
            - most.iter().map(|row| int(&row["gas"])).sum::<i64>();
        let count = rows.len() - limit;
        let _ = writeln!(out, "    {:>13}  {count} more lines (--lines, --json)", number(rest));
    }
}

/// How far the headline of an entry point is proved.
fn strength(row: &Value) -> &'static str {
    if row["limit_basis"] == Basis::Reported.word() {
        "(proved, if the prices are right)"
    } else {
        "(estimated)"
    }
}

/// Something that the limit depends on, with its value or what it means.
fn parameter(item: &Value, out: &mut String) {
    let each = number(int(&item["gas_each"]));
    let steady = other_name(item);
    let (name, unit) = (word(item, "name"), word(item, "unit"));
    if let Some(value) = item["value"].as_i64() {
        let gas = number(int(&item["gas"]));
        let _ = writeln!(out, "    {gas:>13}  set       {name} = {} {unit} at most", number(value));
    } else if unit == "gas" {
        let _ = writeln!(out, "    {:>13}  unknown   {name}: {}", "?", word(item, "meaning"));
    } else {
        let meaning = word(item, "meaning");
        let _ = writeln!(
            out,
            "    {:>13}  unknown   {name}: {each} gas for each of the {meaning}",
            "?"
        );
    }
    if let (Some(name), true) = (steady, item["value"].is_null()) {
        let _ = writeln!(out, "{:>28}or {name}, which stays when lines move", "");
    }
    let from: Vec<&str> = list(item, "called_from").iter().filter_map(Value::as_str).collect();
    if !from.is_empty() && item["value"].is_null() {
        let more = match from.len().saturating_sub(CALLERS) {
            0 => String::new(),
            more => format!(" and {more} more (--json)"),
        };
        let shown = from[..from.len().min(CALLERS)].join(", ");
        let _ = writeln!(out, "{:>28}called from {shown}{more}", "");
    }
    if let Some(gas) = item["last_run"].as_i64() {
        let _ = writeln!(
            out,
            "{:>28}besides these, the part above has one run without a repetition, {} gas at \
                 most. It can go through the loop and end with a panic",
            "",
            number(gas)
        );
    }
}

fn entry(row: &Value, limit: usize, out: &mut String) {
    let name = row["entry"].as_str().unwrap_or(word(row, "selector"));
    let _ = writeln!(out, "\n{name}  ({})", word(row, "kind"));
    match row["limit"].as_i64() {
        Some(gas) if row["conditional"] == true => {
            let _ = writeln!(
                out,
                "  at most {} gas {}, but only for calls that stay within the values set below. \
                 Nothing checked them",
                number(gas),
                strength(row)
            );
        }
        Some(gas) => {
            let _ = writeln!(
                out,
                "  at most {} gas for all inputs, if the call returns {}",
                number(gas),
                strength(row)
            );
        }
        None => {
            let _ = writeln!(
                out,
                "  no limit yet: {} gas and the parameters below that have no value",
                number(int(&row["fixed"]))
            );
        }
    }
    for part in list(row, "parts").iter().filter(|part| int(&part["gas"]) != 0) {
        let gas = number(int(&part["gas"]));
        let _ = writeln!(out, "    {gas:>13}  {:<9} {}", word(part, "basis"), word(part, "what"));
    }
    for item in list(row, "counted") {
        let _ = writeln!(
            out,
            "      {:>11}  of that: {}, {} {} of {} gas",
            number(int(&item["gas"])),
            word(item, "name"),
            number(int(&item["count"])),
            word(item, "unit"),
            number(int(&item["gas_each"]))
        );
    }
    for item in list(row, "parameters") {
        parameter(item, out);
    }
    let slots = &row["new_slots"];
    if int(&slots["gas_each"]) > 0 && slots["at_most"] != 0 {
        let count = slots["at_most"].as_i64().map_or("an unknown number of".into(), number);
        let _ = writeln!(
            out,
            "  the transaction pays {} gas more for each storage slot that was empty before. This \
             code writes at most {count} slots (estimated, without called contracts)",
            number(int(&slots["gas_each"])),
        );
    }
    let gas = number(int(&row["estimated_fixed"]));
    path(
        &format!("the dearest path that was found, {gas} gas (estimated):"),
        list(row, "path"),
        limit,
        out,
    );
    if int(&row["path_not_run"]) > 0 {
        let gas = number(int(&row["path_not_run"]));
        let _ = writeln!(out, "    {gas:>13}  paid for other paths");
    }
    for item in list(row, "loops") {
        let gas = number(int(&item["gas"]));
        let title = format!("one repetition of {}, {gas} gas:", word(item, "name"));
        path(&title, list(item, "lines"), limit, out);
    }
}

/// One line for each entry point, for `--compare`.
fn compared(report: &Value, out: &mut String) {
    let old = &report["compared"];
    if old["proof"]["status"] != report["proof"]["status"] {
        let _ = writeln!(out, "the other class: {}", word(&old["proof"], "status"));
    }
    let _ = writeln!(
        out,
        "\ncompared: the limits of {} (new) with those of {} (old)\n  {:>13} {:>13} {:>12}  entry point",
        word(&report["class"], "file"),
        word(&old["class"], "file"),
        "old",
        "new",
        "change"
    );
    for row in list(old, "entries") {
        let gas = |key: &str| row[key].as_i64().map_or("-".into(), number);
        let change = row["change"].as_i64().map_or("-".into(), signed);
        let only = match (row["old"].is_null(), row["new"].is_null()) {
            (true, _) => ", only in the new class",
            (_, true) => ", only in the old class",
            _ => "",
        };
        let side = if row["new"].is_null() { "old_parameters" } else { "new_parameters" };
        let open = match list(row, side).len() {
            0 => String::new(),
            1 => ", and 1 parameter".into(),
            count => format!(", and {count} parameters"),
        };
        let name = row["entry"].as_str().unwrap_or(word(row, "selector"));
        let _ = writeln!(
            out,
            "  {:>13} {:>13} {change:>12}  {name}{only}{open}",
            gas("old"),
            gas("new")
        );
        for one in list(row, "repetitions") {
            let gas = |key: &str| one[key].as_i64().map_or("-".into(), number);
            let _ = writeln!(
                out,
                "  {:>13} {:>13} {:>12}    each of the {} of {}",
                gas("old"),
                gas("new"),
                one["change"].as_i64().map_or("-".into(), signed),
                if one["unit"] == "times" { "repetitions" } else { word(one, "unit") },
                word(one, "name")
            );
        }
    }
    out.push_str(
        "Each limit is for all inputs, without what the parameters add. A limit does not say how the\n\
         gas of one call changes. Without --compare, the report has the parts and the paths\n",
    );
}

pub(super) fn text(report: &Value, limit: usize) -> String {
    let mut out = String::new();
    let proof = &report["proof"];
    let _ = writeln!(
        out,
        "hc bound: {}{}, prices of Starknet {}",
        word(report, "result"),
        if report["conditional"] == true { ", under the values of --set" } else { "" },
        word(&report["prices"], "starknet")
    );
    let hash = report["class"]["class_hash"].as_str().unwrap_or("not known without an ABI");
    let _ = writeln!(out, "class hash {hash}");
    if proof["status"] == "proved" {
        let _ = writeln!(
            out,
            "proved: what the program takes from the gas counter ({})",
            word(proof, "theorem")
        );
        for assumption in list(proof, "assumptions") {
            let _ = writeln!(out, "  assumed: {}", assumption.as_str().unwrap_or("?"));
        }
    } else {
        let _ = writeln!(out, "nothing is proved: {}", word(proof, "reason"));
        if let Some(function) = proof["refused_at"]["function"].as_str() {
            let entries = list(&proof["refused_at"], "entries");
            let entries: Vec<_> = entries.iter().filter_map(Value::as_str).collect();
            let _ = writeln!(
                out,
                "  the statement is in {function} ({}), which {} can call. The check is about the whole \
                 class,\n  so this function takes the proof from every entry point",
                word(&proof["refused_at"], "place"),
                if entries.is_empty() { "no entry point".to_owned() } else { entries.join(", ") }
            );
        }
    }
    out += "estimated: how often loops run, the lengths of events, the prices of system calls\n";
    if report["compared"].is_null() {
        for row in list(report, "entries") {
            entry(row, limit, &mut out);
        }
    } else {
        compared(report, &mut out);
    }
    for warning in list(report, "warnings") {
        let _ = writeln!(out, "warning: {}", warning.as_str().unwrap_or("?"));
    }
    out
}
