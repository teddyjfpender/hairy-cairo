//! The report of `hc bound` as JSON, and the text for people, which is made only from the JSON.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use super::super::report::{list, number, place};
use super::super::source::{Chain, Sources};
use super::super::walk::Kind;
use super::super::{Made, Verdict};
use super::caps::{Caps, Path};
use super::count::{self, Cost, Counter, Item, Step};
use super::program::{Entry, Program};
use super::{Options, proof};
use crate::report::Basis;

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
const FORMAT: &str = "hc-bound/v1";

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

/// Items with one name are one parameter, with the highest price of them.
#[derive(Default)]
struct Row {
    unit: &'static str,
    meaning: &'static str,
    each: i64,
    /// Storage writes for each unit.
    writes: i64,
    count: i64,
    gas: i64,
    functions: Vec<usize>,
    /// Repetitions and events inside of each unit, which its price has.
    inner: BTreeMap<Item, i64>,
}

fn rows<'a>(
    program: &Program,
    counter: &Counter<'_>,
    items: impl Iterator<Item = (&'a Item, i64)>,
    open: bool,
) -> Result<BTreeMap<String, Row>> {
    let mut rows: BTreeMap<String, Row> = BTreeMap::new();
    for (&item, count) in items {
        let (name, unit, meaning) = describe(program, item);
        let row = rows.entry(name).or_default();
        let mut each = counter.price(item)?;
        if let Item::Loop(function) = item {
            row.functions.push(function);
            if open && let Some(cost) = counter.each.get(&function) {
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
    Ok(rows)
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
}

impl Job<'_> {
    fn basis(&self) -> &'static str {
        if self.proved { Basis::Proved.word() } else { Basis::Estimated.word() }
    }

    fn value(&self, name: &str) -> Option<i64> {
        self.options.set.iter().rev().find(|(key, _)| key == name).map(|(_, value)| *value)
    }

    fn entry(&mut self, entry: &Entry, cost: &Cost, counter: &Counter<'_>) -> Result<Value> {
        let program = self.program;
        let known = rows(program, counter, cost.items.iter().map(|(k, v)| (k, *v)), false)?;
        let open = rows(program, counter, cost.unknown.iter().map(|item| (item, 0)), true)?;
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
        for (name, row) in &open {
            let value = self.value(name);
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
            let inner = rows(program, counter, row.inner.iter().map(|(k, v)| (k, *v)), false)?;
            let inner: Vec<Value> = inner
                .iter()
                .map(|(name, row)| json!({"name": name, "unit": row.unit, "count": row.count}))
                .collect();
            parameters.push(json!({
                "name": name, "unit": row.unit, "meaning": row.meaning, "gas_each": row.each,
                "value": value, "gas": gas, "includes": inner, "statements": calls(program, &self.caps, row),
            }));
        }
        let mut paths = Vec::new();
        for row in open.values().chain(known.values()) {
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
            .map(|(name, row)| {
                json!({"name": name, "unit": row.unit, "count": row.count, "gas_each": row.each,
                       "gas": row.gas, "statements": calls(program, &self.caps, row)})
            })
            .collect();
        let slot = program.prices.new_slot;
        Ok(json!({
            "entry": entry.name, "kind": entry.kind, "selector": entry.selector,
            "limit": limit, "fixed": fixed,
            "estimated_limit": limit.map(|limit| limit - fixed + feasible),
            "estimated_fixed": feasible,
            "parts": [
                {"what": "entry charge", "gas": program.class.entry_gas, "basis": Basis::Reported.word()},
                {"what": "the program without repetitions of loops", "gas": cap, "basis": self.basis()},
                {"what": "repetitions of loops, events and payloads", "gas": cost.gas, "basis": Basis::Estimated.word()},
            ],
            "counted": items, "parameters": parameters,
            "new_slots": {
                "at_most": writes, "gas_each": slot,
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
            bail!("the class has no entry point {wanted}. It has: {}", names.join(", "));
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
        "estimated_limit": "a lower limit that no proof covers. It leaves out paths that hc bound \
                            finds impossible",
        "reported": "a constant of the named Starknet version",
        "limit": "for a call that returns, with a value or a panic. The gas of the transaction \
                  around it, new storage slots and data gas are not in it",
    })
}

pub(super) fn run(options: &Options) -> Made {
    let program = Program::read(&options.class, super::prices(options.prices.as_deref())?)?;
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
    };
    let rows = costs
        .iter()
        .map(|(entry, cost)| job.entry(entry, cost, &counter))
        .collect::<Result<Vec<_>>>()?;
    for (name, _) in &options.set {
        let used = rows.iter().flat_map(|row| list(row, "parameters")).any(|p| p["name"] == **name);
        ensure!(used, "no parameter has the name {name}");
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
    let mut warnings = Vec::new();
    if !program.has_places() {
        warnings.push(format!(
            "the class has no source places, so this report names functions. Add this to \
             Scarb.toml and build again:\n{}",
            super::super::source::SETTING
        ));
    }
    let report = json!({
        "format": FORMAT, "result": verdict.name(), "basis": basis(),
        "class": {
            "file": options.class.display().to_string(), "sha256": program.digest,
            "compiler": program.class.compiler, "statements": program.class.statements.len(),
        },
        "prices": super::super::report::prices(&program.prices), "max": options.max,
        "proof": proof.report(), "entries": rows, "warnings": warnings,
    });
    Ok((verdict, report))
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

fn entry(row: &Value, limit: usize, out: &mut String) {
    let name = row["entry"].as_str().unwrap_or(word(row, "selector"));
    let _ = writeln!(out, "\n{name}  ({})", word(row, "kind"));
    match row["limit"].as_i64() {
        Some(gas) => {
            let _ = writeln!(out, "  at most {} gas for all inputs", number(gas));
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
        let each = number(int(&item["gas_each"]));
        let (name, unit) = (word(item, "name"), word(item, "unit"));
        if let Some(value) = item["value"].as_i64() {
            let gas = number(int(&item["gas"]));
            let _ = writeln!(out, "    {gas:>13}  set       {name} = {} {unit}", number(value));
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
    }
    let slots = &row["new_slots"];
    if int(&slots["gas_each"]) > 0 && slots["at_most"] != 0 {
        let count = slots["at_most"].as_i64().map_or("an unknown number of".into(), number);
        let _ = writeln!(
            out,
            "  the transaction pays {} gas more for each storage slot that was empty before, for \
             at most {count} slots",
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

pub(super) fn text(report: &Value, limit: usize) -> String {
    let mut out = String::new();
    let proof = &report["proof"];
    let _ = writeln!(
        out,
        "hc bound: {}, prices of Starknet {}",
        word(report, "result"),
        word(&report["prices"], "starknet")
    );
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
    }
    out += "estimated: how often loops run, the lengths of events, the prices of system calls\n";
    for row in list(report, "entries") {
        entry(row, limit, &mut out);
    }
    for warning in list(report, "warnings") {
        let _ = writeln!(out, "warning: {}", warning.as_str().unwrap_or("?"));
    }
    out
}
