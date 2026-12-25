//! What `hc gas` knows about one contract class: prices and code offsets from `hc-oracle`, which
//! asks the official libraries, and source places from the class file.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use serde_json::Value;

use super::source::{Chain, NOWHERE, Place, Sources, Span};
use crate::places::setting;
use crate::{identity, process, scratch::Scratch};

const FORMAT: &str = "hc-meta/class-gas/v1";
/// Annotation that Scarb writes with the setting in [`setting`].
const PLACES: &str = "/sierra_program_debug_info/annotations/github.com~1software-mansion~1cairo-coverage/statements_code_locations";
/// Foundry counts gas only for classes from this version on.
const OLDEST: [u64; 3] = [1, 7, 0];

/// Why a class cannot be measured. The report names the call as unknown.
#[derive(Debug)]
pub(super) struct Unsupported(pub(super) String);

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Unsupported {}

#[derive(Debug, Deserialize)]
struct Facts {
    format: String,
    sierra_version: [u64; 3],
    compiler_version: String,
    sierra_felts: u64,
    casm_felts: u64,
    tokens: Vec<String>,
    prices: Vec<i64>,
    entry_gas: i64,
    syscall_prepaid: i64,
    entries: Vec<Entry>,
    code_end: usize,
    operations: Vec<String>,
    costs: Vec<Vec<Vec<i64>>>,
    statements: Vec<Row>,
    amounts: Vec<(usize, Vec<i64>)>,
    #[serde(default)]
    results: Vec<(usize, u64)>,
    refunds: Vec<(usize, usize, i64)>,
}

#[derive(Debug, Deserialize)]
pub(super) struct Entry {
    #[serde(rename = "type")]
    pub(super) kind: String,
    pub(super) selector: String,
    pub(super) statement: usize,
    /// From the interface of the class.
    #[serde(default)]
    pub(super) name: Option<String>,
}

/// `[pc, operation, cost, callee, targets]`
type Row = (usize, Option<usize>, Option<usize>, Option<usize>, Vec<usize>);

/// How the walk treats an operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Role {
    Return,
    Withdraw,
    Redeposit,
    Call(usize),
    Plain,
}

#[derive(Debug)]
pub(super) struct Statement {
    pub(super) pc: usize,
    pub(super) role: Role,
    /// Index into the operation names.
    operation: usize,
    /// Index into the costs.
    cost: usize,
    pub(super) targets: Vec<usize>,
    pub(super) chain: Chain,
}

#[derive(Debug)]
pub(super) struct Class {
    pub(super) compiler: String,
    /// The class hash, by which a reader finds the class in another report.
    pub(super) hash: Option<String>,
    pub(super) sierra_felts: u64,
    pub(super) casm_felts: u64,
    pub(super) tokens: Vec<String>,
    /// Gas for each token.
    pub(super) prices: Vec<i64>,
    pub(super) entry_gas: i64,
    pub(super) syscall_prepaid: i64,
    pub(super) statements: Vec<Statement>,
    /// First offset after the code.
    pub(super) code_end: usize,
    operations: Vec<String>,
    costs: Vec<Vec<Vec<i64>>>,
    amounts: BTreeMap<usize, Vec<i64>>,
    refunds: BTreeMap<usize, (usize, i64)>,
    entries: BTreeMap<String, usize>,
    /// Statements that make the result of an entry point, and whether it is a panic.
    results: BTreeMap<usize, bool>,
}

impl Class {
    /// `bare` allows a class without source places. Then no gas has a line.
    pub(super) fn read(path: &Path, sources: &mut Sources, bare: bool) -> Result<Self> {
        let bytes = std::fs::read(path)
            .map_err(|e| Unsupported(format!("cannot read class {}: {e}", path.display())))?;
        let class: Value = serde_json::from_slice(&bytes)
            .with_context(|| format!("class {} is not valid JSON", path.display()))?;
        if !bare && !class.pointer(PLACES).is_some_and(Value::is_object) {
            return Err(Unsupported(format!(
                "class {} has no source places. Add this to Scarb.toml and run the tests again:\n{}",
                path.display(),
                setting(path)
            ))
            .into());
        }
        let (mut class, _) = Self::load(path, &class, sources)?;
        class.hash = identity::hash(path, &bytes)?;
        Ok(class)
    }

    /// Read a class that can be without source places, with its list of entry points.
    pub(super) fn load(
        path: &Path,
        class: &Value,
        sources: &mut Sources,
    ) -> Result<(Self, Vec<Entry>)> {
        let mut facts = facts(path)?;
        if facts.sierra_version < OLDEST {
            let [major, minor, last] = facts.sierra_version;
            return Err(Unsupported(format!(
                "class {} has Sierra {major}.{minor}.{last}. Foundry counts gas from Sierra 1.7.0 on",
                path.display()
            ))
            .into());
        }
        let entries = std::mem::take(&mut facts.entries);
        let places = class.pointer(PLACES).and_then(Value::as_object);
        let mut class = Self::build(facts, |statement| {
            let list = places.and_then(|places| places.get(&statement.to_string()));
            list.map_or(NOWHERE, |list| chain(list, sources))
        })?;
        class.entries = entries.iter().map(|e| (e.selector.clone(), e.statement)).collect();
        Ok((class, entries))
    }

    fn build(facts: Facts, mut chain: impl FnMut(usize) -> Chain) -> Result<Self> {
        if facts.format != FORMAT {
            bail!(
                "hc-oracle wrote {} and not {FORMAT}. Build both programs together",
                facts.format
            );
        }
        let width = facts.tokens.len();
        let count = facts.statements.len();
        let mut statements = Vec::with_capacity(count);
        for (i, (pc, operation, cost, callee, targets)) in facts.statements.into_iter().enumerate()
        {
            let role = match (operation.map(|op| facts.operations.get(op)), callee) {
                (None, _) => Role::Return,
                (Some(None), _) => bail!("statement {i} has an unknown operation"),
                (Some(Some(name)), callee) => match (name.as_str(), callee) {
                    ("withdraw_gas" | "withdraw_gas_all", _) => Role::Withdraw,
                    ("redeposit_gas", _) => Role::Redeposit,
                    (_, Some(entry)) => Role::Call(entry),
                    _ => Role::Plain,
                },
            };
            let cost = cost.unwrap_or(0);
            if role != Role::Return {
                let rows =
                    facts.costs.get(cost).with_context(|| format!("statement {i} has no cost"))?;
                if rows.len() != targets.len() || rows.iter().any(|row| row.len() != width) {
                    bail!("statement {i} has a cost of the wrong form");
                }
            }
            let inner = if let Role::Call(entry) = role { Some(entry) } else { None };
            if targets.iter().copied().chain(inner).any(|to| to >= count) {
                bail!("statement {i} leads out of the program");
            }
            statements.push(Statement {
                pc,
                role,
                operation: operation.unwrap_or(0),
                cost,
                targets,
                chain: chain(i),
            });
        }
        if facts.prices.len() != width || facts.amounts.iter().any(|(_, row)| row.len() != width) {
            bail!("hc-oracle wrote an incomplete price list");
        }
        Ok(Self {
            compiler: facts.compiler_version,
            hash: None,
            sierra_felts: facts.sierra_felts,
            casm_felts: facts.casm_felts,
            tokens: facts.tokens,
            prices: facts.prices,
            entry_gas: facts.entry_gas,
            syscall_prepaid: facts.syscall_prepaid,
            statements,
            code_end: facts.code_end,
            operations: facts.operations,
            costs: facts.costs,
            amounts: facts.amounts.into_iter().collect(),
            refunds: facts.refunds.into_iter().map(|(at, pc, gas)| (at, (pc, gas))).collect(),
            entries: facts.entries.into_iter().map(|e| (e.selector, e.statement)).collect(),
            results: facts.results.into_iter().map(|(at, variant)| (at, variant != 0)).collect(),
        })
    }

    /// The first statement of an entry point.
    pub(super) fn entry(&self, selector: &str) -> Option<usize> {
        self.entries.get(selector).copied()
    }

    pub(super) fn operation(&self, statement: usize) -> &str {
        match self.statements[statement].role {
            Role::Return => "return",
            _ => &self.operations[self.statements[statement].operation],
        }
    }

    /// Whether this statement makes a result of an entry point that is a panic.
    pub(super) fn panics(&self, statement: usize) -> Option<bool> {
        self.results.get(&statement).copied()
    }

    /// What a branch costs itself, without a called function and without solved amounts.
    pub(super) fn cost(&self, statement: usize, branch: usize, token: usize) -> i64 {
        self.costs[self.statements[statement].cost][branch][token]
    }

    /// Where the code of a statement ends.
    pub(super) fn end(&self, statement: usize) -> usize {
        self.statements.get(statement + 1).map_or(self.code_end, |next| next.pc)
    }

    /// Branches that must be paid before the next withdrawal. A withdrawal that fails is one.
    pub(super) fn open(&self, statement: usize) -> std::ops::Range<usize> {
        let row = &self.statements[statement];
        if row.role == Role::Withdraw { 1..row.targets.len() } else { 0..row.targets.len() }
    }

    /// The amount that the gas solver chose for this statement.
    pub(super) fn amount(&self, statement: usize, token: usize) -> i64 {
        self.amounts.get(&statement).map_or(0, |row| row[token])
    }

    /// The code offset at which this statement gives gas back, and how much at each pass.
    pub(super) fn refund(&self, statement: usize) -> Option<(usize, i64)> {
        self.refunds.get(&statement).copied()
    }

    /// Tokens that some statement of this class uses.
    pub(super) fn used_tokens(&self) -> Vec<usize> {
        (0..self.tokens.len())
            .filter(|&t| self.costs.iter().flatten().any(|row| row[t] != 0))
            .collect()
    }
}

/// Places of one statement, which the compiler lists from the inside out.
fn chain(list: &Value, sources: &mut Sources) -> Chain {
    let mut places = Vec::new();
    for entry in list.as_array().into_iter().flatten().rev() {
        let line = entry.pointer("/1/start/line").and_then(Value::as_u64);
        let (Some(path), Some(line)) = (entry[0].as_str(), line) else { continue };
        let Some(file) = sources.file(path) else { continue };
        let span = if sources.exact { span(&entry[1]) } else { Span::default() };
        let place = Place { file, line: u32::try_from(line + 1).unwrap_or(u32::MAX), span };
        if !places.contains(&place) {
            places.push(place);
        }
    }
    sources.intern(places)
}

/// A place in the core library for a statement of which no other file has a part. `chain` leaves these out.
pub(super) fn library_place(class: &Value, statement: usize) -> Option<(String, u64)> {
    let list = class.pointer(PLACES)?.get(statement.to_string())?.as_array()?;
    let line = list.last()?.pointer("/1/start/line").and_then(Value::as_u64)? + 1;
    let (_, file) = list.last()?[0].as_str()?.rsplit_once("/core/src/")?;
    Some((format!("core:src/{file}"), line))
}

fn span(location: &Value) -> Span {
    let number = |path: &str| {
        let value = location.pointer(path).and_then(Value::as_u64);
        value.and_then(|value| u32::try_from(value).ok()).unwrap_or(0)
    };
    Span { column: number("/start/col"), end: (number("/end/line") + 1, number("/end/col")) }
}

fn facts(path: &Path) -> Result<Facts> {
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let output = scratch.path("class-gas.json");
    let run = process::output(
        Command::new(crate::oracle()).arg("class-gas").arg(path).arg("-o").arg(&output),
    )
    .context("cannot run hc-oracle (set HC_ORACLE)")?;
    if !run.status.success() {
        let text = String::from_utf8_lossy(&run.stderr);
        let reason = text.trim().trim_start_matches("Error: ").to_owned();
        return Err(Unsupported(format!("class {}: {reason}", path.display())).into());
    }
    serde_json::from_slice(&std::fs::read(output)?).context("reading the output of hc-oracle")
}

#[cfg(test)]
pub(super) mod tests {
    use serde_json::json;

    use super::*;

    /// A program that withdraws gas, chooses between two branches of 100 and 700 gas, and returns.
    pub(in crate::gas) fn two_branches() -> Result<Class> {
        let facts = json!({
            "format": FORMAT, "sierra_version": [1, 9, 0], "compiler_version": "2.22.0",
            "sierra_felts": 9, "casm_felts": 20, "tokens": ["const", "pedersen"],
            "prices": [1, 4050], "entry_gas": 10000, "syscall_prepaid": 10000,
            "entries": [{ "type": "EXTERNAL", "selector": "0x1", "statement": 0 }],
            "code_end": 20,
            "operations": ["withdraw_gas", "is_zero", "cheap", "dear"],
            "costs": [[[500, 0], [300, 0]], [[200, 0], [200, 0]], [[100, 0]], [[700, 1]]],
            "statements": [
                [0, 0, 0, null, [1, 6]],
                [4, 1, 1, null, [2, 4]],
                [6, 2, 2, null, [3]],
                [8, null, null, null, []],
                [9, 3, 3, null, [5]],
                [12, null, null, null, []],
                [13, null, null, null, []]
            ],
            "amounts": [[0, [900, 1]]], "results": [[2, 0], [4, 1]],
            "refunds": [[4, 10, 40]],
        });
        Class::build(serde_json::from_value(facts)?, |i| Chain(u32::try_from(i).unwrap_or(0) + 1))
    }

    #[test]
    fn refuses_a_malformed_program() -> Result<()> {
        assert_eq!(two_branches()?.used_tokens(), [0, 1]);
        let facts = json!({
            "format": FORMAT, "sierra_version": [1, 9, 0], "compiler_version": "2.22.0",
            "sierra_felts": 9, "casm_felts": 20, "tokens": ["const"], "prices": [1],
            "entry_gas": 0, "syscall_prepaid": 0, "entries": [], "code_end": 1,
            "operations": ["x"], "costs": [[[1]]],
            "statements": [[0, 0, 0, null, [7]]], "amounts": [], "refunds": [],
        });
        assert!(Class::build(serde_json::from_value(facts)?, |_| NOWHERE).is_err());
        Ok(())
    }
}
