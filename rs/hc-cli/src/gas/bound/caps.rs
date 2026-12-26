//! The most that the gas counter can fall from each statement to the return of its function.
//!
//! `hc-check gas-limit` checks exactly these numbers. A loop is a function that calls itself. Its
//! limit is that of a run without a repetition, and each repetition adds a price.

use std::collections::BTreeMap;
use std::rc::Rc;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::super::class::Role;
use super::super::source::Chain;
use super::super::walk::Kind;
use super::program::Program;

/// Gas on the lines of a path, in the order in which the path reaches them.
pub(super) type Path = Rc<Vec<(Chain, Kind, i64)>>;

/// Collects a [`Path`].
#[derive(Default)]
pub(super) struct Lines {
    rows: Vec<(Chain, Kind, i64)>,
    seen: BTreeMap<(Chain, Kind), usize>,
}

impl Lines {
    pub(super) fn add(&mut self, chain: Chain, kind: Kind, gas: i64) {
        if gas != 0 {
            let at = *self.seen.entry((chain, kind)).or_insert_with(|| {
                self.rows.push((chain, kind, 0));
                self.rows.len() - 1
            });
            self.rows[at].2 += gas;
        }
    }

    /// Add the lines of a function that was called at `outer`.
    pub(super) fn call(&mut self, program: &Program, outer: Chain, inner: &Path) {
        for &(chain, kind, gas) in inner.iter() {
            let joined = program.sources.borrow_mut().join(outer, chain);
            self.add(joined, kind, gas);
        }
    }

    pub(super) fn path(self) -> Path {
        Rc::new(self.rows)
    }
}

/// The most gas on a way, and the branch that it takes.
type Way = Option<(i64, usize)>;

pub(super) struct Caps {
    /// By statement.
    pub(super) cap: Vec<i64>,
    /// How much the first branch of a statement lowers the counter at most, and any other branch.
    falls: Vec<[i64; 2]>,
    /// What a repetition adds, by the group of the function.
    pub(super) repeat: BTreeMap<usize, i64>,
    /// The way that needs the most gas and calls no function of the same group. The limit of a
    /// function is that of this way.
    straight: Vec<Way>,
    /// The way that needs the most gas and calls a function of the same group at least once.
    again: Vec<Way>,
    paths: BTreeMap<(usize, bool), Path>,
}

/// How much the branches of a statement lower the counter at most.
fn falls(program: &Program, statement: usize) -> Result<[i64; 2]> {
    let class = &program.class;
    let amount = || -> Result<i64> {
        (0..class.tokens.len()).try_fold(0_i64, |sum, token| {
            let gas = class.amount(statement, token).checked_mul(class.prices[token]);
            gas.and_then(|gas| sum.checked_add(gas)).context("a gas amount is too large")
        })
    };
    Ok(match class.statements[statement].role {
        Role::Withdraw => [amount()?, 0],
        Role::Redeposit => [-amount()?; 2],
        Role::Return => [0; 2],
        _ => [protocol(program, statement)?; 2],
    })
}

/// The listed price of a system call, without the part that the compiler prepays.
fn protocol(program: &Program, statement: usize) -> Result<i64> {
    let price = program.syscall(statement)?;
    Ok(price.map_or(0, |(_, price)| (price.base - program.class.syscall_prepaid).max(0)))
}

/// What a branch costs, with the listed price of a system call.
pub(super) fn own(program: &Program, at: usize, branch: usize) -> Result<i64> {
    let class = &program.class;
    let tokens = 0..class.tokens.len();
    let own: i64 = tokens.map(|t| class.cost(at, branch, t) * class.prices[t]).sum();
    Ok(own + protocol(program, at)?)
}

fn sum(values: &[i64]) -> Result<i64> {
    let sum = values.iter().try_fold(0_i64, |sum, &value| sum.checked_add(value));
    sum.context("the limit is too large")
}

/// The better of two ways.
fn best(old: Way, gas: Option<i64>, branch: usize) -> Way {
    match (old, gas) {
        (Some((most, _)), Some(gas)) if gas <= most => old,
        (_, Some(gas)) => Some((gas, branch)),
        (_, None) => old,
    }
}

impl Caps {
    pub(super) fn new(program: &Program) -> Result<Self> {
        let count = program.class.statements.len();
        let falls = (0..count).map(|at| falls(program, at)).collect::<Result<_>>()?;
        let mut caps = Self {
            falls,
            cap: vec![0; count],
            repeat: BTreeMap::new(),
            straight: vec![None; count],
            again: vec![None; count],
            paths: BTreeMap::new(),
        };
        // The groups are in the order in which Tarjan's algorithm closes them, callees first.
        let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (index, f) in program.functions.iter().enumerate() {
            groups.entry(f.group).or_default().push(index);
        }
        for (group, members) in groups {
            caps.group(program, group, &members)?;
        }
        Ok(caps)
    }

    fn group(&mut self, program: &Program, group: usize, members: &[usize]) -> Result<()> {
        let targets = |at: usize| program.class.statements[at].targets.iter().enumerate();
        for &index in members {
            for &at in program.functions[index].order.iter().rev() {
                let inner = match program.callee(at) {
                    Some(callee) if program.functions[callee].group == group => continue,
                    Some(callee) => self.cap[program.functions[callee].entry],
                    None => 0,
                };
                let mut way = None;
                for (branch, &target) in targets(at) {
                    let rest = self.after(program, target);
                    let fall = self.fall(at, branch);
                    let gas = rest.map(|rest| sum(&[fall, inner, rest])).transpose()?;
                    way = best(way, gas, branch);
                }
                self.straight[at] = way;
            }
        }
        // A function without such a way cannot return, and any number will do.
        for &index in members {
            let entry = program.functions[index].entry;
            self.cap[entry] = self.after(program, entry).unwrap_or(0);
        }
        let mut repeat = 0;
        for &index in members {
            let f = &program.functions[index];
            for &at in f.order.iter().rev() {
                let callee = program.callee(at);
                let inner = callee.map_or(0, |callee| self.cap[program.functions[callee].entry]);
                let same = callee.is_some_and(|callee| program.functions[callee].group == group);
                let mut way = None;
                for (branch, &target) in targets(at) {
                    let again = self.again[target].map(|(gas, _)| gas);
                    let rest = if same { again.max(self.after(program, target)) } else { again };
                    let fall = self.fall(at, branch);
                    let gas = rest.map(|rest| sum(&[fall, inner, rest])).transpose()?;
                    way = best(way, gas, branch);
                }
                self.again[at] = way;
            }
            if let Some((gas, _)) = self.again[f.entry] {
                repeat = repeat.max(gas - self.cap[f.entry]);
            }
        }
        self.repeat.insert(group, repeat);
        for &index in members {
            let f = &program.functions[index];
            for &at in f.order.iter().rev().filter(|&&at| at != f.entry) {
                let callee = program.callee(at);
                let mut inner =
                    callee.map_or(0, |callee| self.cap[program.functions[callee].entry]);
                if callee.is_some_and(|callee| program.functions[callee].group == group) {
                    inner -= repeat;
                }
                let mut most: Option<i64> = None;
                for (branch, &target) in targets(at) {
                    most = most.max(Some(sum(&[self.fall(at, branch), inner, self.cap[target]])?));
                }
                self.cap[at] = most.unwrap_or(0);
            }
        }
        Ok(())
    }

    /// How much a branch lowers the counter at most.
    pub(super) fn fall(&self, at: usize, branch: usize) -> i64 {
        self.falls[at][branch.min(1)]
    }

    /// The most gas from a statement on without a repetition.
    fn after(&self, program: &Program, at: usize) -> Option<i64> {
        if program.class.statements[at].role == Role::Return {
            return Some(0);
        }
        self.straight[at].map(|(gas, _)| gas)
    }

    /// The gas on the lines of the path that needs the most, with the functions that it calls.
    /// With `again`, it is the path of a repetition.
    pub(super) fn path(&mut self, program: &Program, entry: usize, again: bool) -> Result<Path> {
        if let Some(path) = self.paths.get(&(entry, again)) {
            return Ok(Rc::clone(path));
        }
        let class = &program.class;
        let mut lines = Lines::default();
        let group = program.by_entry.get(&entry).map(|&index| program.functions[index].group);
        let (mut at, mut looking) = (entry, again);
        while let Some((_, branch)) = if looking { self.again[at] } else { self.straight[at] } {
            let row = &class.statements[at];
            let kind = Kind::of(class.operation(at));
            lines.add(row.chain, kind, own(program, at, branch)?);
            let target = row.targets[branch];
            if let Some(callee) = program.callee(at) {
                if Some(program.functions[callee].group) == group {
                    looking = self.again[target].map(|way| way.0) > self.after(program, target);
                } else {
                    let inner = self.path(program, program.functions[callee].entry, false)?;
                    lines.call(program, row.chain, &inner);
                }
            }
            at = target;
        }
        let path = lines.path();
        self.paths.insert((entry, again), Rc::clone(&path));
        Ok(path)
    }

    /// The calls that a repetition of a function makes, with their price.
    pub(super) fn counted(&self, program: &Program) -> Vec<(usize, i64)> {
        let mut out = Vec::new();
        for f in program.functions.iter().filter(|f| f.recursive) {
            let calls = f.order.iter().filter(|&&at| {
                program.callee(at).is_some_and(|callee| program.functions[callee].group == f.group)
            });
            out.extend(calls.map(|&at| (at, self.repeat[&f.group])));
        }
        out.sort_unstable();
        out
    }

    /// The proposal for `hc-check gas-limit`.
    pub(super) fn proposal(&self, program: &Program, sierra: &str, costs: &str) -> Result<Value> {
        let class = &program.class;
        let mut syscalls: BTreeMap<&str, i64> = BTreeMap::new();
        for at in 0..class.statements.len() {
            if let Some((name, _)) = program.syscall(at)? {
                syscalls.insert(name, protocol(program, at)?);
            }
        }
        ensure!(
            class.tokens.first().is_some_and(|name| name == "const") && class.tokens.len() == 8,
            "hc-oracle wrote an unknown list of builtins"
        );
        Ok(json!({
            "format": "hc-cert/gas-limit/v1", "sierra_sha256": sierra, "costs_sha256": costs,
            "cap": self.cap, "counted": self.counted(program), "prices": &class.prices[1..],
            "syscalls": syscalls.iter().map(|(name, gas)| json!([name, gas])).collect::<Vec<_>>(),
        }))
    }
}
