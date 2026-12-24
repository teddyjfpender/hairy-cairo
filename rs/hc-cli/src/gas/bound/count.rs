//! How often loops run at most, how long events are, and what else a limit depends on.
//!
//! The program is followed with the values that are known before the call (`value`). A loop whose
//! end follows from them is counted by going through all of its runs. Everything else becomes a
//! named parameter. Nothing in this file is proved, and nothing is guessed: a number is either an
//! upper limit for every input, or there is a parameter in its place.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use anyhow::{Context, Result};
use hc_sierra::Statement;

use super::super::walk::Kind;
use super::caps::{Caps, Lines, Path, own};
use super::program::{Program, targets, varies};
use super::value::{Known, Types};

/// Something that costs gas once for each unit, on top of the limits of `caps`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Item {
    /// Calls of a recursive function from its own group, by its index.
    Loop(usize),
    /// Gas that the contract called at a statement uses.
    Call(usize),
    /// Elements of the keys and of the data of an event.
    Keys(usize),
    Data(usize),
    /// Rounds of Keccak.
    Rounds(usize),
    /// Elements of a payload or of the calldata of a constructor.
    Felts(usize),
}

/// A statement on the way that needs the most gas.
#[derive(Debug)]
pub(super) struct Step {
    before: Option<Rc<Step>>,
    at: usize,
    branch: usize,
    /// Gas for the elements of an event and the like.
    extra: i64,
    /// The way through the called function.
    inner: Option<Rc<Step>>,
}

/// An upper limit for one way through some code, or for all ways that were joined.
#[derive(Clone, Debug, Default)]
pub(super) struct Cost {
    /// Gas for all known items.
    pub(super) gas: i64,
    /// The known items on the way with the most gas.
    pub(super) items: Rc<BTreeMap<Item, i64>>,
    /// Items without a known number. They count for all ways.
    pub(super) unknown: Rc<BTreeSet<Item>>,
    /// Storage writes, not counted for unknown loops.
    pub(super) writes: i64,
    /// All gas on the dearest way that is possible with what is known, apart from unknown items.
    /// This is another limit, which can be lower. No part of it is proved.
    pub(super) total: i64,
    pub(super) way: Option<Rc<Step>>,
}

impl Cost {
    fn add(&mut self, other: &Self) {
        self.gas = self.gas.saturating_add(other.gas);
        self.writes = self.writes.saturating_add(other.writes);
        self.total = self.total.saturating_add(other.total);
        if self.items.is_empty() {
            self.items = Rc::clone(&other.items);
        } else if !other.items.is_empty() {
            let items = Rc::make_mut(&mut self.items);
            for (&item, &count) in other.items.iter() {
                let sum = items.entry(item).or_default();
                *sum = sum.saturating_add(count);
            }
        }
        self.unknown(&other.unknown);
    }

    fn unknown(&mut self, other: &Rc<BTreeSet<Item>>) {
        if self.unknown.is_empty() {
            self.unknown = Rc::clone(other);
        } else if !other.is_subset(&self.unknown) {
            Rc::make_mut(&mut self.unknown).extend(other.iter().copied());
        }
    }

    fn item(&mut self, item: Item, count: i64, price: i64) {
        if count > 0 {
            self.gas = self.gas.saturating_add(count.saturating_mul(price));
            let sum = Rc::make_mut(&mut self.items).entry(item).or_default();
            *sum = sum.saturating_add(count);
        }
    }

    /// The dearer of two ways.
    fn join(self, other: Self) -> Self {
        let writes = self.writes.max(other.writes);
        let dearest = if other.total > self.total { &other } else { &self };
        let (total, way) = (dearest.total, dearest.way.clone());
        let (mut most, least) = if other.gas > self.gas { (other, self) } else { (self, other) };
        most.unknown(&least.unknown);
        (most.writes, most.total, most.way) = (writes, total, way);
        most
    }
}

/// What is known when a function returns. A function that never returns has no values.
#[derive(Clone, Debug, Default)]
struct Done {
    values: Option<Rc<Vec<Known>>>,
    cost: Cost,
}

/// Why a function was not followed to its end.
enum Stop {
    /// No limit was found for the runs of a loop.
    Endless,
    Error(anyhow::Error),
}

impl From<anyhow::Error> for Stop {
    fn from(error: anyhow::Error) -> Self {
        Self::Error(error)
    }
}

type Env = BTreeMap<u64, Known>;
type Key = (usize, Vec<Known>);

/// Followed statements. After that, every value counts as unknown.
const STATEMENTS: u64 = 6_000_000;
/// Loops that were followed in vain, for each function.
const TRIES: u32 = 6;

pub(super) struct Counter<'a> {
    program: &'a Program,
    caps: &'a Caps,
    types: Types<'a>,
    /// Runs of one loop that are followed.
    runs: u32,
    started: u32,
    statements: u64,
    done: HashMap<Key, Done>,
    active: HashSet<Key>,
    failed: HashMap<usize, u32>,
    /// What one start of a recursive function costs for all inputs, on top of the proved part.
    pub(super) each: BTreeMap<usize, Cost>,
}

impl<'a> Counter<'a> {
    pub(super) fn new(program: &'a Program, caps: &'a Caps, runs: u32) -> Self {
        Self {
            program,
            caps,
            types: Types::new(&program.sierra),
            runs,
            started: 0,
            statements: 0,
            done: HashMap::new(),
            active: HashSet::new(),
            failed: HashMap::new(),
            each: BTreeMap::new(),
        }
    }

    /// Everything above the limit of the entry point.
    pub(super) fn entry(&mut self, function: usize) -> Result<Cost> {
        let params = self.program.sierra.functions[function].params.len();
        self.call(None, None, function, vec![Known::Nothing; params]).map(|done| done.cost).map_err(
            |stop| match stop {
                Stop::Endless => anyhow::anyhow!("a loop was not followed to its end"),
                Stop::Error(error) => error,
            },
        )
    }

    /// The gas for one unit of an item.
    pub(super) fn price(&self, item: Item) -> Result<i64> {
        let prices = &self.program.prices;
        Ok(match item {
            Item::Loop(function) => self.caps.repeat[&self.program.functions[function].group],
            Item::Call(_) => 1,
            Item::Keys(_) => prices.event_key_felt,
            Item::Data(_) => prices.event_data_felt,
            Item::Rounds(_) => prices.syscall("KeccakRound")?.base,
            Item::Felts(at) => self.program.syscall(at)?.map_or(0, |(_, price)| price.per_felt),
        })
    }

    /// `open` is the group of the loops that are parameters here. `caller` is the group of the
    /// calling function if it is recursive.
    fn call(
        &mut self,
        caller: Option<usize>,
        open: Option<usize>,
        function: usize,
        mut args: Vec<Known>,
    ) -> Result<Done, Stop> {
        let f = &self.program.functions[function];
        if self.statements > STATEMENTS {
            args.fill(Known::Nothing);
        }
        if !f.recursive {
            return self.follow(open, function, args);
        }
        let group = f.group;
        if open == Some(group) {
            return Ok(self.parameter(function));
        }
        if caller == Some(group) {
            let mut done = self.start(function, args)?;
            done.cost.item(Item::Loop(function), 1, self.price(Item::Loop(function))?);
            return Ok(done);
        }
        let key = (function, args);
        if let Some(done) = self.done.get(&key)
            && done.cost.unknown.contains(&Item::Loop(function))
        {
            return Ok(done.clone());
        }
        if self.statements <= STATEMENTS
            && self.failed.get(&function).copied().unwrap_or(0) < TRIES
            && key.1.iter().any(|value| *value != Known::Nothing)
        {
            let started = std::mem::take(&mut self.started);
            let result = self.start(function, key.1.clone());
            self.started = started;
            match result {
                Err(Stop::Endless) => *self.failed.entry(function).or_default() += 1,
                other => return other,
            }
        }
        self.widen(group)?;
        // The first start is no repetition.
        let mut done = self.parameter(function);
        let first = &self.each[&function];
        done.cost.add(first);
        let entry = self.program.functions[function].entry;
        done.cost.total = self.caps.cap[entry].saturating_add(first.gas);
        done.cost.way.clone_from(&first.way);
        for (index, member) in self.program.functions.iter().enumerate() {
            if member.recursive && member.group == group {
                done.cost.unknown(&Rc::new(BTreeSet::from([Item::Loop(index)])));
                done.cost.unknown(&Rc::clone(&self.each[&index].unknown));
            }
        }
        self.done.insert(key, done.clone());
        Ok(done)
    }

    /// One repetition of a loop, as a parameter.
    fn parameter(&self, function: usize) -> Done {
        let count = self.program.sierra.functions[function].ret_types.len();
        let unknown = Rc::new(BTreeSet::from([Item::Loop(function)]));
        let cost = Cost { unknown, ..Cost::default() };
        Done { values: Some(Rc::new(vec![Known::Nothing; count])), cost }
    }

    /// Find what one run of each function of a group costs for all inputs.
    fn widen(&mut self, group: usize) -> Result<(), Stop> {
        for index in 0..self.program.functions.len() {
            let f = &self.program.functions[index];
            if f.group != group || !f.recursive || self.each.contains_key(&index) {
                continue;
            }
            let params = self.program.sierra.functions[index].params.len();
            let done = self.body(Some(group), index, &vec![Known::Nothing; params])?;
            self.each.insert(index, done.cost);
        }
        Ok(())
    }

    /// Start a loop, or go to its next run.
    fn start(&mut self, function: usize, args: Vec<Known>) -> Result<Done, Stop> {
        self.started += 1;
        if self.started > self.runs || self.statements > STATEMENTS {
            return Err(Stop::Endless);
        }
        self.follow(None, function, args)
    }

    fn follow(
        &mut self,
        open: Option<usize>,
        function: usize,
        args: Vec<Known>,
    ) -> Result<Done, Stop> {
        let key = (function, args);
        if let Some(done) = self.done.get(&key) {
            // A loop with this start was already found to have no known end.
            let open = Item::Loop(function);
            if self.program.functions[function].recursive && done.cost.unknown.contains(&open) {
                return Err(Stop::Endless);
            }
            return Ok(done.clone());
        }
        if !self.active.insert(key.clone()) {
            return Err(Stop::Endless);
        }
        let result = self.body(open, function, &key.1);
        self.active.remove(&key);
        let done = result?;
        self.done.insert(key, done.clone());
        Ok(done)
    }

    fn body(&mut self, open: Option<usize>, function: usize, args: &[Known]) -> Result<Done, Stop> {
        let program = self.program;
        let f = &program.functions[function];
        let caller = f.recursive.then_some(f.group);
        let params = &program.sierra.functions[function].params;
        let env: Env = params.iter().map(|(var, _)| var.0).zip(args.iter().cloned()).collect();
        let mut states = HashMap::from([(f.entry, (env, Cost::default()))]);
        let mut out = Done::default();
        let mut returned = false;
        for &at in &f.order {
            let Some((mut env, mut cost)) = states.remove(&at) else { continue };
            self.statements += 1;
            let statement = &program.sierra.statements[at];
            let mut take = |vars: &[hc_sierra::VarId]| -> Vec<Known> {
                vars.iter().map(|var| env.remove(&var.0).unwrap_or(Known::Nothing)).collect()
            };
            let call = match statement {
                Statement::Return(vars) => {
                    let values = take(vars);
                    out.values = Some(Rc::new(match out.values.take() {
                        Some(old) => {
                            let old = old.iter().cloned();
                            old.zip(values).map(|(a, b)| a.join(b)).collect()
                        }
                        None => values,
                    }));
                    out.cost =
                        if returned { std::mem::take(&mut out.cost).join(cost) } else { cost };
                    returned = true;
                    continue;
                }
                Statement::Invoke(call) => call,
            };
            let args = take(&call.args);
            let outs: Vec<usize> = call.branches.iter().map(|b| b.results.len()).collect();
            let (known, mut extra, mut inner) = (cost.gas, 0, None);
            let ways = if let Some(callee) = program.callee(at) {
                let done = self.call(caller, open, callee, args)?;
                cost.add(&done.cost);
                inner = done.cost.way;
                vec![done.values.map(|values| Vec::clone(&values))]
            } else {
                self.charge(at, &args, &mut cost)?;
                extra = cost.gas.saturating_sub(known);
                cost.total = cost.total.saturating_add(extra);
                self.types.split(program.long(call.libfunc), &args, &outs)
            };
            let possible = ways.iter().flatten().count();
            let next = targets(statement, at);
            for (seen, (branch, way)) in ways
                .into_iter()
                .enumerate()
                .filter_map(|(branch, way)| Some((branch, way?)))
                .enumerate()
            {
                let last = seen + 1 == possible;
                let mut env = if last { std::mem::take(&mut env) } else { env.clone() };
                let mut cost = if last { std::mem::take(&mut cost) } else { cost.clone() };
                cost.total = cost.total.saturating_add(self.caps.fall(at, branch));
                let (before, inner) = (cost.way.take(), inner.clone());
                cost.way = Some(Rc::new(Step { before, at, branch, extra, inner }));
                let vars = call.branches[branch].results.iter().map(|var| var.0);
                env.extend(vars.zip(way));
                let state = match states.remove(&next[branch]) {
                    Some((old, before)) => (join(old, env), before.join(cost)),
                    None => (env, cost),
                };
                states.insert(next[branch], state);
            }
        }
        Ok(out)
    }

    /// What a system call costs above its base price.
    fn charge(&self, at: usize, args: &[Known], cost: &mut Cost) -> Result<()> {
        let Some((name, price)) = self.program.syscall(at)? else { return Ok(()) };
        if name == "StorageWrite" {
            cost.writes += 1;
        }
        if !varies(name, price) {
            return Ok(());
        }
        let length = |from_end: usize| {
            let index = args.len().checked_sub(from_end)?;
            args.get(index)?.length()
        };
        let mut count = |item: Item, units: Option<u64>| -> Result<()> {
            if self.price(item)? == 0 {
            } else if let Some(units) = units {
                let units = i64::try_from(units).context("an array is too long")?;
                cost.item(item, units, self.price(item)?);
            } else {
                Rc::make_mut(&mut cost.unknown).insert(item);
            }
            Ok(())
        };
        match name {
            "EmitEvent" => {
                count(Item::Keys(at), length(2))?;
                count(Item::Data(at), length(1))?;
            }
            "Keccak" => count(Item::Rounds(at), length(1).map(|words| words / 17))?,
            "CallContract" | "LibraryCall" => count(Item::Call(at), None)?,
            "Deploy" | "MetaTxV0" => {
                count(Item::Call(at), None)?;
                count(Item::Felts(at), length(2))?;
            }
            _ => count(Item::Felts(at), length(1))?,
        }
        Ok(())
    }
}

/// The gas on the lines of a way, with the functions that it calls.
pub(super) fn lines(
    program: &Program,
    way: Option<&Rc<Step>>,
    known: &mut HashMap<*const Step, Path>,
) -> Result<Path> {
    let Some(last) = way else { return Ok(Path::default()) };
    if let Some(path) = known.get(&Rc::as_ptr(last)) {
        return Ok(Rc::clone(path));
    }
    let mut steps = vec![last];
    while let Some(before) = &steps[steps.len() - 1].before {
        steps.push(before);
    }
    let mut out = Lines::default();
    for step in steps.into_iter().rev() {
        let chain = program.class.statements[step.at].chain;
        let kind = Kind::of(program.class.operation(step.at));
        out.add(chain, kind, own(program, step.at, step.branch)?.saturating_add(step.extra));
        if step.inner.is_some() {
            let inner = lines(program, step.inner.as_ref(), known)?;
            out.call(program, chain, &inner);
        }
    }
    let path = out.path();
    known.insert(Rc::as_ptr(last), Rc::clone(&path));
    Ok(path)
}

/// Only what both ways know. A value that only one way has is not used later.
fn join(old: Env, mut new: Env) -> Env {
    old.into_iter().filter_map(|(var, value)| Some((var, value.join(new.remove(&var)?)))).collect()
}
