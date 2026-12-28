//! Give back gas that a branch did not use.
//!
//! A function pays for its dearest path. Where a cheaper path rejoins, stock Cairo burns the
//! difference unless the function holds the gas counter. This pass passes the counter through
//! helpers that lack it and puts `redeposit_gas` at the start of the cheaper branches. The counter
//! goes last among the arguments and results, so a store on top of the stack is enough. Paths that
//! rejoin with different counters store theirs first.
//!
//! Longer code is paid for whenever the class is declared. A site with a small estimated saving for
//! its size, such as most branches that end in a panic, stays only if others need it, because no
//! path may cost more.
//!
//! The extra stores cost gas on the dearest path. Nothing here shows that a site pays for them.
//! The search estimates what is worth trying, and the comparison of gas accepts or refuses each site
//! by comparing the whole program with the original one on every path.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_compile::CompileError;
use hc_compile::ap_change::{LibApChange, libfunc_ap_changes};
use hc_compile::gas::{GasInfo, Token};
use hc_compile::registry::{RefInfo, Registry};
use hc_sierra::{
    BranchTarget, GenericArg, Invocation, LibfuncId, LongId, SierraProgram, Statement, TypeId,
    VarId, next_statement,
};
use serde_json::{Value, json};

use super::front::Loops;
use super::inline::{Costs, Index, Product, extent};
use super::keep::Keep;
use super::search::{Limits, Open, Site as Choice};

/// The most rows to visit in one round of trials for a function.
const EFFORT: usize = 4_000_000;
/// Gas for one step.
const STEP: f64 = 100.0;
/// A candidate for a large contract takes about ten seconds to build and check.
pub(super) const LIMITS: Limits = Limits { checks: 32, trims: 48, ..Limits::ONCE };
/// How many sites that need savings from elsewhere are tried at once.
const GROUP: usize = 4;
/// The share of runs that an estimate gives to a branch that ends in a panic.
const PANIC: f64 = 0.02;
/// Ages above this are all alike.
const OLD: u8 = 9;
/// A site that only helps failing calls has to save this many times as much for its code.
const FAILING: f64 = 50.0;
/// The age of a value without cells, which is always in place.
const EMPTY: u8 = u8::MAX;

/// Rough prices, for ranking only. The checker keeps the price of each builtin open.
pub(super) const PRICES: [(Token, i32); 8] = [
    (Token::Const, 1),
    (Token::Pedersen, 4050),
    (Token::Poseidon, 491),
    (Token::Bitwise, 583),
    (Token::EcOp, 4085),
    (Token::AddMod, 230),
    (Token::MulMod, 604),
    (Token::Blake, 3334),
];

#[derive(Clone)]
enum Row {
    Store(VarId, TypeId),
    Refund(VarId),
}

/// Where new rows go, in the order of execution around an old row.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    /// Only on the way from the row above.
    Edge,
    Before,
    After,
}

type Edits = BTreeMap<(usize, Slot), Vec<Row>>;

/// The changes to one function, and the counter at each call that has to pass it.
#[derive(Default)]
struct Walk {
    edits: Edits,
    counters: BTreeMap<usize, VarId>,
}

impl Walk {
    fn growth(&self) -> usize {
        self.edits.values().map(Vec::len).sum()
    }
}

/// Where the counter is, as far as a join has to know.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// Where the original program has it.
    Same,
    /// Somewhere new since this event.
    New(usize),
    /// In a stack cell since this event, with this many cells above it if that is known.
    Stack(usize, Option<usize>),
}

impl Place {
    fn meets(self, other: Self) -> bool {
        match (self, other) {
            (Self::Stack(a, m), Self::Stack(b, n)) => a == b || (m.is_some() && m == n),
            _ => self == other,
        }
    }
}

/// What is known before a row. An age counts the new pushes since the value was stored.
#[derive(Clone)]
struct State {
    gas: VarId,
    place: Place,
    /// The counter is the last push, and a new one.
    top: bool,
    /// The counter is in a memory cell, which a refund needs. Otherwise it is a sum.
    cell: bool,
    live: BTreeMap<VarId, (TypeId, u8)>,
    /// Values in a stack cell. Joins count the cells below each of them.
    stacked: BTreeSet<VarId>,
}

impl State {
    fn store(&mut self, var: VarId) -> Result<Row> {
        let ty = self.live.get(&var).context("unknown variable")?.0;
        for (_, age) in self.live.values_mut().filter(|x| x.1 != EMPTY) {
            *age = (*age + 1).min(OLD);
        }
        self.live.insert(var, (ty, 0));
        self.stacked.insert(var);
        self.top = false;
        if let Place::Stack(_, above) = &mut self.place {
            *above = None;
        }
        Ok(Row::Store(var, ty))
    }

    fn store_gas(&mut self, event: usize) -> Result<Row> {
        let row = self.store(self.gas)?;
        (self.place, self.top, self.cell) = (Place::Stack(event, Some(0)), true, true);
        Ok(row)
    }

    /// Combine with the state on another way into a join.
    fn meet(&mut self, other: &Self, event: usize) -> Result<()> {
        ensure!(self.gas == other.gas, "different counters at a join");
        if let (Place::Stack(a, m), Place::Stack(b, n)) = (self.place, other.place) {
            let event = if a == b { a } else { event };
            self.place = Place::Stack(event, m.filter(|_| m == n));
        }
        self.stacked.extend(&other.stacked);
        self.top &= other.top;
        self.cell &= other.cell;
        for (v, x) in &mut self.live {
            if x.1 != EMPTY && other.live.get(v) != Some(&*x) {
                x.1 = OLD;
            }
        }
        Ok(())
    }

    fn aged(&self, vars: &[VarId], age: u8) -> bool {
        vars.iter().all(|v| self.live.get(v).is_some_and(|x| x.1 == age || x.1 == EMPTY))
    }

    /// Put `vars` on top of the stack, followed by the counter if it is wanted.
    fn arrange(&mut self, vars: &[VarId], gas: bool, event: usize) -> Result<Vec<Row>> {
        let mut out = Vec::new();
        let below = vars.iter().any(|v| self.live.get(v).is_some_and(|x| x.1 == 1));
        if gas && self.top && below && self.aged(vars, 1) {
            return Ok(out);
        }
        if !self.aged(vars, 0) {
            for v in vars {
                if self.live.get(v).is_none_or(|x| x.1 != EMPTY) {
                    out.push(self.store(*v)?);
                }
            }
        }
        if gas {
            out.push(self.store_gas(event)?);
        }
        Ok(out)
    }
}

/// What a set of sites changes.
#[derive(Default)]
struct Plan {
    /// Functions that get the counter.
    threaded: BTreeSet<usize>,
    /// Rows at the start of a branch that gives gas back.
    refunds: BTreeSet<usize>,
    /// Variables to store again on each way into a join, because a dead counter lies above them.
    lifted: BTreeMap<usize, BTreeSet<VarId>>,
    /// Joins where everything on the stack is stored again.
    flat: BTreeSet<usize>,
}

/// A place where gas can be given back.
struct Site {
    /// The entry of a helper that gets the counter, or the first row of a branch.
    row: usize,
    worth: f64,
    /// Number of new rows in the function.
    growth: usize,
    /// Seems to cost no path anything.
    pays: bool,
    plan: Plan,
}

fn price(rows: &[Row]) -> f64 {
    let stores = rows.iter().filter(|r| matches!(r, Row::Store(..))).count();
    f64::from(u32::try_from(stores).unwrap_or(u32::MAX)) * STEP
}

struct Program<'a> {
    p: &'a SierraProgram,
    index: Index<'a>,
    registry: Registry,
    gas: TypeId,
    counter: VarId,
    /// Rows from which each path builds a panic.
    panics: Vec<bool>,
    /// Estimated share of the calls of its function that reach a row.
    share: Vec<f64>,
    /// Estimated value of what is burned at a row.
    burned: BTreeMap<usize, f64>,
    callers: Vec<BTreeSet<usize>>,
}

fn is_panic(defs: &BTreeMap<TypeId, &LongId>, ty: TypeId) -> bool {
    let shape = |t: &TypeId, name: &str| {
        defs.get(t).filter(|d| d.generic == name).map(|d| d.args.as_slice())
    };
    let Some([_, _, GenericArg::Type(payload)]) = shape(&ty, "Enum") else { return false };
    let Some([_, _, GenericArg::Type(data)]) = shape(payload, "Struct") else { return false };
    let Some([GenericArg::Type(word)]) = shape(data, "Array") else { return false };
    shape(word, "felt252").is_some()
}

impl<'a> Program<'a> {
    fn new(p: &'a SierraProgram, burned: &GasInfo) -> Result<Option<Self>> {
        let gas = p.types.iter().find(|t| t.long.generic == "GasBuiltin").map(|t| t.id);
        gas.map(|gas| Self::counting(p, burned, gas)).transpose()
    }

    fn counting(p: &'a SierraProgram, burned: &GasInfo, gas: TypeId) -> Result<Self> {
        let index = Index::new(p)?;
        let mut callers = vec![BTreeSet::new(); p.functions.len()];
        for f in 0..p.functions.len() {
            for row in extent(p, f) {
                if let Statement::Invoke(inv) = &p.statements[row]
                    && let Some(&callee) = index.targets.get(&inv.libfunc)
                {
                    callers[callee].insert(f);
                }
            }
        }
        let counter = VarId(index.largest.checked_add(1).context("variable ID overflow")?);
        let mut out = Self {
            p,
            index,
            registry: Registry::new(p).map_err(|e| anyhow!("{e}"))?,
            gas,
            counter,
            panics: vec![false; p.statements.len()],
            share: vec![0.0; p.statements.len()],
            burned: BTreeMap::new(),
            callers,
        };
        for (token, price) in PRICES {
            for (&(row, t), &amount) in &burned.variables {
                let starts = matches!(&p.statements[row], Statement::Invoke(inv)
                    if out.index.declarations[&inv.libfunc].generic == "branch_align");
                if t == token && amount > 0 && starts {
                    let amount = f64::from(i32::try_from(amount)?);
                    *out.burned.entry(row).or_default() += amount * f64::from(price);
                }
            }
        }
        out.estimate();
        Ok(out)
    }

    fn estimate(&mut self) {
        let defs: BTreeMap<_, _> = self.p.types.iter().map(|d| (d.id, &d.long)).collect();
        for (row, stmt) in self.p.statements.iter().enumerate().rev() {
            let Statement::Invoke(inv) = stmt else { continue };
            let d = self.index.declarations[&inv.libfunc];
            self.panics[row] =
                match d.args.as_slice() {
                    [GenericArg::Type(t), GenericArg::Value(i)] if d.generic == "enum_init" => {
                        u64::try_from(i).ok() == Some(1) && is_panic(&defs, *t)
                    }
                    _ => false,
                } || inv.branches.iter().all(|b| self.panics[next_statement(row, b.target)]);
        }
        for f in &self.p.functions {
            self.share[f.entry] = 1.0;
        }
        for (row, stmt) in self.p.statements.iter().enumerate() {
            let Statement::Invoke(inv) = stmt else { continue };
            let fails = self.index.declarations[&inv.libfunc].generic.starts_with("withdraw_gas");
            let weigh = |i: usize, t: usize| {
                if self.panics[t] || (fails && i == 1) { PANIC } else { 1.0 }
            };
            let next: Vec<_> = inv
                .branches
                .iter()
                .enumerate()
                .map(|(i, b)| {
                    let t = next_statement(row, b.target);
                    (t, weigh(i, t))
                })
                .collect();
            let total: f64 = next.iter().map(|x| x.1).sum();
            for (t, w) in next {
                if t > row {
                    self.share[t] += self.share[row] * w / total;
                }
            }
        }
    }

    fn holds_gas(&self, f: usize) -> bool {
        self.p.functions[f].param_types.contains(&self.gas)
    }

    fn age(&self, ty: TypeId, age: u8) -> u8 {
        if self.registry.type_size(ty) == Some(0) { EMPTY } else { age }
    }

    /// The functions that have to pass the counter so that `f` gets it.
    fn closure(&self, f: usize, entries: &Costs) -> Option<BTreeSet<usize>> {
        let mut out = BTreeSet::new();
        let mut todo = vec![f];
        while let Some(f) = todo.pop() {
            if self.holds_gas(f) || !out.insert(f) {
                continue;
            }
            if entries.contains_key(&self.p.functions[f].entry) || self.callers[f].is_empty() {
                return None;
            }
            todo.extend(&self.callers[f]);
        }
        Some(out)
    }

    /// The state at a row. Ways into a join that disagree store the counter first.
    fn enter(
        &self,
        row: usize,
        incoming: Vec<(usize, State)>,
        plan: &Plan,
        edits: &mut Edits,
    ) -> Result<State> {
        let first = incoming.first().context("unreachable row")?.1.place;
        let mut agree = incoming.iter().all(|(_, s)| s.place.meets(first));
        let mut lifted = plan.lifted.get(&row).cloned().unwrap_or_default();
        if plan.flat.contains(&row) {
            for (_, s) in &incoming {
                let cells = |v: &&VarId| s.live.get(v).is_some_and(|x| x.1 != EMPTY);
                lifted.extend(s.stacked.iter().filter(cells));
                agree &= !lifted.remove(&s.gas) && !matches!(first, Place::Stack(..));
            }
        }
        let mut out: Option<State> = None;
        for (from, mut s) in incoming {
            let mut rows = Vec::new();
            for v in &lifted {
                rows.push(s.store(*v)?);
            }
            if !agree {
                rows.push(s.store_gas(row)?);
            }
            if !rows.is_empty() {
                let Statement::Invoke(inv) = &self.p.statements[from] else { bail!("no edge") };
                let [branch] = inv.branches.as_slice() else { bail!("a branch into a join") };
                let key = if branch.target == BranchTarget::Fallthrough {
                    (row, Slot::Edge)
                } else {
                    let name = &self.index.declarations[&inv.libfunc].generic;
                    ensure!(name == "jump", "unusual jump");
                    (from, Slot::Before)
                };
                edits.entry(key).or_default().extend(rows);
            }
            match &mut out {
                Some(out) => out.meet(&s, row)?,
                None => out = Some(s),
            }
        }
        out.context("unreachable row")
    }

    /// The new rows of one function. The compiler decides whether the result has a stack layout.
    fn walk(&self, f: usize, plan: &Plan) -> Result<Walk> {
        let range = extent(self.p, f);
        let function = &self.p.functions[f];
        let threaded = plan.threaded.contains(&f);
        let mut live: BTreeMap<_, _> =
            function.params.iter().map(|&(v, ty)| (v, (ty, self.age(ty, OLD)))).collect();
        let gas = if threaded {
            live.insert(self.counter, (self.gas, OLD));
            self.counter
        } else {
            function.params.iter().find(|x| x.1 == self.gas).context("no gas counter")?.0
        };
        let mut incoming: Vec<Vec<(usize, State)>> = vec![Vec::new(); range.len()];
        incoming[0].push((
            range.start,
            State {
                gas,
                place: Place::Same,
                top: false,
                cell: true,
                live,
                stacked: BTreeSet::new(),
            },
        ));
        let Walk { mut edits, mut counters } = Walk::default();
        for row in range.clone() {
            let sources = std::mem::take(&mut incoming[row - range.start]);
            let mut s = self.enter(row, sources, plan, &mut edits)?;
            let inv = match &self.p.statements[row] {
                Statement::Return(vars) => {
                    let rows = s.arrange(vars, threaded, row)?;
                    edits.entry((row, Slot::Before)).or_default().extend(rows);
                    continue;
                }
                Statement::Invoke(inv) => inv,
            };
            let callee = self.index.targets.get(&inv.libfunc);
            let passes = callee.is_some_and(|c| plan.threaded.contains(c));
            if callee.is_some() {
                let rows = s.arrange(&inv.args, passes, row)?;
                edits.entry((row, Slot::Before)).or_default().extend(rows);
            }
            if passes {
                counters.insert(row, s.gas);
            }
            let name = self.index.declarations[&inv.libfunc].generic.as_str();
            // Other operations on the counter want a cell too.
            if callee.is_none()
                && !s.cell
                && s.place != Place::Same
                && inv.args.contains(&s.gas)
                && !matches!(name, "store_temp" | "store_local" | "rename")
            {
                edits.entry((row, Slot::Before)).or_default().push(s.store_gas(row)?);
            }
            for (t, mut s) in self.advance(row, inv, &s, callee.is_some(), passes)? {
                ensure!(row < t && t < range.end, "a loop inside a function");
                if t == row + 1 && plan.refunds.contains(&row) {
                    let rows = edits.entry((row, Slot::After)).or_default();
                    if !s.cell {
                        rows.push(s.store_gas(row)?);
                    }
                    rows.push(Row::Refund(s.gas));
                    (s.place, s.top, s.cell) = (Place::New(row), false, false);
                    s.live.insert(s.gas, (self.gas, OLD));
                }
                incoming[t - range.start].push((row, s));
            }
        }
        edits.retain(|_, rows| !rows.is_empty());
        Ok(Walk { edits, counters })
    }

    fn advance(
        &self,
        row: usize,
        inv: &Invocation,
        before: &State,
        call: bool,
        passes: bool,
    ) -> Result<Vec<(usize, State)>> {
        let lf = self.registry.libfunc(inv.libfunc).context("unknown libfunc")?;
        let mut rest = before.clone();
        let mut age = 0;
        for v in &inv.args {
            rest.stacked.remove(v);
            let old = rest.live.remove(v).context("missing variable")?.1;
            age = if old == EMPTY { age } else { age.max(old) };
        }
        let consumed = inv.args.contains(&before.gas);
        let stored = call || lf.generic.starts_with("store_");
        if stored {
            age = u8::from(passes);
        }
        if passes {
            (rest.place, rest.top, rest.cell) = (Place::Stack(row, Some(0)), true, true);
            rest.live.insert(rest.gas, (self.gas, 0));
            rest.stacked.insert(rest.gas);
        }
        let pushes = libfunc_ap_changes(|_| 1, lf);
        let mut out = Vec::with_capacity(inv.branches.len());
        for ((b, sig), pushes) in inv.branches.iter().zip(&lf.sig.branches).zip(pushes) {
            let mut s = rest.clone();
            if let Place::Stack(_, above) = &mut s.place
                && !passes
            {
                *above = match pushes {
                    LibApChange::Known(n) => above.map(|m| m + n),
                    _ => None,
                };
            }
            for (v, x) in b.results.iter().zip(&sig.vars) {
                s.live.insert(*v, (x.ty, self.age(x.ty, age)));
                let stacked = match x.reference {
                    RefInfo::NewTempVar(_) => true,
                    RefInfo::SameAsParam(i) | RefInfo::PartialParam(i) => {
                        before.stacked.contains(&inv.args[i])
                    }
                    _ => call,
                };
                if stacked {
                    s.stacked.insert(*v);
                }
                if consumed && x.ty == self.gas {
                    (s.gas, s.top) = (*v, false);
                    if lf.generic != "rename" {
                        s.place = Place::Same;
                        s.cell = stored;
                    }
                }
            }
            out.push((next_statement(row, b.target), s));
        }
        Ok(out)
    }

    /// Estimated gain for one call of `f`.
    fn worth(&self, walk: &Walk, plan: &Plan) -> f64 {
        let back: f64 = plan.refunds.iter().map(|r| self.share[*r] * self.burned[r]).sum();
        let cost: f64 = walk
            .edits
            .iter()
            .map(|(&(row, slot), rows)| {
                let from = if slot == Slot::Edge { row - 1 } else { row };
                self.share[from] * price(rows)
            })
            .sum();
        back - cost
    }

    /// Whether the refunds seem to pay for the stores on each path of `f`. Otherwise the site needs
    /// savings from elsewhere.
    fn pays(&self, f: usize, walk: &Walk, plan: &Plan) -> bool {
        let range = extent(self.p, f);
        let cost = |row, slot| walk.edits.get(&(row, slot)).map_or(0.0, |rows| price(rows));
        // The most that a path from this row can lose.
        let mut worst = vec![0.0_f64; range.len()];
        for row in range.clone().rev() {
            let Statement::Invoke(inv) = &self.p.statements[row] else {
                worst[row - range.start] = cost(row, Slot::Before);
                continue;
            };
            let rest = inv.branches.iter().map(|b| {
                let t = next_statement(row, b.target);
                let edge = if t == row + 1 { cost(t, Slot::Edge) } else { 0.0 };
                worst[t - range.start] + edge
            });
            let back = if plan.refunds.contains(&row) { self.burned[&row] } else { 0.0 };
            let rest = rest.fold(f64::NEG_INFINITY, f64::max);
            let here = rest + cost(row, Slot::Before) + cost(row, Slot::After) - back;
            worst[row - range.start] = here;
            let name = &self.index.declarations[&inv.libfunc].generic;
            if name.starts_with("withdraw_gas") && here > 0.0 {
                return false;
            }
        }
        worst[0] <= 0.0
    }

    /// Sites that look worth trying, best first: the entry of a helper that gets the counter, or
    /// the first row of a branch in a function that has it.
    fn candidates(&self, entries: &Costs) -> Vec<Site> {
        let mut found = Vec::new();
        for f in 0..self.p.functions.len() {
            let range = extent(self.p, f);
            let rows: BTreeSet<_> = self.burned.range(range.clone()).map(|x| *x.0).collect();
            if self.holds_gas(f) {
                for row in rows {
                    // The new stores can only take away from this. A walk is slow in a long function.
                    if self.share[row] * self.burned[&row] < STEP {
                        continue;
                    }
                    let plan = Plan { refunds: [row].into(), ..Plan::default() };
                    if let Ok(walk) = self.walk(f, &plan) {
                        let (worth, pays) = (self.worth(&walk, &plan), self.pays(f, &walk, &plan));
                        found.push(Site { row, worth, growth: walk.growth(), pays, plan });
                    }
                }
                continue;
            }
            let Some(chain) = self.closure(f, entries) else { continue };
            let mut plan = Plan { threaded: [f].into(), refunds: rows, ..Plan::default() };
            let Ok(mut best) = self.walk(f, &plan).map(|e| self.worth(&e, &plan)) else { continue };
            // Drop branches whose refund does not pay for the stores where it rejoins. Each trial
            // walks the function, so a very long one gets fewer trials.
            let some = (plan.refunds.len() * range.len()).div_ceil(EFFORT).max(1);
            loop {
                let before = best;
                let rows: Vec<_> = plan.refunds.iter().copied().collect();
                for group in rows.chunks(some) {
                    for row in group {
                        plan.refunds.remove(row);
                    }
                    match self.walk(f, &plan).map(|e| self.worth(&e, &plan)) {
                        Ok(w) if w >= best => best = w,
                        _ => plan.refunds.extend(group),
                    }
                }
                if best <= before || some > 1 {
                    break;
                }
            }
            let growth = self.walk(f, &plan).map_or(0, |walk| walk.growth());
            let links = f64::from(u32::try_from(chain.len()).unwrap_or(u32::MAX));
            plan.threaded = chain;
            let worth = best - STEP * (2.0 * links - 1.0);
            found.push(Site { row: range.start, worth, growth, pays: false, plan });
        }
        // A gain below one step does not pay for longer code.
        found.retain(|x| x.worth >= STEP);
        found.sort_by(|a, b| b.worth.total_cmp(&a.worth).then(a.row.cmp(&b.row)));
        found
    }
}

/// Whether a site saves less than `least` gas for each new row, by the estimate, or `FAILING` times
/// that if it only helps calls that panic. It is only worth its code if others need it.
fn spare(x: &Program<'_>, site: &Site, least: u32) -> bool {
    let fails = site.plan.refunds.iter().all(|&row| x.panics[row]);
    let least = f64::from(least) * if fails { FAILING } else { 1.0 };
    let growth = f64::from(u32::try_from(site.growth.max(1)).unwrap_or(u32::MAX));
    site.worth < least * growth
}

fn id(n: u64) -> Value {
    json!({"id": n, "debug_name": null})
}

/// Finds or appends the declarations of the new rows.
struct Declared {
    found: BTreeMap<LongId, LibfuncId>,
    last: u64,
    added: Vec<Value>,
}

impl Declared {
    fn get(&mut self, generic: &str, ty: Option<TypeId>) -> Result<Value> {
        let args = ty.map(GenericArg::Type).into_iter().collect();
        let long = LongId { generic: generic.into(), args };
        if let Some(lib) = self.found.get(&long) {
            return Ok(id(lib.0));
        }
        self.last = self.last.checked_add(1).context("libfunc ID exhausted")?;
        let args: Vec<_> = ty.iter().map(|t| json!({"Type": id(t.0)})).collect();
        self.added.push(json!({"id": id(self.last),
            "long_id": {"generic_id": generic, "generic_args": args}}));
        self.found.insert(long, LibfuncId(self.last));
        Ok(id(self.last))
    }

    fn emit(&mut self, row: &Row) -> Result<Value> {
        let (lib, var) = match row {
            Row::Store(v, ty) => (self.get("store_temp", Some(*ty))?, id(v.0)),
            Row::Refund(v) => (self.get("redeposit_gas", None)?, id(v.0)),
        };
        Ok(json!({"Invocation": {"libfunc_id": lib, "args": [var],
            "branches": [{"target": "Fallthrough", "results": [var]}]}}))
    }
}

fn push(list: &mut Value, item: Value) -> Result<()> {
    list.as_array_mut().context("expected a list")?.push(item);
    Ok(())
}

/// The new program, its prices, and the old row of each new one.
fn rewrite(
    input: &Value,
    x: &Program<'_>,
    entries: &Costs,
    plan: &Plan,
) -> Result<(Value, Costs, Vec<usize>)> {
    let mut all = Walk::default();
    for f in 0..x.p.functions.len() {
        let range = extent(x.p, f);
        let calls = plan.threaded.iter().any(|t| x.callers[*t].contains(&f));
        if calls || plan.threaded.contains(&f) || plan.refunds.range(range).next().is_some() {
            let walk = x.walk(f, plan)?;
            all.edits.extend(walk.edits);
            all.counters.extend(walk.counters);
        }
    }
    let mut declared = Declared {
        found: x.p.libfuncs.iter().rev().map(|d| (d.long.clone(), d.id)).collect(),
        last: x.p.libfuncs.iter().map(|d| d.id.0).max().unwrap_or_default(),
        added: Vec::new(),
    };
    let threaded = |row: usize| plan.threaded.iter().any(|&f| extent(x.p, f).contains(&row));
    let old = input["statements"].as_array().context("expected statements")?;
    let mut rows = Vec::with_capacity(old.len());
    let mut source = Vec::with_capacity(old.len());
    let mut image = Vec::with_capacity(old.len());
    let mut origin = Vec::with_capacity(old.len());
    for (i, row) in old.iter().enumerate() {
        for slot in [Slot::Edge, Slot::Before, Slot::After] {
            if slot == Slot::Before {
                image.push(rows.len());
            }
            if slot == Slot::After {
                origin.push(rows.len());
                let mut row = row.clone();
                if let Some(gas) = all.counters.get(&i) {
                    push(&mut row["Invocation"]["args"], id(gas.0))?;
                    push(&mut row["Invocation"]["branches"][0]["results"], id(gas.0))?;
                } else if matches!(x.p.statements[i], Statement::Return(_)) && threaded(i) {
                    push(&mut row["Return"], id(x.counter.0))?;
                }
                rows.push(row);
            }
            for new in all.edits.get(&(i, slot)).into_iter().flatten() {
                rows.push(declared.emit(new)?);
            }
            source.resize(rows.len(), i);
        }
    }
    for (i, stmt) in x.p.statements.iter().enumerate() {
        let Statement::Invoke(inv) = stmt else { continue };
        for (j, b) in inv.branches.iter().enumerate() {
            if let BranchTarget::Statement(t) = b.target {
                rows[origin[i]]["Invocation"]["branches"][j]["target"]["Statement"] =
                    json!(image[t]);
            }
        }
    }
    let mut doc = input.clone();
    doc["statements"] = Value::Array(rows);
    for new in declared.added {
        push(&mut doc["libfunc_declarations"], new)?;
    }
    for (i, f) in x.p.functions.iter().enumerate() {
        let out = &mut doc["funcs"][i];
        out["entry_point"] = json!(image[f.entry]);
        if plan.threaded.contains(&i) {
            push(&mut out["params"], json!({"id": id(x.counter.0), "ty": id(x.gas.0)}))?;
            push(&mut out["signature"]["param_types"], id(x.gas.0))?;
            push(&mut out["signature"]["ret_types"], id(x.gas.0))?;
        }
    }
    let moved = entries.iter().map(|(&row, &price)| (image[row], price)).collect();
    Ok((doc, moved, source))
}

/// The variable that a compiler error at a join names.
fn stranded(message: &str) -> Option<VarId> {
    let name = message.strip_suffix("] at a merge")?.rsplit('[').next()?;
    name.parse().ok().map(VarId)
}

/// Rewrite and compile. A variable below a dead counter leaves the stack that joins keep track of,
/// so store it again where the compiler misses it.
fn settle(
    input: &Value,
    x: &Program<'_>,
    entries: &Costs,
    mut plan: Plan,
) -> Result<(Value, Costs)> {
    loop {
        let (doc, moved, source) = rewrite(input, x, entries, &plan)?;
        let p = hc_sierra::parse_json(&serde_json::to_vec(&doc)?)?;
        let Err(error) = hc_compile::compile_with_entry_costs(&p, &moved) else {
            return Ok((doc, moved));
        };
        let CompileError::Statement(row, message) = &error else { return Err(error.into()) };
        let var = stranded(message).filter(|v| *v != x.counter);
        let Some(var) = var else { return Err(error.into()) };
        let join = *source.get(*row).context("unknown row")?;
        if !plan.lifted.entry(join).or_default().insert(var) {
            ensure!(plan.flat.insert(join), "{error}");
        }
    }
}

/// How deep an estimate follows calls. A loop is a recursive function.
const DEPTH: usize = 8;

/// An estimate of how often each row runs if each entry point is called once. The ways out of a
/// branch are equally likely, except that a panic is rare. A function with a limit in `loops` calls
/// itself that many times.
pub(super) fn frequencies(p: &SierraProgram, entries: &Costs, loops: &Loops) -> Result<Vec<f64>> {
    // A program without the gas counter has no type for it, and this estimate does not need one.
    let x = Program::counting(p, &GasInfo::default(), TypeId(u64::MAX))?;
    let limits: Vec<_> = p.functions.iter().map(|f| loops.get(&f.id).copied()).collect();
    let calls: Vec<Vec<(usize, f64)>> = (0..p.functions.len())
        .map(|f| {
            let row = |row: usize| match &p.statements[row] {
                Statement::Invoke(inv) => {
                    x.index.targets.get(&inv.libfunc).map(|&to| (to, x.share[row]))
                }
                Statement::Return(_) => None,
            };
            extent(p, f).filter_map(row).collect()
        })
        .collect();
    let first = |f: &hc_sierra::Function| {
        if entries.is_empty() || entries.contains_key(&f.entry) { 1.0 } else { 0.0 }
    };
    let mut wave: Vec<f64> = p.functions.iter().map(first).collect();
    for (n, limit) in wave.iter_mut().zip(&limits) {
        *n *= 1.0 + limit.unwrap_or(0.0);
    }
    let mut runs = wave.clone();
    for _ in 0..DEPTH {
        let mut next = vec![0.0; wave.len()];
        for (f, calls) in calls.iter().enumerate() {
            for (to, share) in calls {
                match limits[*to] {
                    Some(_) if *to == f => {}
                    Some(limit) => next[*to] += wave[f] * share * (1.0 + limit),
                    None => next[*to] += wave[f] * share,
                }
            }
        }
        for (sum, n) in runs.iter_mut().zip(&next) {
            *sum += n;
        }
        wave = next;
    }
    let mut out = x.share;
    for (f, n) in runs.iter().enumerate() {
        for row in extent(p, f) {
            out[row] *= n;
        }
    }
    Ok(out)
}

/// The candidate sites of a program. Finding them takes long in a large class.
pub(super) struct Sites {
    all: Vec<Site>,
    /// Sites that are only worth their code if others need them.
    spare: BTreeSet<usize>,
}

impl Sites {
    pub(super) fn find(input: &Value, entries: &Costs, least: u32) -> Result<Self> {
        let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
        let solved = hc_compile::compile_with_entry_costs(&p, entries)?;
        let Some(x) = Program::new(&p, &solved.metadata.gas)? else {
            return Ok(Self { all: Vec::new(), spare: BTreeSet::new() });
        };
        let all = x.candidates(entries);
        let spare = all.iter().filter(|s| spare(&x, s, least)).map(|s| s.row).collect();
        Ok(Self { all, spare })
    }

    /// Groups to check together: first those that seem to cost no path anything, then a few at a
    /// time those that need savings from elsewhere, best first.
    pub(super) fn propose(&self) -> Open<usize> {
        let (free, rest): (Vec<_>, Vec<_>) = self.all.iter().partition(|s| s.pays);
        let rows = |sites: &[&Site]| {
            sites.iter().map(|s| Choice { key: s.row, variants: 1 }).collect::<Vec<_>>()
        };
        let groups = std::iter::once(rows(&free)).chain(rest.chunks(GROUP).map(rows)).collect();
        Open { groups, spare: self.spare.clone() }
    }
}

/// Apply the kept sites. A replay uses the same estimates, so it finds the same plan for a site.
pub(super) fn apply(found: &Sites, input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let none = || (input.clone(), entries.clone(), json!({"format":"hc-refund/v1","sites":[]}));
    let solved = hc_compile::compile_with_entry_costs(&p, entries)?;
    let Some(x) = Program::new(&p, &solved.metadata.gas)? else { return Ok(none()) };
    let mut plan = Plan::default();
    let mut sites = Vec::new();
    for Site { row, plan: part, .. } in &found.all {
        if !keep.allows(*row) {
            continue;
        }
        sites.push(json!({"call": row, "threaded": part.threaded, "refunds": part.refunds}));
        plan.threaded.extend(&part.threaded);
        plan.refunds.extend(&part.refunds);
    }
    if sites.is_empty() {
        return Ok(none());
    }
    let count = sites.len();
    match settle(input, &x, entries, plan) {
        Ok((doc, moved)) => Ok((doc, moved, json!({"format":"hc-refund/v1","sites":sites}))),
        Err(why) => {
            if std::env::var_os("HC_TRACE_CANDIDATES").is_some() {
                super::detail(format_args!("refund proposal declined ({count} sites): {why}"));
            }
            Ok(none())
        }
    }
}
