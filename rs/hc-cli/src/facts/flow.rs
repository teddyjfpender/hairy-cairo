//! What an entry point can do on any of its paths, through all functions that it calls.
//!
//! A [`Node`] is a function with what is known about its arguments. The analysis runs each node until
//! nothing changes: a function that calls itself first counts as one that never returns, and gets more ways to
//! return with each round. Every rule for joining values only forgets, so at the end each run of the
//! program is one of those that the nodes describe.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::rc::Rc;

use anyhow::{Context, Result, bail};
use hc_sierra::{GenericArg, Invocation, Statement, TypeId, VarId, next_statement};

use super::step::{Effect, Way, is_panic_result, step};
use super::value::{Facts, Sources, Term, Val};
use crate::diff::program::Program;

/// Most nodes of a function, and of one that calls itself. After that, all others share one node.
const NODES: usize = 300;
const NODES_IN_CYCLE: usize = 24;
/// Statements to look at before the analysis stops to tell calls of a function apart.
const WORK: usize = 40_000_000;
/// Rounds of a node, or of a statement in a circle, until its values are joined faster, and until
/// nothing about them is kept.
const PATIENCE: usize = 4;
const LIMIT: usize = 12;
/// Most addresses that a run has written to, before they count as all addresses.
const WRITES: usize = 24;

pub(super) type Id = usize;

/// What the run can have done before a statement, on some path.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Past {
    /// It has called another contract.
    pub(super) called: bool,
    /// It has written to these addresses.
    pub(super) wrote: Rc<BTreeSet<Val>>,
}

impl Past {
    fn or(&self, other: &Self) -> Self {
        let wrote = if other.wrote.is_subset(&self.wrote) {
            Rc::clone(&self.wrote)
        } else {
            let all: BTreeSet<Val> = self.wrote.union(&other.wrote).cloned().collect();
            Rc::new(if all.len() > WRITES {
                BTreeSet::from([Val::Mix(Sources::NONE)])
            } else {
                all
            })
        };
        Self { called: self.called || other.called, wrote }
    }

    fn after(&self, effect: &Effect) -> Self {
        let (called, wrote) = match effect {
            Effect::Call { .. } => (true, BTreeSet::new()),
            Effect::Write { at, .. } => (false, BTreeSet::from([at.clone()])),
            _ => return self.clone(),
        };
        self.or(&Self { called, wrote: Rc::new(wrote) })
    }
}

/// An effect where it happens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Site {
    pub(super) statement: usize,
    pub(super) effect: Effect,
    /// What holds on every path from the start of the function.
    pub(super) facts: Facts,
    /// What can have been before, since the start of the function.
    pub(super) past: Past,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Call {
    pub(super) statement: usize,
    pub(super) to: Id,
    facts: Facts,
    past: Past,
}

/// How a function returns.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Exit {
    values: Vec<Val>,
    facts: Facts,
    past: Past,
}

#[derive(Debug)]
pub(super) struct Node {
    pub(super) function: usize,
    args: Vec<Val>,
    exit: Option<Exit>,
    pub(super) sites: Vec<Site>,
    pub(super) calls: Vec<Call>,
    callers: BTreeSet<Id>,
    rounds: usize,
}

/// What is known before a statement.
#[derive(Clone, Debug, PartialEq, Eq)]
struct State {
    values: BTreeMap<VarId, Val>,
    facts: Facts,
    past: Past,
}

impl State {
    fn empty() -> Self {
        Self { values: BTreeMap::new(), facts: Facts::default(), past: Past::default() }
    }

    fn or(&self, other: &Self, widen: bool) -> Self {
        let facts = self.facts.or(&other.facts);
        let lost = [self.facts.without(&facts), other.facts.without(&facts)];
        let both = |id: &VarId, a: &Val| {
            let (a, b) = (a.remember(&lost[0]), other.values.get(id)?.remember(&lost[1]));
            Some((*id, if widen { a.widened(&b) } else { a.or(&b) }))
        };
        let values = self.values.iter().filter_map(|(id, a)| both(id, a)).collect();
        Self { values, facts, past: self.past.or(&other.past) }
    }

    fn bind(&mut self, names: &[VarId], values: Vec<Val>) {
        self.values.extend(names.iter().copied().zip(values));
    }
}

impl Exit {
    fn or(&self, other: &Self, widen: bool) -> Self {
        let facts = self.facts.or(&other.facts);
        let lost = [self.facts.without(&facts), other.facts.without(&facts)];
        let both = |(a, b): (&Val, &Val)| {
            let (a, b) = (a.remember(&lost[0]), b.remember(&lost[1]));
            if widen { a.widened(&b) } else { a.or(&b) }
        };
        let values = self.values.iter().zip(&other.values).map(both).collect();
        Self { values, facts, past: self.past.or(&other.past) }
    }
}

/// The statements that wait for their turn, in the order of the program. A compiler only jumps forward, so all
/// ways to a statement are there before its turn comes. For a program with a circle, each statement also keeps what
/// it knew before.
#[derive(Debug, Default)]
struct Agenda {
    waiting: BTreeMap<usize, State>,
    seen: Option<HashMap<usize, (State, usize)>>,
}

impl Agenda {
    fn add(&mut self, at: usize, state: State) {
        let state = match &mut self.seen {
            None => state,
            Some(seen) => match seen.get_mut(&at) {
                None => {
                    seen.insert(at, (state.clone(), 1));
                    state
                }
                Some((old, rounds)) => {
                    let joined = old.or(&state, *rounds > PATIENCE);
                    if joined == *old {
                        return;
                    }
                    *rounds += 1;
                    *old = joined.clone();
                    joined
                }
            },
        };
        let joined = match self.waiting.remove(&at) {
            Some(old) if self.seen.is_none() => old.or(&state, false),
            _ => state,
        };
        self.waiting.insert(at, joined);
    }
}

/// All nodes of a program.
pub(super) struct Flow<'a> {
    program: &'a Program,
    pub(super) nodes: Vec<Node>,
    known: HashMap<(usize, Vec<Val>), Id>,
    of: HashMap<usize, Vec<Id>>,
    /// Functions that can come back to themselves, by the circle that they are in.
    cycles: Vec<Option<usize>>,
    /// Whether some branch goes back, which no compiler does.
    jumps_back: bool,
    waiting: BTreeSet<Id>,
    running: BTreeSet<Id>,
    work: usize,
}

impl<'a> Flow<'a> {
    pub(super) fn new(program: &'a Program) -> Self {
        let mut statements = program.sierra.statements.iter().enumerate();
        let jumps_back = statements.any(|(at, statement)| match statement {
            Statement::Invoke(call) => {
                call.branches.iter().any(|branch| next_statement(at, branch.target) <= at)
            }
            Statement::Return(_) => false,
        });
        Self {
            jumps_back,
            program,
            nodes: vec![],
            known: HashMap::new(),
            of: HashMap::new(),
            cycles: cycles(program),
            waiting: BTreeSet::new(),
            running: BTreeSet::new(),
            work: 0,
        }
    }

    /// The node of an entry point. The last parameter is the call data.
    pub(super) fn entry(&mut self, function: usize) -> Result<Id> {
        let types = self.program.function(function)?.params.iter().map(|(_, id)| *id);
        let args = types.map(|id| match self.program.kind(id).generic.as_str() {
            "System" => Val::System,
            "Struct" => Val::structure(vec![Val::term(Term::ArgumentsFrom(0))]),
            _ => Val::Mix(Sources::NONE),
        });
        let args: Vec<Val> = args.collect();
        let id = self.enter(function, args, None)?;
        while let Some(next) = self.waiting.pop_first() {
            self.run(next)?;
        }
        Ok(id)
    }

    /// The node for a call. A new one runs at once.
    fn enter(&mut self, function: usize, args: Vec<Val>, from: Option<Id>) -> Result<Id> {
        let circle = self.cycles[function];
        let same = |id: &Id| circle.is_some() && self.nodes[*id].function == function;
        let mut args = match from.filter(same) {
            // A loop. What differs from one round to the next is not known.
            Some(id) => self.nodes[id].args.iter().zip(&args).map(|(a, b)| a.widened(b)).collect(),
            None => args,
        };
        let others = self.of.get(&function).map_or(0, Vec::len);
        let limit = match circle {
            _ if self.work > WORK => 1,
            Some(_) => NODES_IN_CYCLE,
            None => NODES,
        };
        if others >= limit && !self.known.contains_key(&(function, args.clone())) {
            let last = &self.nodes[self.of[&function][others - 1]].args;
            args = last.iter().zip(&args).map(|(a, b)| a.widened(b)).collect();
        }
        let key = (function, args);
        if let Some(id) = self.known.get(&key) {
            return Ok(*id);
        }
        let id = self.nodes.len();
        self.nodes.push(Node {
            function,
            args: key.1.clone(),
            exit: None,
            sites: vec![],
            calls: vec![],
            callers: BTreeSet::new(),
            rounds: 0,
        });
        self.of.entry(function).or_default().push(id);
        self.known.insert(key, id);
        self.run(id)?;
        // First finish what started here, so that the caller does not have to run again for it.
        while let Some(next) = self.waiting.range(id..).next().copied() {
            if self.running.contains(&next) {
                break;
            }
            self.waiting.remove(&next);
            self.run(next)?;
        }
        Ok(id)
    }

    fn run(&mut self, id: Id) -> Result<()> {
        self.running.insert(id);
        let mut found = Found::default();
        self.walk(id, &mut found)?;
        self.running.remove(&id);
        let node = &mut self.nodes[id];
        node.rounds += 1;
        node.sites = found.sites;
        node.calls = found.calls;
        let exit = match (&node.exit, found.exit) {
            (Some(old), Some(new)) => {
                let mut exit = old.or(&new, node.rounds > PATIENCE);
                if node.rounds > LIMIT {
                    exit.values = exit.values.iter().map(Val::blurred).collect();
                    exit.facts = Facts::default();
                }
                Some(exit)
            }
            (old, new) => new.or_else(|| old.clone()),
        };
        if exit != node.exit {
            node.exit = exit;
            self.waiting.extend(node.callers.iter().copied());
        }
        Ok(())
    }

    fn walk(&mut self, id: Id, found: &mut Found) -> Result<()> {
        let program = self.program;
        let position = self.nodes[id].function;
        let function = program.function(position)?;
        let names = function.params.iter().map(|(name, _)| *name);
        let start = State {
            values: names.zip(self.nodes[id].args.iter().cloned()).collect(),
            facts: Facts::default(),
            past: Past::default(),
        };
        found.agenda.seen = self.jumps_back.then(HashMap::new);
        found.agenda.add(function.entry, start);
        while let Some((at, state)) = found.agenda.waiting.pop_first() {
            self.work += 1;
            match &program.sierra.statements[at] {
                Statement::Return(names) => found.leave(state, names, at)?,
                Statement::Invoke(call) => self.invoke(id, at, call, state, found)?,
            }
        }
        Ok(())
    }

    fn invoke(
        &mut self,
        id: Id,
        at: usize,
        call: &Invocation,
        mut state: State,
        found: &mut Found,
    ) -> Result<()> {
        let args: Option<Vec<Val>> =
            call.args.iter().map(|name| state.values.remove(name)).collect();
        let args =
            args.with_context(|| format!("statement {at} uses a variable without a value"))?;
        let long = self.program.operation(call.libfunc);
        let ways = if let ("function_call" | "coupon_call", [GenericArg::UserFunc(to)]) =
            (long.generic.as_str(), &long.args[..])
        {
            let to = self.program.position(*to);
            let count = self.program.function(to)?.params.len();
            if args.len() < count || call.branches.len() != 1 {
                bail!("statement {at} calls a function with another signature");
            }
            // The coupon comes last.
            let node = self.enter(to, args[..count].to_vec(), Some(id))?;
            self.nodes[node].callers.insert(id);
            let (facts, past) = (state.facts.clone(), state.past.clone());
            found.calls.push(Call { statement: at, to: node, facts, past });
            let Some(exit) = self.nodes[node].exit.clone() else { return Ok(()) };
            state.past = state.past.or(&exit.past);
            vec![Some(Way { results: self.returned(to, exit.values)?, facts: exit.facts })]
        } else {
            let done = step(self.program, call, &args);
            for effect in done.effects {
                let after = state.past.after(&effect);
                let past = std::mem::replace(&mut state.past, after);
                let site = Site { statement: at, effect, facts: state.facts.clone(), past };
                if !found.sites.contains(&site) {
                    found.sites.push(site);
                }
            }
            done.ways
        };
        let taken = ways.into_iter().zip(&call.branches);
        let mut taken = taken.filter_map(|(way, branch)| Some((way?, branch))).peekable();
        while let Some((way, branch)) = taken.next() {
            let mut next = match taken.peek() {
                Some(_) => state.clone(),
                None => std::mem::replace(&mut state, State::empty()),
            };
            next.facts = next.facts.and(&way.facts);
            next.bind(&branch.results, way.results);
            found.agenda.add(next_statement(at, branch.target), next);
        }
        Ok(())
    }

    /// The results of a function. The report has its panics already.
    fn returned(&self, function: usize, values: Vec<Val>) -> Result<Vec<Val>> {
        let types = &self.program.function(function)?.ret_types;
        let mark = |(value, id): (Val, &TypeId)| match &value {
            Val::Enum(cases) if is_panic_result(self.program, *id) && cases.contains_key(&1) => {
                let mut cases = BTreeMap::clone(cases);
                if let Some(case) = cases.get_mut(&1) {
                    case.value = Val::term(Term::Raised);
                }
                Val::Enum(cases.into())
            }
            _ => value,
        };
        Ok(values.into_iter().zip(types).map(mark).collect())
    }

    /// The nodes that a run of `entry` can come to, with what holds whenever it does.
    pub(super) fn reach(&self, entry: Id) -> BTreeMap<Id, Before> {
        let mut out = BTreeMap::from([(entry, Before::default())]);
        let mut todo = VecDeque::from([entry]);
        while let Some(id) = todo.pop_front() {
            let before = out[&id].clone();
            for call in &self.nodes[id].calls {
                let new = Before {
                    facts: before.facts.and(&call.facts),
                    past: before.past.or(&call.past),
                    rounds: 0,
                };
                let next = match out.get(&call.to) {
                    None => new,
                    Some(old) => {
                        let facts = if old.rounds > LIMIT {
                            Facts::default()
                        } else {
                            old.facts.or(&new.facts)
                        };
                        let next =
                            Before { facts, past: old.past.or(&new.past), rounds: old.rounds + 1 };
                        if next.facts == old.facts && next.past == old.past {
                            continue;
                        }
                        next
                    }
                };
                out.insert(call.to, next);
                todo.push_back(call.to);
            }
        }
        out
    }
}

/// What holds before a node starts, for one entry point.
#[derive(Clone, Debug, Default)]
pub(super) struct Before {
    pub(super) facts: Facts,
    pub(super) past: Past,
    rounds: usize,
}

/// What a round of a node found.
#[derive(Debug, Default)]
struct Found {
    agenda: Agenda,
    sites: Vec<Site>,
    calls: Vec<Call>,
    exit: Option<Exit>,
}

impl Found {
    fn leave(&mut self, mut state: State, names: &[VarId], at: usize) -> Result<()> {
        let values: Option<Vec<Val>> = names.iter().map(|name| state.values.remove(name)).collect();
        let values =
            values.with_context(|| format!("statement {at} returns a variable without a value"))?;
        let new = Exit { values, facts: state.facts, past: state.past };
        self.exit = Some(match &self.exit {
            Some(old) => old.or(&new, false),
            None => new,
        });
        Ok(())
    }
}

/// For each function the number of its circle of calls, if it is in one.
fn cycles(program: &Program) -> Vec<Option<usize>> {
    let count = program.sierra.functions.len();
    let calls: Vec<Vec<usize>> = (0..count).map(|f| program.calls(f)).collect();
    let mut back = vec![vec![]; count];
    for (from, list) in calls.iter().enumerate() {
        for to in list {
            back[*to].push(from);
        }
    }
    // Two searches: the functions in the order in which they end, and then backwards from the last one.
    let (mut order, mut seen) = (vec![], vec![false; count]);
    for first in 0..count {
        let mut path = vec![(first, 0)];
        if std::mem::replace(&mut seen[first], true) {
            continue;
        }
        while let Some((at, next)) = path.last_mut() {
            if let Some(to) = calls[*at].get(*next) {
                *next += 1;
                if !std::mem::replace(&mut seen[*to], true) {
                    path.push((*to, 0));
                }
            } else {
                order.push(*at);
                path.pop();
            }
        }
    }
    let mut out = vec![None; count];
    let mut done = vec![false; count];
    for first in order.into_iter().rev() {
        let (mut group, mut todo) = (vec![], vec![first]);
        while let Some(at) = todo.pop() {
            if !std::mem::replace(&mut done[at], true) {
                group.push(at);
                todo.extend(back[at].iter().filter(|f| !done[**f]));
            }
        }
        if group.len() > 1 || calls[first].contains(&first) {
            for function in group {
                out[function] = Some(first);
            }
        }
    }
    out
}
