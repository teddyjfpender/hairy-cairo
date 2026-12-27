//! States that a contract comes into by its own calls.
//!
//! A search that writes any value into the storage finds differences in states that no contract has,
//! and seldom finds a state with several values that belong together. So a part of the inputs starts
//! from a state that the old version makes itself: by its constructor and then by calls with
//! arguments of the types in its ABI. The answers of other contracts are still chosen.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

use cairo_vm::Felt252;
use serde_json::{Value, json};

use super::abi::Param;
use super::draw::{Draw, Pool, Random, fit, power};
use super::host::{Input, Kind};
use super::run::{Entry, Outcome, Side, felts, hex, pairs};

/// Entry points that can make a state for one search.
const CALLS: usize = 24;
/// Calls before the one that both versions run.
const DEPTH: usize = 12;
/// States that are kept to go on from.
const KEPT: usize = 200;
/// Failed constructors after which the search does without such states.
const DEPLOYMENTS: usize = 60;
/// Callers besides those that a contract stores.
const USERS: [u64; 3] = [0xca11, 0xca12, 0xca13];
/// Values that an argument can repeat.
const KNOWN: usize = 64;

type Storage = BTreeMap<Felt252, Felt252>;

/// A call that came before the one that both versions run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Step {
    /// Position in the list of calls.
    call: usize,
    /// Arguments, answers and execution info. The storage is empty, because the steps before make it.
    pub(super) input: Input,
}

/// The place in time of an input.
fn time(input: &Input, name: &str) -> Felt252 {
    input.field(name).first().copied().unwrap_or_default()
}

/// Whether a list of calls and the call after them can happen one after the other.
pub(super) fn in_order(steps: &[Step], last: &Input) -> bool {
    let inputs: Vec<&Input> = steps.iter().map(|step| &step.input).chain([last]).collect();
    ["block_number", "block_timestamp"].into_iter().all(|name| {
        inputs.windows(2).all(|pair| match pair {
            [a, b] => time(a, name) <= time(b, name),
            _ => true,
        })
    })
}

/// Values that a call can repeat, the newest first.
pub(super) fn known(steps: &[Step], storage: &Storage) -> Vec<Felt252> {
    let mut out: Vec<Felt252> = USERS.map(Felt252::from).to_vec();
    for step in steps.iter().rev() {
        out.extend(step.input.args.iter().flatten().take(8));
    }
    out.extend(storage.values().filter(|value| **value != Felt252::ZERO));
    out.truncate(KNOWN);
    out
}

/// Gives a call a caller and a time that can follow the calls before it.
pub(super) fn follow(input: &mut Input, steps: &[Step], draw: &Draw, random: &mut Random) {
    for name in ["caller", "block_number", "block_timestamp"] {
        input.info.remove(name);
    }
    let last = steps.last().map(|step| &step.input);
    let caller = match random.below(10) {
        0..4 => last.map_or(Felt252::from(USERS[0]), |input| time(input, "caller")),
        4..8 => Felt252::from(random.pick(&USERS).unwrap_or(USERS[0])),
        _ => fit(Kind::Address, random.pick(&draw.used).unwrap_or(Felt252::from(USERS[0]))),
    };
    if caller != Felt252::ZERO && caller != time(&Input::default(), "caller") {
        input.info.insert("caller", vec![caller]);
    }
    let usual = Input::default();
    let last = last.unwrap_or(&usual);
    let block = time(last, "block_number") + Felt252::from([0, 0, 1, 100][random.below(4)]);
    let now = time(last, "block_timestamp");
    let later = match random.below(10) {
        0..5 => now,
        5 => now + Felt252::from(random.below(20)),
        _ => {
            // A moment that the contract may compare with: a stored one, or a span from now.
            let (span, far) = (Felt252::from(power(32)), now + Felt252::from(power(40)));
            let all = draw.used.iter().chain(&draw.pool.constants);
            let moments: Vec<Felt252> = all
                .filter_map(|&value| match value {
                    _ if value > Felt252::ZERO && value < span => Some(now + value),
                    _ if value >= now && value < far => Some(value),
                    _ => None,
                })
                .collect();
            let near = random.pick(&moments).unwrap_or(now) + Felt252::from(random.below(3));
            (near - Felt252::ONE).max(now)
        }
    };
    for (name, value) in [("block_number", block), ("block_timestamp", later)] {
        if value != time(&usual, name) {
            input.info.insert(name, vec![value]);
        }
    }
}

/// An entry point of the old version that can come before.
struct Call<'a> {
    kind: &'static str,
    selector: Felt252,
    name: String,
    params: Vec<Param>,
    /// Constants that can be addresses in the storage.
    places: BTreeSet<Felt252>,
    writes: bool,
    pool: Arc<Pool>,
    /// Made when it is needed, because it takes space and time.
    entry: OnceCell<Option<Entry<'a>>>,
}

/// All entry points of the old version whose arguments are known.
pub(super) struct Calls<'a> {
    side: &'a Side,
    all: Vec<Call<'a>>,
}

impl<'a> Calls<'a> {
    pub(super) fn of(side: &'a Side) -> Self {
        let mut all = Vec::new();
        for (&(kind, selector), &function) in &side.entries {
            let Some((name, params)) = side.abi.function(&selector) else { continue };
            let reach = side.reach(function);
            let constants = reach.constants.iter().copied().collect();
            all.push(Call {
                kind,
                selector,
                name: name.clone(),
                params: params.clone(),
                places: places(&reach.constants),
                writes: reach.writes,
                pool: Arc::new(Pool { constants, changed: vec![] }),
                entry: OnceCell::new(),
            });
        }
        Self { side, all }
    }

    /// Runs one of them. The input gets the answers that it needs, and the storage after the call.
    /// Gives the statements that ran, or nothing if the call does not return.
    fn run(&self, at: usize, input: &mut Input, draw: &Draw) -> Option<Vec<usize>> {
        let call = self.all.get(at)?;
        let make = || self.side.entry(call.kind, &call.selector).ok();
        let run = call.entry.get_or_init(make).as_ref()?.run(input, call.selector, draw);
        let Outcome::Returned(_, changed, _) = run.outcome else { return None };
        input.storage.extend(changed);
        input.storage.retain(|_, value| *value != Felt252::ZERO);
        Some(run.ran)
    }

    /// The calls once more from the start, with the answers that they ask for, and the storage after
    /// them. Nothing if one of them fails now.
    pub(super) fn replay(&self, steps: &[Step]) -> Option<(Vec<Step>, Storage)> {
        let (mut done, mut storage) = (Vec::new(), Storage::new());
        for step in steps {
            let mut input = Input { storage, ..step.input.clone() };
            let pool = Arc::clone(&self.all.get(step.call)?.pool);
            let draw = Draw { seed: 0, storage: false, answers: false, used: vec![], pool };
            self.run(step.call, &mut input, &draw)?;
            storage = std::mem::take(&mut input.storage);
            done.push(Step { call: step.call, input });
        }
        Some((done, storage))
    }

    /// The simplest value of each argument of a call.
    pub(super) fn simplest(&self, step: &Step) -> Vec<Vec<Felt252>> {
        let params = self.all.get(step.call).map_or(&[][..], |call| &call.params);
        params.iter().map(|param| self.side.abi.simplest(&param.ty)).collect()
    }

    /// Whether the contract has to begin with this call.
    pub(super) fn is_first(&self, step: &Step) -> bool {
        self.all.get(step.call).is_some_and(|call| call.kind == "constructor")
    }

    /// The calls for a report.
    pub(super) fn show(&self, steps: &[Step]) -> Vec<Value> {
        let row = |step: &Step| {
            let call = self.all.get(step.call)?;
            let args = call.params.iter().zip(&step.input.args);
            let args = args.map(
                |(param, value)| json!({ "name": param.name, "type": param.ty, "felts": felts(value) }),
            );
            let answers = step.input.answers.iter().map(|(call, answer)| {
                json!({ "kind": call.kind, "target": hex(&call.target), "selector": hex(&call.selector),
                    "calldata": felts(&call.calldata), "fails": answer.fails, "data": felts(&answer.data) })
            });
            let mut row = json!({ "kind": call.kind, "name": call.name, "selector": hex(&call.selector),
                "arguments": args.collect::<Vec<_>>(), "answers": answers.collect::<Vec<_>>() });
            for name in ["caller", "block_number", "block_timestamp"] {
                row[name] = json!(hex(&time(&step.input, name)));
            }
            Some(row)
        };
        steps.iter().filter_map(row).collect()
    }
}

/// Constants that can be addresses in the storage. They come from a hash, so they are large.
fn places(constants: &BTreeSet<Felt252>) -> BTreeSet<Felt252> {
    let small = Felt252::from(power(128));
    let least = Felt252::ZERO - small;
    constants.iter().filter(|value| **value > small && **value < least).copied().collect()
}

#[derive(Clone)]
struct Made {
    steps: Arc<Vec<Step>>,
    storage: Storage,
}

/// Makes the states for one search.
pub(super) struct Maker<'s, 'a> {
    calls: &'s Calls<'a>,
    /// Constants that only one version has.
    changed: Vec<Felt252>,
    constructor: Option<usize>,
    /// Entry points that write what the compared one can read, or what those can read.
    used: Vec<usize>,
    made: Vec<Made>,
    failed: usize,
    seen: HashSet<usize>,
}

impl<'s, 'a> Maker<'s, 'a> {
    /// `kind` and `constants` are those of the entry point that both versions run.
    pub(super) fn new(
        calls: &'s Calls<'a>,
        kind: &str,
        constants: &BTreeSet<Felt252>,
        changed: &[Felt252],
    ) -> Self {
        let mut near = places(constants);
        let mut used = Vec::new();
        loop {
            let fits = |(at, call): &(usize, &Call<'a>)| {
                call.writes
                    && call.kind != "constructor"
                    && !used.contains(at)
                    && !call.places.is_disjoint(&near)
            };
            let more: Vec<usize> =
                calls.all.iter().enumerate().filter(fits).map(|(at, _)| at).collect();
            if more.is_empty() || used.len() >= CALLS {
                break;
            }
            near.extend(more.iter().flat_map(|&at| &calls.all[at].places));
            used.extend(more);
        }
        used.truncate(CALLS);
        // A new contract has no state.
        let deployed = kind != "constructor";
        let constructor = calls.all.iter().position(|call| deployed && call.kind == "constructor");
        // A constructor without an ABI is never run, so nothing is known about the states.
        let without = calls.side.entries.keys().all(|(kind, _)| *kind != "constructor");
        let made = if deployed && without {
            vec![Made { steps: Arc::default(), storage: Storage::new() }]
        } else {
            vec![]
        };
        Self {
            calls,
            changed: changed.to_vec(),
            constructor,
            used,
            made,
            failed: 0,
            seen: HashSet::new(),
        }
    }

    /// Whether there are states, or can be.
    pub(super) fn works(&self) -> bool {
        !self.made.is_empty() || (self.constructor.is_some() && self.failed < DEPLOYMENTS)
    }

    /// A call after these ones, if it returns.
    fn call(&mut self, at: usize, before: &Made, random: &mut Random) -> Option<Made> {
        let call = self.calls.all.get(at)?;
        let mut pool = Pool::clone(&call.pool);
        pool.constants.extend(&self.changed);
        let mut draw = Draw {
            seed: random.next(),
            storage: false,
            answers: random.chance(15),
            used: known(&before.steps, &before.storage),
            pool: Arc::new(pool),
        };
        let mut input = Input { storage: before.storage.clone(), ..Input::default() };
        follow(&mut input, &before.steps, &draw, random);
        draw.used.extend(input.field("caller"));
        for param in &call.params {
            input.args.push(self.calls.side.abi.value(&param.ty, &draw, random));
        }
        let ran = self.calls.run(at, &mut input, &draw)?;
        let storage = std::mem::take(&mut input.storage);
        let mut steps = before.steps.to_vec();
        steps.push(Step { call: at, input });
        let made = Made { steps: Arc::new(steps), storage };
        let new = ran.into_iter().filter(|statement| self.seen.insert(*statement)).count() > 0;
        if new || (made.storage != before.storage && random.chance(30)) {
            if self.made.len() >= KEPT {
                self.made.swap_remove(random.below(KEPT));
            }
            self.made.push(made.clone());
        }
        Some(made)
    }

    /// Sets a state that the old version makes. False if there is none.
    pub(super) fn state(&mut self, input: &mut Input, random: &mut Random) -> bool {
        while let Some(constructor) = self.constructor
            && (self.made.is_empty() || (self.made.len() < 20 && random.chance(5)))
            && self.failed < DEPLOYMENTS
        {
            let empty = Made { steps: Arc::default(), storage: Storage::new() };
            match self.call(constructor, &empty, random) {
                Some(made) if self.made.is_empty() => self.made.push(made),
                Some(_) => break,
                None => self.failed += 1,
            }
        }
        // The newest states come from the longest ways.
        let n = self.made.len();
        let Some(mut made) = self.made.get(random.below(n).max(random.below(n))).cloned() else {
            return false;
        };
        for _ in 0..3 {
            if random.chance(30) || made.steps.len() >= DEPTH {
                break;
            }
            let Some(at) = random.pick(&self.used) else { break };
            if let Some(next) = self.call(at, &made, random) {
                made = next;
            }
        }
        input.storage = made.storage;
        input.before = Some(made.steps);
        true
    }
}

/// The storage of a state for a report.
pub(super) fn stored(storage: &Storage) -> Vec<[String; 2]> {
    pairs(storage.iter().filter(|(_, value)| **value != Felt252::ZERO))
}
