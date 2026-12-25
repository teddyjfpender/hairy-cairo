//! The search for an input on which two contract classes behave differently.
//!
//! Both classes run on the official runner with the same arguments, storage, answers of other
//! contracts and execution info. A difference is reported only for an input that both runs end on,
//! and only after running it again. What counts is what others can see: the result or the panic,
//! the changed storage, and the events, messages and calls in their order, with the storage that a
//! called contract can see. Gas does not count, and a run without enough gas shows nothing.
//!
//! Half of the inputs start from a state that calls of the old class make (see `state`). For the
//! others the search chooses the storage, and it replaces values that do not fit their type.
//!
//! A run that checks a signature gets one from the search (see `sign`), because nothing else would come
//! behind the check.
//!
//! A value that has to be equal to another one is solved for (see `solve`), because nobody draws it.
//!
//! A difference that needs different answers to different calls of the two versions counts less (see
//! `parting`), and the report says so.

mod abi;
mod draw;
mod host;
mod observe;
mod parting;
mod places;
mod reach;
mod run;
mod sign;
mod solve;
mod state;

use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::sync::Arc;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use cairo_vm::Felt252;
use serde_json::{Value, json};

use self::abi::{Abi, Param};
use self::draw::{Draw, Pool, Random, fit, power};
use self::host::{Answer, Call, Input, Kind, fields};
pub use self::observe::{OBSERVED, observe};
use self::parting::{Parting, parting};
use self::reach::Reach;
use self::run::{
    Entry, Misfit, Outcome, PANIC, Run, Side, difference, felts, hex, kind, outcome, part,
};
use self::sign::{Check, Place, Signer, put};
use self::solve::Seen;
use self::state::{Calls, Maker, follow, in_order, known, stored};

/// Format of the report.
pub const FORMAT: &str = "hc-meta/class-differ/v1";
/// Why an input counts as unknown.
const LOST: &str = "a difference that did not come back";
/// Different calls of the two versions that can get the same answer.
const JOINED: usize = 16;
/// Inputs that may be spent on a larger difference than that.
const LARGER: usize = 500;
/// Inputs after the largest difference, to see of which kinds the others are.
const KINDS: usize = 200;
/// Runs that may be spent on a simpler input.
const SIMPLER: usize = 200;
/// Runs that a new signature takes, more or less.
const SIGNED: usize = 5;
/// Places of an input at which one equation is solved.
const PLACES: usize = 40;
/// How often the search solves for each pair of tests at which the two versions ended, and in all.
const SOLVED: [usize; 2] = [2, 40];
/// Inputs with the smallest value that does not fit, for each place of the storage.
const BORDERS: usize = 4;
/// Inputs for which all places get the constants that only one class has.
const SPECIAL: usize = 3;
/// Inputs that return after calls of the old class, for which one caller becomes each of these constants.
const RENAMED: usize = 3;
/// How many of these constants, and of the places of one sort, are used.
const CONSTANTS: usize = 24;

/// Stored values that are replaced in one input because they do not fit their type.
const REPAIRS: usize = 40;

/// Most frequent panics in the report.
const PANICS: usize = 3;

/// What an input consists of besides the execution info, for the report.
const CHOSEN: [&str; 4] = [
    "arguments",
    "storage",
    "answers of calls, library calls, deployments and class replacements",
    "block hashes and class hashes of other contracts",
];
/// What no input changes.
const FIXED: [&str; 3] = [
    "gas: every call gets more than it needs",
    "state that other contracts change during a call",
    "meta transactions, which always fail",
];

/// Bounds of a search.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Inputs for each entry point.
    pub inputs: usize,
    /// Time for each entry point.
    pub time: Duration,
    /// The same seed gives the same inputs.
    pub seed: u64,
    /// Two calls that panic with other data are no difference.
    pub quiet: bool,
}

/// How the arguments of an input are made.
struct Form<'a> {
    /// Where the types come from, for the report.
    from: &'static str,
    /// The types. Without them the arguments are single felts.
    params: Option<(&'a Abi, Vec<Param>)>,
}

/// What a search has seen so far.
#[derive(Default)]
struct Found {
    /// Statements of both classes that ran.
    seen: (HashSet<usize>, HashSet<usize>),
    /// Inputs that ran new statements.
    kept: Vec<Input>,
    /// Those that came to the obstacle of the proof.
    near: Vec<Input>,
    /// Inputs with a constant that only one class has, to try next.
    special: VecDeque<Input>,
    /// Inputs with a new signature or another caller, to try next.
    ready: VecDeque<Input>,
    /// Inputs that got another caller.
    renamed: usize,
    /// Inputs with a value that a test wants, to try next.
    solved: VecDeque<Input>,
    /// How often each place of the storage got the smallest value that does not fit.
    borders: BTreeMap<Felt252, usize>,
    /// The last tests of the runs for which the search solved.
    ends: BTreeMap<[Option<usize>; 2], usize>,
    /// Inputs on which both classes did the same.
    agreed: usize,
    /// Those that started from a state that calls make.
    made: usize,
    /// Those on which both returned.
    returned: usize,
    /// Those that came to the check of a signature, and those that had one of the search there.
    signatures: (usize, usize),
    /// How often both panicked with the same data.
    panics: BTreeMap<Vec<Felt252>, usize>,
    /// Those that came to the obstacle in the old and in the new class.
    reached: (usize, usize),
    unknown: BTreeMap<String, usize>,
    /// Those that agreed apart from the data of a panic.
    quiet: usize,
    /// The data that both versions had then.
    fails: HashSet<[Vec<Felt252>; 2]>,
    /// How often each kind of difference came.
    kinds: BTreeMap<String, usize>,
}

/// Why an input is not shown although the versions differ on it.
const NO_TRUTH: &str = "the versions differ only with a stored value other than 0 and 1 in a slot that both only \
                        compare with 0. A bool never has such a value, but a felt252 can";

/// The weight of a difference where one of the two calls ends well, and that needs no two answers.
const CLEAR: usize = 2;

/// How much a difference tells. A state that calls make is certain, and one that the search chose may not
/// exist. Two calls that both fail matter less than one that ends well, and so does a difference that needs
/// different answers to different calls.
fn weight(what: &str, joined: bool, input: &Input) -> usize {
    CLEAR * usize::from(what != PANIC && joined) + usize::from(input.before.is_some())
}

/// The search for one entry point.
struct Search<'s, 'a> {
    old: Entry<'a>,
    new: Entry<'a>,
    kind: &'a str,
    selector: Felt252,
    /// A statement of each class that is worth reaching.
    near: (Option<usize>, Option<usize>),
    /// The last one has no types, because nothing checks an ABI against the code.
    forms: Vec<Form<'a>>,
    pool: Arc<Pool>,
    random: Random,
    calls: &'s Calls<'a>,
    maker: Maker<'s, 'a>,
    signer: RefCell<Signer>,
    /// `Limits::quiet`.
    quiet: bool,
}

impl Search<'_, '_> {
    fn draw(&self, input: &Input, seed: u64, wild: bool) -> Draw {
        let mut used = [input.field("caller"), input.field("contract")].concat();
        used.extend(input.info.get("account").into_iter().flatten());
        used.extend(input.args.iter().flatten().take(64));
        match &input.before {
            Some(steps) => used.extend(known(steps, &input.storage)),
            None => used.extend(input.storage.values().take(64)),
        }
        // What calls did not write is zero.
        let storage = wild && input.before.is_none();
        Draw { seed, storage, answers: wild, used, pool: Arc::clone(&self.pool) }
    }

    /// Runs both classes on one input, which gets all answers that they need. A value that the search
    /// put into the storage is replaced if it does not fit its type, because no contract has it.
    fn both(&self, input: &mut Input, draw: &Draw) -> (Run, Run) {
        let mut left = if input.before.is_none() { REPAIRS } else { 0 };
        loop {
            let old = self.old.run(input, self.selector, draw);
            if left > 0 && repair(input, &old, &[]) {
                left -= 1;
                continue;
            }
            let new = self.new.run(input, self.selector, draw);
            if left > 0 && repair(input, &new, &old.reads) {
                left -= 1;
                continue;
            }
            return (old, new);
        }
    }

    /// Replaces a stored value above 1 by 1 if the difference does not need it. False if it needs one in a
    /// slot that both versions only compare with 0, as they do with a `bool`. A contract that writes
    /// back what it read turns such a value into 1, and one that does not leaves it.
    fn truths(&self, input: &mut Input) -> bool {
        if input.before.is_some() {
            return true;
        }
        let large =
            |(place, value): (&Felt252, &Felt252)| (*value > Felt252::ONE).then_some(*place);
        for place in input.storage.iter().filter_map(large).collect::<Vec<_>>() {
            let mut other = input.clone();
            other.storage.insert(place, Felt252::ONE);
            if self.again(&mut other).is_some() {
                *input = other;
            } else if self.only_tested(input, place) {
                return false;
            }
        }
        true
    }

    /// Whether the difference is there for all values but 0 and 1 in this place, with the same end of both
    /// calls, as far as some very different values show. Only a `bool` and a felt that is compared with 0
    /// pass: another type refuses one of the values, and an owner or a key has to be one number.
    fn only_tested(&self, input: &Input, place: Felt252) -> bool {
        let ends = |value: Felt252| {
            let mut other = input.clone();
            other.storage.insert(place, value);
            let draw = self.draw(input, 0, false);
            let (old, new) = self.both(&mut other, &draw);
            let kept = other.storage.get(&place) == Some(&value);
            (kept && self.differs(&other, &old, &new).is_some())
                .then_some((old.outcome, new.outcome))
        };
        let Some(first) = input.storage.get(&place).and_then(|own| ends(*own)) else {
            return false;
        };
        let others = [Felt252::from(2), Felt252::from(3), Felt252::from(power(64) + 5u8)];
        let large = [Felt252::from(power(128) + 7u8), Felt252::MAX];
        others.into_iter().chain(large).all(|value| ends(value).as_ref() == Some(&first))
    }

    /// The input with signatures of the search, if a run checked others. The new class counts only if the old
    /// one has nothing to sign, because a signature for the old one is what its users have.
    fn sign(&self, input: &Input, old: &Run, new: &Run, draw: &Draw) -> Option<Input> {
        if old.checks.iter().chain(&new.checks).any(Check::signed) {
            return None;
        }
        let entry = match (&old.checks[..], &new.checks[..]) {
            ([], []) => return None,
            ([], _) => &self.new,
            _ => &self.old,
        };
        self.signer.borrow_mut().sign(input, &mut |input| {
            self.settle(input).then(|| entry.run(input, self.selector, draw).checks)
        })
    }

    /// The same difference or a larger one, with one answer for calls that differ. If the difference needs
    /// different answers, the result has these calls.
    fn join(&self, input: &mut Input) -> Option<Parting> {
        let mut other = input.clone();
        let mut last = None;
        for _ in 0..JOINED {
            let draw = self.draw(&other, 0, false);
            let (old, new) = self.both(&mut other, &draw);
            let place = parting(&old, &new).filter(|place| place.apart(&other))?;
            let joined = [false, true].into_iter().find_map(|from_new| {
                let mut next = other.clone();
                place.join(&mut next, from_new);
                self.again(&mut next).map(|_| next)
            });
            let Some(next) = joined else { return Some(place) };
            last = Some(place);
            other = next;
            input.clone_from(&other);
        }
        last
    }

    /// The input with one answer for both calls: each constant of the program in turn. The code after the calls
    /// may want exactly that answer.
    fn agreeing(&self, input: &Input, place: &Parting) -> impl Iterator<Item = Input> {
        let constants = self.pool.changed.iter().chain(&self.pool.constants).take(CONSTANTS);
        constants.map(|value| {
            let mut other = input.clone();
            place.both(&mut other, *value);
            other
        })
    }

    /// What differs for this input, which gets the answers that are missing.
    fn again(&self, input: &mut Input) -> Option<String> {
        let draw = self.draw(input, 0, false);
        let (old, new) = self.both(input, &draw);
        self.differs(input, &old, &new)
    }

    /// What differs, unless the search chose a stored value that no contract has. The old version reads
    /// all that it wrote. If the new version rejects a value that the old one accepted, that counts.
    fn differs(&self, input: &Input, old: &Run, new: &Run) -> Option<String> {
        let what = difference(&old.outcome, &new.outcome)?;
        let ignored = self.quiet && what == PANIC;
        (!ignored && !impossible(input, old, new)).then_some(what)
    }

    /// Makes the storage of an input again by its calls. False if they do not work any more.
    fn settle(&self, input: &mut Input) -> bool {
        let Some(steps) = &input.before else { return true };
        if !in_order(steps, input) {
            return false;
        }
        let Some((steps, storage)) = self.calls.replay(steps) else { return false };
        input.before = Some(Arc::new(steps));
        input.storage = storage;
        true
    }

    /// Arguments that follow the types of an ABI.
    fn typed(&mut self, form: usize, input: &mut Input) {
        while let Some((abi, params)) = &self.forms[form].params
            && let Some(param) = params.get(input.args.len())
        {
            let draw = self.draw(input, 0, true);
            input.args.push(abi.value(&param.ty, &draw, &mut self.random));
        }
    }

    /// Adds or removes a felt.
    fn resize(&mut self, input: &mut Input) {
        let at = self.random.below(input.args.len() + 1);
        if at < input.args.len() && self.random.chance(50) {
            input.args.remove(at);
        } else {
            let draw = self.draw(input, 0, true);
            input.args.insert(at, vec![draw.value(&mut self.random)]);
        }
    }

    /// Gives a field of the execution info another value.
    fn change(&mut self, input: &mut Input, name: &'static str, kind: Kind) {
        let draw = self.draw(input, 0, true);
        let value = draw.field(kind, &mut self.random);
        input.info.insert(name, value);
    }

    /// `lost` says that no input came to the obstacle so far. Then the ABI may be wrong.
    fn fresh(&mut self, lost: bool, made: bool) -> Input {
        let mut input = Input::default();
        if made && self.maker.state(&mut input, &mut self.random) {
            self.follow(&mut input);
        } else {
            for (name, range) in [("block_number", 1_000_000), ("block_timestamp", 100_000_000)] {
                let usual = input.field(name)[0];
                input.info.insert(name, vec![usual + Felt252::from(self.random.below(range))]);
            }
            if self.random.chance(10) {
                input.info.insert("caller", vec![Felt252::ZERO]);
            }
        }
        if self.random.chance(20) {
            self.change(&mut input, "signature", Kind::List);
        }
        let fields = free(&input);
        if self.random.chance(35)
            && let Some((name, kind)) = self.random.pick(&fields)
        {
            self.change(&mut input, name, kind);
        }
        let untyped = self.forms.len() - 1;
        let bare = untyped == 0 || self.random.chance(if lost { 50 } else { 10 });
        input.form = if bare { untyped } else { self.random.below(untyped) };
        if !bare {
            self.typed(input.form, &mut input);
            if self.random.chance(5) {
                // Calldata of the wrong length.
                if self.random.chance(50) || input.args.is_empty() {
                    input.args.push(vec![Felt252::ONE]);
                } else {
                    input.args.pop();
                }
            }
        } else if untyped > 0 && self.random.chance(50) {
            // One false type in an ABI gives one felt too many or too few.
            let form = self.random.below(untyped);
            self.typed(form, &mut input);
            input.args = input.args.concat().into_iter().map(|felt| vec![felt]).collect();
            self.resize(&mut input);
        } else {
            for _ in 0..self.random.below(6) {
                let draw = self.draw(&input, 0, true);
                input.args.push(vec![draw.value(&mut self.random)]);
            }
        }
        input
    }

    /// Gives the call a caller and a time that fit the calls before it.
    fn follow(&mut self, input: &mut Input) {
        let draw = self.draw(input, 0, true);
        let steps = input.before.clone().unwrap_or_default();
        follow(input, &steps, &draw, &mut self.random);
    }

    /// Changes one or two things of an input that did something new.
    fn mutate(&mut self, input: &mut Input) {
        for _ in 0..=self.random.below(2) {
            let draw = self.draw(input, 0, true);
            match self.random.below(8) {
                0 | 1 => match &self.forms[input.form].params {
                    Some((abi, params)) => {
                        let i = self.random.below(params.len());
                        if let (Some(param), Some(arg)) = (params.get(i), input.args.get_mut(i)) {
                            *arg = abi.value(&param.ty, &draw, &mut self.random);
                        }
                    }
                    None => self.resize(input),
                },
                2 => {
                    let felts: usize = input.args.iter().map(Vec::len).sum();
                    let at = self.random.below(felts);
                    if let Some(felt) = input.args.iter_mut().flatten().nth(at) {
                        *felt = draw.value(&mut self.random);
                    }
                }
                // Another state that calls make, and not another value in it.
                3..6 if input.before.is_some() => {
                    if self.maker.state(input, &mut self.random) {
                        self.follow(input);
                    }
                }
                3..6 if !input.storage.is_empty() => {
                    let at = self.random.below(input.storage.len());
                    if let Some(value) = input.storage.values_mut().nth(at) {
                        *value = draw.value(&mut self.random);
                    }
                }
                6 if !input.answers.is_empty() => {
                    let random = &mut self.random;
                    let at = random.below(input.answers.len());
                    if let Some(answer) = input.answers.values_mut().nth(at) {
                        let fails = random.chance(10);
                        let length = random.below(4);
                        let data = (0..length).map(|_| draw.value(random)).collect();
                        *answer = Answer { fails, data };
                    }
                }
                7 if input.before.is_some() && self.random.chance(60) => self.follow(input),
                7 => {
                    // A value that the entry point compares with may be an argument or in storage.
                    let stored = input.storage.values();
                    let values: Vec<_> =
                        stored.chain(input.args.iter().flatten()).copied().collect();
                    let value = self.random.pick(&values).unwrap_or_default();
                    let fields = free(input);
                    let usual = ["caller", "block_timestamp", "block_number"][self.random.below(3)];
                    let named = fields.iter().find(|(name, _)| *name == usual).copied();
                    let any = if self.random.chance(60) { named } else { None };
                    let Some((name, kind)) = any.or_else(|| self.random.pick(&fields)) else {
                        continue;
                    };
                    match kind {
                        Kind::List | Kind::Bounds => self.change(input, name, kind),
                        Kind::Bits(64) => {
                            let near = value + Felt252::from(self.random.below(3));
                            input.info.insert(name, vec![fit(kind, near)]);
                        }
                        _ => {
                            input.info.insert(name, vec![fit(kind, value)]);
                        }
                    }
                }
                _ => {}
            }
        }
        if self.kind == "constructor" {
            input.storage.clear();
        }
    }

    /// Inputs that change the result of the last tests for equality in the runs of both classes.
    fn solve(&self, input: &Input, found: &mut Found, old: &[Seen], new: &[Seen]) {
        let end = |seen: &[Seen]| solve::last(seen).first().map(|&at| seen[at].0);
        let [each, all] = SOLVED;
        let sum: usize = found.ends.values().sum();
        let times = found.ends.entry([end(old), end(new)]).or_default();
        if *times >= each || sum >= all {
            return;
        }
        *times += 1;
        let mut input = input.clone();
        let mut places = Vec::new();
        let fields = free(&input).into_iter();
        let single = fields.filter(|(_, kind)| !matches!(kind, Kind::List | Kind::Bounds));
        for (name, _) in single {
            let value = input.field(name);
            input.info.entry(name).or_insert(value);
            places.push(Place::Info(name, 0));
        }
        let felts: usize = input.args.iter().map(Vec::len).sum();
        // The caller first, then what the caller chooses, and then the rest.
        let rest = places.split_off(1);
        places.extend((0..felts).map(Place::Argument));
        if input.before.is_none() && self.kind != "constructor" {
            places.extend(input.storage.keys().copied().map(Place::Storage));
        }
        for (call, answer) in input.answers.iter().filter(|(_, answer)| !answer.fails) {
            places.extend((0..answer.data.len()).map(|at| Place::Answer(call.clone(), at)));
        }
        places.extend(rest);
        for (entry, seen) in [(&self.old, old), (&self.new, new)] {
            let wanted = solve::last(seen);
            if wanted.is_empty() {
                continue;
            }
            for place in places.iter().take(PLACES) {
                let Some(value) = sign::get(&input, place) else { continue };
                // The tests of the same run with another value at this place.
                let tests = |step: u8| {
                    let mut other = input.clone();
                    put(&mut other, place, value + Felt252::from(step));
                    let draw = self.draw(&other, 0, false);
                    entry.run(&mut other, self.selector, &draw).tests
                };
                let one = tests(1);
                let at = |tests: &[Seen], i: usize| {
                    tests.get(i).filter(|test| test.0 == seen[i].0).map(|test| test.1)
                };
                let moved = |i: &usize| at(&one, *i).is_some_and(|value| value != seen[*i].1);
                let wanted: Vec<usize> = wanted.iter().copied().filter(moved).collect();
                if wanted.is_empty() {
                    continue;
                }
                let two = tests(2);
                for i in wanted {
                    let (Some(one), Some(two)) = (at(&one, i), at(&two, i)) else { continue };
                    for root in solve::roots([seen[i].1, one, two]) {
                        let mut other = input.clone();
                        put(&mut other, place, value + root);
                        found.solved.push_back(other);
                    }
                }
            }
        }
    }

    /// The input with a constant that only one class has at each place in turn. Code for one caller,
    /// amount or time needs exactly that value.
    fn special(&self, input: &Input) -> Vec<Input> {
        let constants = self.pool.changed.iter().take(CONSTANTS);
        let mut out = Vec::new();
        let mut add = |change: &dyn Fn(&mut Input, Felt252)| {
            for value in constants.clone() {
                let mut other = input.clone();
                change(&mut other, *value);
                if other != *input {
                    out.push(other);
                }
            }
        };
        let single = |kind: &Kind| !matches!(kind, Kind::List | Kind::Bounds);
        let fields: Vec<_> = free(input).into_iter().filter(|(_, kind)| single(kind)).collect();
        let (call, rest) = fields.split_at(1);
        for (name, kind) in call {
            add(&|input, value| {
                input.info.insert(name, vec![fit(*kind, value)]);
            });
        }
        for at in 0..input.args.iter().map(Vec::len).sum::<usize>().min(CONSTANTS) {
            add(&|input, value| {
                if let Some(felt) = input.args.iter_mut().flatten().nth(at) {
                    *felt = value;
                }
            });
        }
        if self.kind != "constructor" && input.before.is_none() {
            for key in input.storage.keys().take(CONSTANTS) {
                add(&|input, value| {
                    input.storage.insert(*key, value);
                });
            }
        }
        for (name, kind) in rest {
            add(&|input, value| {
                input.info.insert(name, vec![fit(*kind, value)]);
            });
        }
        for call in input.answers.keys().take(CONSTANTS) {
            add(&|input: &mut Input, value| {
                let answer = Answer { fails: false, data: vec![value] };
                input.answers.insert(Call::clone(call), answer);
            });
        }
        out
    }

    /// The input with a constant that only one class has in the place of the caller, also in the calls before it.
    /// Code for one caller can need what this caller did before, such as a deposit.
    fn renamed(&self, input: &Input) -> Vec<Input> {
        let Some(&old) = input.field("caller").first() else { return vec![] };
        let address = |value: &&Felt252| {
            **value != old && **value != Felt252::ZERO && fit(Kind::Address, **value) == **value
        };
        let constants = self.pool.changed.iter().take(CONSTANTS).filter(address);
        let renamed = constants.filter_map(|&new| {
            let mut other = input.clone();
            edit(&mut other, |steps| {
                for step in steps.iter_mut() {
                    step.input.rename(old, new);
                }
            });
            other.rename(old, new);
            self.settle(&mut other).then_some(other)
        });
        renamed.collect()
    }

    /// A simpler input with a difference of the same kind.
    fn simplify(&self, mut input: Input, what: &str) -> Input {
        let kind = |what: &str| part(what).to_owned();
        let mut left = SIMPLER;
        let mut attempt = |input: &mut Input, change: &dyn Fn(&mut Input)| {
            let mut other = input.clone();
            change(&mut other);
            let runs = 1 + other.before.as_ref().map_or(0, |steps| steps.len());
            if left < runs || other == *input {
                return;
            }
            left -= runs;
            if !self.settle(&mut other) {
                return;
            }
            let draw = self.draw(&other, 0, false);
            let (old, new) = self.both(&mut other, &draw);
            let stays =
                |what_now: Option<String>| what_now.is_some_and(|now| kind(&now) == kind(what));
            if stays(self.differs(&other, &old, &new)) {
                *input = other;
            } else if let Some(mut other) = self.sign(&other, &old, &new, &draw) {
                // The change gave the call another hash.
                left = left.saturating_sub(SIGNED);
                if stays(self.again(&mut other)) {
                    *input = other;
                }
            }
        };
        if let Some(steps) = input.before.clone() {
            // Fewer calls first, the last one first, and then simpler ones.
            for at in (0..steps.len()).rev().filter(|&at| !self.calls.is_first(&steps[at])) {
                attempt(&mut input, &|i| edit(i, |steps| drop(steps.remove(at))));
            }
            for at in 0..input.before.as_ref().map_or(0, |steps| steps.len()) {
                attempt(&mut input, &|i| {
                    edit(i, |steps| {
                        steps[at].input.answers.clear();
                        steps[at].input.info.clear();
                    });
                });
                let simplest = input.before.as_ref().map(|steps| self.calls.simplest(&steps[at]));
                for (arg, value) in simplest.into_iter().flatten().enumerate() {
                    attempt(&mut input, &|i| {
                        edit(i, |steps| steps[at].input.args[arg].clone_from(&value));
                    });
                }
            }
        } else {
            attempt(&mut input, &|i| {
                i.storage.clear();
                i.answers.clear();
            });
            for key in input.storage.keys().copied().collect::<Vec<_>>() {
                attempt(&mut input, &|i| {
                    i.storage.remove(&key);
                });
            }
        }
        for call in input.answers.keys().cloned().collect::<Vec<_>>() {
            attempt(&mut input, &|i| {
                i.answers.remove(&call);
            });
        }
        for name in input.info.keys().copied().collect::<Vec<_>>() {
            attempt(&mut input, &|i| {
                i.info.remove(name);
            });
        }
        if let Some((abi, params)) = &self.forms[input.form].params {
            for (at, param) in params.iter().enumerate() {
                let simplest = abi.simplest(&param.ty);
                attempt(&mut input, &|i| {
                    if let Some(arg) = i.args.get_mut(at) {
                        arg.clone_from(&simplest);
                    }
                });
            }
        }
        for at in 0..input.args.iter().map(Vec::len).sum() {
            for small in [0, 1] {
                attempt(&mut input, &|i| {
                    if let Some(felt) = i.args.iter_mut().flatten().nth(at)
                        && *felt > Felt252::from(small)
                    {
                        *felt = Felt252::from(small);
                    }
                });
            }
        }
        input
    }

    /// Tries an input and says what differs. The input is kept if a class ran a new statement.
    fn attempt(&mut self, input: &mut Input, draw: &Draw, found: &mut Found) -> Option<String> {
        let (old, new) = self.both(input, draw);
        let what = self.differs(input, &old, &new);
        let nothing = match (&old.outcome, &new.outcome) {
            (Outcome::Unknown(why), _) | (_, Outcome::Unknown(why)) => Some(why.clone()),
            _ if impossible(input, &old, &new) => {
                Some("a stored value that does not fit its type".to_owned())
            }
            _ => None,
        };
        if let Some(why) = nothing {
            found.solved.extend(border(input, &old, &new, &mut found.borders));
            *found.unknown.entry(why).or_default() += 1;
            return None;
        }
        if self.signer.borrow().hopes(found.agreed) {
            found.ready.extend(self.sign(input, &old, &new, draw));
        }
        let checks: Vec<Check> = old.checks.iter().chain(&new.checks).copied().collect();
        // A run that fails did not get what it wants.
        let fails = |run: &Run| matches!(run.outcome, Outcome::Panicked(_));
        if fails(&old) || fails(&new) {
            self.solve(input, found, &old.tests, &new.tests);
        }
        // The obstacle of the proof is where a difference is most likely.
        let near = (
            self.near.0.is_some_and(|at| old.ran.contains(&at)),
            self.near.1.is_some_and(|at| new.ran.contains(&at)),
        );
        let mut fresh = false;
        for statement in old.ran {
            fresh |= found.seen.0.insert(statement);
        }
        for statement in new.ran {
            fresh |= found.seen.1.insert(statement);
        }
        if let Some(what) = what {
            if what == PANIC
                && let Some((better, larger)) = self.kinder(input)
            {
                *found.kinds.entry(kind(&what, &old.outcome)).or_default() += 1;
                *input = better;
                return Some(larger);
            }
            return Some(what);
        }
        found.agreed += 1;
        let mut other = false;
        if let (Outcome::Panicked(old), Outcome::Panicked(new)) = (&old.outcome, &new.outcome)
            && old != new
        {
            found.quiet += 1;
            // Two checks that fail in their own way can hide a call that only one version lets through.
            other = found.fails.insert([old.clone(), new.clone()]);
        }
        found.made += usize::from(input.before.is_some());
        found.signatures.0 += usize::from(!checks.is_empty());
        found.signatures.1 += usize::from(checks.iter().any(Check::signed));
        if let Outcome::Panicked(data) = old.outcome {
            *found.panics.entry(data).or_default() += 1;
        } else {
            found.returned += 1;
            if input.before.is_some() && found.renamed < RENAMED {
                found.renamed += 1;
                found.ready.extend(self.renamed(input));
            }
        }
        found.reached.0 += usize::from(near.0);
        found.reached.1 += usize::from(near.1);
        let near = other || near.0 || near.1;
        if fresh || other || (near && found.near.len() < 20) {
            let list = if near { &mut found.near } else { &mut found.kept };
            list.push(input.clone());
            if list.len() <= SPECIAL {
                found.special.extend(self.special(input));
            }
        }
        if !other {
            return None;
        }
        let (better, larger) = self.kinder(input)?;
        *input = better;
        Some(larger)
    }

    /// Both versions panic, but one of them may do so only because of a call or a stored value that the
    /// search drew. The same input with calls that work, or also with an empty storage, if only one of them
    /// panics then.
    fn kinder(&self, input: &Input) -> Option<(Input, String)> {
        let mut works = input.clone();
        works.answers.clear();
        let mut empty = works.clone();
        if empty.before.is_none() {
            empty.storage.clear();
        }
        [works, empty].into_iter().find_map(|mut other| {
            let what = self.again(&mut other)?;
            (what != PANIC).then_some((other, what))
        })
    }

    /// The next input to try, with the answers for it.
    fn next(&mut self, found: &mut Found, runs: usize, made: bool) -> (Input, Draw) {
        let kept = match self.random.below(10) {
            0..4 => &found.near,
            4..8 => &found.kept,
            _ => &vec![],
        };
        let special = match found.ready.pop_front() {
            None if runs.is_multiple_of(2) => found.special.pop_front(),
            None => found.solved.pop_front(),
            signed => signed,
        };
        let input = if let Some(input) = special {
            input
        } else if kept.is_empty() {
            let lost = self.near != (None, None) && found.near.is_empty() && runs >= 100;
            let made = made || self.random.chance(50);
            self.fresh(lost, made)
        } else {
            // The newest inputs reach furthest.
            let n = kept.len();
            let back = self.random.below(n).min(self.random.below(n));
            let mut input = kept[n - 1 - back].clone();
            if made && input.before.is_none() {
                self.fresh(false, true)
            } else {
                self.mutate(&mut input);
                input
            }
        };
        let mut wild = self.kind != "constructor" && runs >= 8;
        if input.before.is_some() {
            // Most calls of other contracts work.
            wild = self.random.chance(30);
        }
        let seed = self.random.next();
        let draw = self.draw(&input, seed, wild);
        (input, draw)
    }

    fn run(mut self, limits: Limits) -> Value {
        let start = Instant::now();
        let mut found = Found::default();
        let mut runs = 0;
        let mut end = limits.inputs;
        let mut shown = (0, Value::Null);
        let most = CLEAR + usize::from(self.maker.works());
        while runs < end && start.elapsed() < limits.time {
            // Only a clear difference is worth nothing but states that calls make. Few of these may get
            // past the checks of the entry point.
            let made = (CLEAR..most).contains(&shown.0);
            let (mut input, draw) = self.next(&mut found, runs, made);
            runs += 1;
            if self.attempt(&mut input, &draw, &mut found).is_none() {
                continue;
            }
            if !self.truths(&mut input) {
                *found.unknown.entry(NO_TRUTH.into()).or_default() += 1;
                continue;
            }
            let joined = self.join(&mut input).is_none();
            let draw = self.draw(&input, 0, false);
            let (old, new) = self.both(&mut input, &draw);
            let Some(what) = self.differs(&input, &old, &new) else {
                *found.unknown.entry(LOST.into()).or_default() += 1;
                continue;
            };
            if joined {
                *found.kinds.entry(kind(&what, &old.outcome)).or_default() += 1;
            }
            if !shown.1.is_null() && weight(&what, joined, &input) <= shown.0 {
                continue;
            }
            let mut input = self.simplify(input, &what);
            let same = self.settle(&mut input);
            // A simpler input can have a simple answer for one of two calls only.
            let apart = self.join(&mut input);
            let draw = self.draw(&input, 0, false);
            let (old, new) = self.both(&mut input, &draw);
            // Only answers that a run asked for tell something.
            input.answers.retain(|call, _| old.asked.contains(call) || new.asked.contains(call));
            // Run it again without any answer that is not in the input.
            let mut again = input.clone();
            let same = same && self.settle(&mut again);
            let draw = self.draw(&again, 0, false);
            let (old, new) = self.both(&mut again, &draw);
            if same
                && again == input
                && let Some(what) = self.differs(&input, &old, &new)
            {
                let weight = weight(&what, apart.is_none(), &input);
                shown = (weight, self.shown(&what, &input, old, new));
                // Go on for a while, because a larger or more certain difference tells more. One change can also
                // have several effects.
                end = end.min(runs + if weight >= most { KINDS } else { LARGER });
                if let Some(place) = apart {
                    found.special.extend(self.agreeing(&input, &place));
                }
                found.near.push(input);
                continue;
            }
            *found.unknown.entry(LOST.into()).or_default() += 1;
        }
        let mut shown = shown.1;
        if !shown.is_null() {
            let mut kinds: Vec<_> = found.kinds.iter().collect();
            kinds.sort_by_key(|(_, inputs)| std::cmp::Reverse(**inputs));
            let row = |(what, inputs): (&String, &usize)| json!({ "what": what, "inputs": inputs });
            shown["kinds"] = kinds.into_iter().map(row).collect();
        }
        let ended_by = match () {
            () if !shown.is_null() => "difference",
            () if runs >= end => "inputs",
            () => "time",
        };
        let mut report = self.report(runs, &found, &shown);
        report["ended_by"] = json!(ended_by);
        report
    }

    /// A difference for the report.
    fn shown(&self, what: &str, input: &Input, old: Run, new: Run) -> Value {
        let changed = [&old, &new].into_iter().filter_map(|run| match &run.outcome {
            Outcome::Returned(_, storage, _) => Some(storage.keys()),
            _ => None,
        });
        let addresses: Vec<_> = input.storage.keys().chain(changed.flatten()).copied().collect();
        let first = parting::first(&old, &new, input);
        let (a, b) = (outcome(&old.outcome), outcome(&new.outcome));
        let checks = [&old, &new].map(|run| run.checks.iter().map(Check::show).collect::<Vec<_>>());
        let places = old.hashes.with(new.hashes).places(addresses.iter());
        json!({ "what": what, "input": self.show(input), "old": a, "new": b, "first": first,
            "places": places, "signatures": { "old": checks[0], "new": checks[1] } })
    }

    fn report(&self, inputs: usize, found: &Found, difference: &Value) -> Value {
        let reached = |near: Option<usize>, times: usize| near.map(|_| times);
        let part = |reach: &Reach, seen: &HashSet<usize>| {
            let (ran, missed): (Vec<usize>, Vec<usize>) =
                reach.statements.iter().partition(|at| seen.contains(at));
            // Two branches can lead to the same statement, so this list can lack some.
            let open = reach.branches.iter().filter(|(at, ways)| {
                seen.contains(at) && ways.iter().any(|first| !seen.contains(first))
            });
            json!({ "ran": ran, "missed": missed, "open": open.map(|(at, _)| at).collect::<Vec<_>>() })
        };
        // The most frequent ones say which state or argument the search did not find.
        let mut panics: Vec<_> = found.panics.iter().collect();
        panics.sort_by_key(|(_, times)| std::cmp::Reverse(**times));
        let panics: Vec<_> = panics
            .iter()
            .take(PANICS)
            .map(|(data, times)| json!({ "data": felts(data), "times": times }))
            .collect();
        json!({ "inputs": inputs, "agreed": found.agreed, "returned": found.returned,
            "other_panic_data": found.quiet, "made": found.made, "signatures": { "checked": found.signatures.0, "valid": found.signatures.1 },
            "panics": panics, "unknown": found.unknown,
            "reached": { "old": reached(self.near.0, found.reached.0),
                "new": reached(self.near.1, found.reached.1) },
            "statements": { "old": part(&self.old.reach, &found.seen.0),
                "new": part(&self.new.reach, &found.seen.1) },
            "difference": difference })
    }

    fn show(&self, input: &Input) -> Value {
        let form = &self.forms[input.form];
        let params = form.params.as_ref().map_or(&[][..], |(_, params)| params);
        let args = input.args.iter().enumerate().map(|(i, value)| match params.get(i) {
            Some(param) => json!({ "name": param.name, "type": param.ty, "felts": felts(value) }),
            None => json!({ "name": null, "type": null, "felts": felts(value) }),
        });
        let answers = input.answers.iter().map(|(call, answer)| {
            json!({ "kind": call.kind, "target": hex(&call.target), "selector": hex(&call.selector),
                "calldata": felts(&call.calldata), "fails": answer.fails, "data": felts(&answer.data) })
        });
        let mut row = json!({
            "types": form.from,
            "arguments": args.collect::<Vec<_>>(),
            "calldata": input.args.iter().flatten().map(hex).collect::<Vec<_>>(),
            "storage": stored(&input.storage),
            "state": match &input.before {
                Some(steps) if !steps.is_empty() => "made by calls",
                None if self.kind != "constructor" => "chosen",
                // Its constructor, or the first call without one.
                _ => "new contract",
            },
            "calls": self.calls.show(input.before.as_ref().map_or(&[][..], |steps| steps)),
            "answers": answers.collect::<Vec<_>>(),
            // The difference needs these. The others have their usual value.
            "unusual": input.info.keys().collect::<Vec<_>>(),
        });
        for (name, kind) in fields() {
            let value = input.field(name);
            row[name] = match kind {
                Kind::List | Kind::Bounds => json!(felts(&value)),
                _ => json!(value.first().map(hex)),
            };
        }
        row
    }
}

/// Changes the calls that make the state of an input.
fn edit(input: &mut Input, change: impl FnOnce(&mut Vec<state::Step>)) {
    if let Some(steps) = &mut input.before {
        change(Arc::make_mut(steps));
    }
}

/// Fields of the execution info that an input can change. The address of a contract, the chain and
/// the time come from the calls before.
fn free(input: &Input) -> Vec<(&'static str, Kind)> {
    let fixed = ["contract", "chain_id", "block_number", "block_timestamp"];
    fields().filter(|(name, _)| input.before.is_none() || !fixed.contains(name)).collect()
}

/// Replaces the stored value on which a run ended, if it does not fit its type and is not one of the
/// `accepted` places.
fn repair(input: &mut Input, run: &Run, accepted: &[Felt252]) -> bool {
    let Some(misfit) = Misfit::of(&run.outcome) else { return false };
    let place = run.reads.last().filter(|place| !accepted.contains(place));
    let Some(value) = place.and_then(|place| input.storage.get_mut(place)) else { return false };
    let Some(other) = misfit.repair(*value) else { return false };
    *value = other;
    true
}

/// The input with the smallest value that does not fit the type of the new version, at the place on which
/// its run ended. If the old version accepts this value, the type became narrower.
fn border(
    input: &Input,
    old: &Run,
    new: &Run,
    tried: &mut BTreeMap<Felt252, usize>,
) -> Option<Input> {
    let value = Misfit::of(&new.outcome)?.smallest()?;
    let place = new.reads.last().filter(|place| old.reads.contains(place))?;
    if input.before.is_some() || input.storage.get(place) == Some(&value) {
        return None;
    }
    let times = tried.entry(*place).or_default();
    *times += 1;
    let mut other = input.clone();
    other.storage.insert(*place, value);
    (*times <= BORDERS).then_some(other)
}

/// Whether the search chose a stored value that does not fit its type.
fn impossible(input: &Input, old: &Run, new: &Run) -> bool {
    let wrong = |run: &Run| Misfit::of(&run.outcome).is_some();
    let accepted = || new.reads.last().is_some_and(|place| old.reads.contains(place));
    let fails = matches!(old.outcome, Outcome::Panicked(_));
    input.before.is_none() && (wrong(old) || (wrong(new) && (fails || !accepted())))
}

/// An entry point to search.
#[derive(Clone, Debug)]
pub struct Target {
    /// `external`, `constructor` or `l1_handler`.
    pub kind: String,
    /// The selector in hexadecimal.
    pub selector: String,
    /// A statement of each class that is worth reaching.
    pub near: Option<(usize, usize)>,
}

/// Search for inputs on which two classes differ.
pub fn search(old: &[u8], new: &[u8], targets: &[Target], limits: Limits) -> Result<Value> {
    let (old, new) = (Side::read(old).context("old class")?, Side::read(new).context("new class")?);
    let calls = Calls::of(&old);
    let mut rows = Vec::new();
    for Target { kind, selector: text, near } in targets {
        let Ok(selector) = Felt252::from_hex(text) else { bail!("{text} is not a selector") };
        let old_entry =
            old.entry(kind, &selector).with_context(|| format!("old class, {kind} {text}"))?;
        let new_entry =
            new.entry(kind, &selector).with_context(|| format!("new class, {kind} {text}"))?;
        // A statement without machine code leaves no trace, so nothing can tell that a run came to it.
        let near = near.map_or((None, None), |(old, new)| {
            let seen =
                |entry: &Entry<'_>, at| Some(at).filter(|at| entry.reach.statements.contains(at));
            (seen(&old_entry, old), seen(&new_entry, new))
        });
        let (a, b) = (&old_entry.reach.constants, &new_entry.reach.constants);
        let pool = Arc::new(Pool {
            constants: a.union(b).copied().collect(),
            changed: a.symmetric_difference(b).copied().collect(),
        });
        let params = |abi: &'_ Abi| abi.function(&selector).map(|(_, params)| params.clone());
        let mut forms = Vec::new();
        for (from, abi) in [("the new ABI", &new.abi), ("the old ABI", &old.abi)] {
            if (forms.is_empty() || old.abi != new.abi)
                && let Some(params) = params(abi)
            {
                forms.push(Form { from, params: Some((abi, params)) });
            }
        }
        forms.push(Form { from: "no ABI", params: None });
        let maker = Maker::new(&calls, kind, &old_entry.reach.constants, &pool.changed);
        let search = Search {
            old: old_entry,
            new: new_entry,
            kind,
            selector,
            near,
            forms,
            pool,
            random: Random(limits.seed),
            calls: &calls,
            maker,
            signer: RefCell::default(),
            quiet: limits.quiet,
        };
        let mut row = search.run(limits);
        row["kind"] = json!(kind);
        row["selector"] = json!(text);
        rows.push(row);
    }
    let chosen: Vec<_> = CHOSEN.into_iter().chain(fields().map(|(name, _)| name)).collect();
    Ok(
        json!({ "format": FORMAT, "runner": format!("cairo-lang-runner {}", crate::UPSTREAM_VERSION),
        "seed": limits.seed, "chosen": chosen, "fixed": FIXED, "entry_points": rows }),
    )
}
