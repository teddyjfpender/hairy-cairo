//! The search for an input on which two contract classes behave differently.
//!
//! Both classes run on the official runner with the same arguments, storage, answers of other
//! contracts and execution info. A difference is reported only for an input that both runs end on,
//! and only after running it again. What counts is what others can see: the result or the panic,
//! the changed storage, and the events, messages and calls in their order, with the storage that a
//! called contract can see. Gas does not count, and a run without enough gas shows nothing.
//! A difference that needs different answers to different calls of the two versions counts less (see
//! `parting`), and the report says so.

mod abi;
mod draw;
mod host;
mod parting;
mod places;
mod reach;

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail, ensure};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::{
    Arg, CairoHintProcessor, PreparedStarknetContext, ProfilingInfoCollectionConfig,
    RunResultValue, SierraCasmRunner, StarknetExecutionResources, StarknetState,
};
use cairo_lang_sierra::program::{Function, GenericArg, Program};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::Felt252;
use cairo_vm::vm::runners::cairo_runner::RunResources;
use serde_json::{Value, json};

use self::abi::{Abi, Param};
use self::draw::{Draw, Pool, Random, fit};
use self::host::{Answer, Call, Effect, Host, Input, Kind, fields};
use self::parting::parting;
use self::places::Hashes;
use self::reach::Reach;
use crate::run::AVAILABLE_GAS;

/// Format of the report.
pub const FORMAT: &str = "hc-meta/class-differ/v1";
/// Longer runs show nothing.
const MAX_STEPS: usize = 1_000_000;
/// The difference between two runs that both fail.
const PANIC: &str = "the panic data";
/// Why an input counts as unknown.
const LOST: &str = "a difference that did not come back";
/// Different calls of the two versions that can get the same answer.
const JOINED: usize = 16;
/// Inputs that may be spent on a larger difference than that.
const LARGER: usize = 500;
/// Runs that may be spent on a simpler input.
const SIMPLER: usize = 200;
/// Inputs for which all places get the constants that only one class has.
const SPECIAL: usize = 3;
/// How many of these constants, and of the places of one sort, are used.
const CONSTANTS: usize = 24;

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
}

/// What a run showed.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    /// Returned data, storage that changed, and effects.
    Returned(Vec<Felt252>, BTreeMap<Felt252, Felt252>, Vec<Effect>),
    /// Panic data. Everything else is undone.
    Panicked(Vec<Felt252>),
    /// The run did not end, or ran out of gas.
    Unknown(String),
}

/// One run of an entry point.
struct Run {
    outcome: Outcome,
    /// Statements that ran.
    ran: Vec<usize>,
    /// What it did until it ended or failed.
    effects: Vec<Effect>,
    hashes: Hashes,
}

/// One contract class, ready to run.
struct Side {
    program: Program,
    runner: SierraCasmRunner,
    /// Whether each statement has machine code.
    code: Vec<bool>,
    entries: BTreeMap<(&'static str, Felt252), usize>,
    abi: Abi,
}

/// One entry point, ready to run.
struct Entry<'a> {
    side: &'a Side,
    function: &'a Function,
    reach: Reach,
    processor: CairoHintProcessor<'a>,
    context: PreparedStarknetContext,
}

impl Side {
    fn read(bytes: &[u8]) -> Result<Self> {
        let abi = Abi::read(&serde_json::from_slice(bytes).context("not a contract class")?);
        let class = crate::backend::read_class(bytes)?;
        let mut program = class.extract_sierra_program(false)?.program;
        let points = &class.entry_points_by_type;
        let mut entries = BTreeMap::new();
        for (kind, list) in [
            ("constructor", &points.constructor),
            ("external", &points.external),
            ("l1_handler", &points.l1_handler),
        ] {
            for point in list {
                ensure!(point.function_idx < program.funcs.len(), "entry point without a function");
                entries.insert((kind, Felt252::from(&point.selector)), point.function_idx);
            }
        }
        name_results(&mut program, entries.values().copied());
        let built =
            RunnableBuilder::new(program.clone(), Some(MetadataComputationConfig::default()))?;
        let places = &built.casm_program().debug_info.sierra_statement_info;
        let code = places.iter().map(|place| place.start_offset < place.end_offset).collect();
        let runner = SierraCasmRunner::new(
            program.clone(),
            Some(MetadataComputationConfig::default()),
            OrderedHashMap::default(),
            // Only to see which statements ran.
            Some(ProfilingInfoCollectionConfig {
                max_stack_trace_depth: 0,
                collect_scoped_sierra_statement_weights: false,
            }),
        )?;
        Ok(Self { program, runner, code, entries, abi })
    }

    fn entry(&self, kind: &str, selector: &Felt252) -> Result<Entry<'_>> {
        let found = self.entries.iter().find(|((k, s), _)| *k == kind && s == selector);
        let (_, index) = found.context("a class does not have this entry point")?;
        let function = &self.program.funcs[*index];
        let (processor, context) = self.runner.prepare_starknet_context(
            function,
            vec![Arg::Array(vec![])],
            Some(AVAILABLE_GAS),
            StarknetState::default(),
        )?;
        let reach = Reach::of(&self.program, *index, &self.code);
        Ok(Entry { side: self, function, reach, processor, context })
    }
}

/// The runner tells a panic from a result by the name of the type, which a class does not have.
fn name_results(program: &mut Program, entries: impl Iterator<Item = usize>) {
    let results: HashSet<_> =
        entries.flat_map(|i| &program.funcs[i].signature.ret_types).cloned().collect();
    for declaration in &mut program.type_declarations {
        if declaration.long_id.generic_id.0 == "Enum"
            && results.contains(&declaration.id)
            && let Some(GenericArg::UserType(name)) = declaration.long_id.generic_args.first_mut()
        {
            name.debug_name = Some("core::panics::PanicResult::".into());
        }
    }
}

impl Entry<'_> {
    /// Runs the entry point, and adds the answers that it needed to the input.
    fn run(&self, input: &mut Input, selector: Felt252, draw: &Draw) -> Run {
        let calldata = input.args.iter().flatten().map(|value| Arg::Value(*value)).collect();
        let mut user_args = self.processor.user_args.clone();
        let arrays = user_args.iter_mut().flatten().filter(|arg| matches!(arg, Arg::Array(_)));
        if let Some(arg) = arrays.last() {
            *arg = Arg::Array(calldata);
        }
        let inner = CairoHintProcessor {
            runner: Some(&self.side.runner),
            user_args,
            string_to_hint: self.processor.string_to_hint.clone(),
            starknet_state: StarknetState::default(),
            run_resources: RunResources::new(MAX_STEPS),
            syscalls_used_resources: StarknetExecutionResources::default(),
            no_temporary_segments: true,
            markers: vec![],
            panic_traceback: vec![],
        };
        let context = PreparedStarknetContext {
            hints_dict: self.context.hints_dict.clone(),
            bytecode: self.context.bytecode.clone(),
            builtins: self.context.builtins.clone(),
        };
        let mut host = Host {
            inner,
            input: input.clone(),
            selector,
            draw: draw.clone(),
            written: BTreeMap::new(),
            effects: vec![],
            hashes: Hashes::default(),
        };
        let result = catch_unwind(AssertUnwindSafe(|| {
            self.side.runner.run_function_with_prepared_starknet_context(
                self.function,
                &mut host,
                context,
            )
        }));
        let changed = host.changed();
        *input = host.input;
        let (effects, hashes) = (host.effects, host.hashes);
        let result = match result {
            Ok(Ok(result)) => Ok(result),
            Ok(Err(error)) if error.to_string().contains("no remaining steps") => {
                Err(format!("more than {MAX_STEPS} steps"))
            }
            Ok(Err(_)) => Err("the machine stopped".into()),
            Err(_) => Err("the runner stopped".into()),
        };
        let result = match result {
            Ok(result) => result,
            Err(why) => {
                return Run { outcome: Outcome::Unknown(why), ran: vec![], effects, hashes };
            }
        };
        let ran = result.profiling_info.iter().flat_map(|info| {
            info.sierra_statement_weights.iter_sorted().map(|(statement, _)| statement.0)
        });
        let ran = ran.collect();
        let outcome = match result.value {
            RunResultValue::Panic(data) if data.iter().any(|v| host::name(v) == "Out of gas") => {
                Outcome::Unknown("out of gas".into())
            }
            RunResultValue::Panic(data) => Outcome::Panicked(data),
            RunResultValue::Success(span) => match returned(&span, &result.memory) {
                Some(data) => Outcome::Returned(data, changed, effects.clone()),
                None => Outcome::Unknown("a result of an unknown form".into()),
            },
        };
        Run { outcome, ran, effects, hashes }
    }
}

/// The data between the two pointers of a span.
fn returned(span: &[Felt252], memory: &[Option<Felt252>]) -> Option<Vec<Felt252>> {
    let [start, end] = span else { return None };
    let at = |felt: &Felt252| usize::try_from(felt.to_biguint()).ok();
    memory.get(at(start)?..at(end)?)?.iter().copied().collect()
}

/// Whether a run ended because a stored value does not fit its type. No contract writes such a value,
/// so it does not matter which of two failures comes first.
fn misfit(outcome: &Outcome) -> bool {
    let Outcome::Panicked(data) = outcome else { return false };
    data.iter().map(host::name).any(|text| {
        (text.starts_with("Store") && text.contains(" - non "))
            || ["Non ContractAddress", "Non ClassHash", "Non StorageAddress"].contains(&&*text)
    })
}

/// The first thing that two outcomes disagree on.
fn difference(old: &Outcome, new: &Outcome) -> Option<String> {
    match (old, new) {
        (Outcome::Unknown(_), _) | (_, Outcome::Unknown(_)) => None,
        (Outcome::Panicked(_), Outcome::Panicked(_)) if misfit(old) || misfit(new) => None,
        _ if old == new => None,
        (Outcome::Panicked(_), Outcome::Panicked(_)) => Some(PANIC.into()),
        (
            Outcome::Returned(data, storage, effects),
            Outcome::Returned(new_data, new_storage, new_effects),
        ) => Some(if data != new_data {
            "the returned data".into()
        } else if storage == new_storage {
            in_effects(effects, new_effects).into()
        } else {
            let mut keys = storage.keys().chain(new_storage.keys());
            let key = keys.find(|key| storage.get(key) != new_storage.get(key));
            format!("the storage at {}", key.map(hex).unwrap_or_default())
        }),
        _ => Some("whether the call panics".into()),
    }
}

/// The first difference between two lists of effects.
fn in_effects(old: &[Effect], new: &[Effect]) -> &'static str {
    match old.iter().zip(new).find(|(old, new)| old != new) {
        Some((Effect::Call(old, _), Effect::Call(new, _))) if old == new => {
            "the storage that a called contract can see"
        }
        Some((Effect::Event(..), Effect::Event(..))) => "an event",
        Some((Effect::Message(..), Effect::Message(..))) => "a message to L1",
        Some((Effect::Call(..), Effect::Call(..))) => "a call",
        Some(_) => "the order of the effects",
        None => "the number of events, messages and calls",
    }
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
    /// Inputs on which both classes did the same.
    agreed: usize,
    /// Those on which both returned.
    returned: usize,
    /// How often both panicked with the same data.
    panics: BTreeMap<Vec<Felt252>, usize>,
    /// Those that came to the obstacle in the old and in the new class.
    reached: (usize, usize),
    unknown: BTreeMap<String, usize>,
}

/// The search for one entry point.
struct Search<'a> {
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
}

impl Search<'_> {
    fn draw(&self, input: &Input, seed: u64, wild: bool) -> Draw {
        let mut used = [input.field("caller"), input.field("contract")].concat();
        used.extend(input.info.get("account").into_iter().flatten());
        used.extend(input.args.iter().flatten().take(64));
        used.extend(input.storage.values().take(64));
        Draw { seed, wild, used, pool: Arc::clone(&self.pool) }
    }

    /// Runs both classes on one input, which gets all answers that they need.
    fn both(&self, input: &mut Input, draw: &Draw) -> (Run, Run) {
        let old = self.old.run(input, self.selector, draw);
        let new = self.new.run(input, self.selector, draw);
        (old, new)
    }

    /// The same difference or a larger one, with one answer for calls that differ. False if the difference
    /// needs different answers.
    fn join(&self, input: &mut Input) -> bool {
        let mut other = input.clone();
        for _ in 0..JOINED {
            let draw = self.draw(&other, 0, false);
            let (old, new) = self.both(&mut other, &draw);
            let Some(place) = parting(&old, &new) else { return true };
            if !place.apart(&other) {
                return true;
            }
            let joined = [false, true].into_iter().find_map(|from_new| {
                let mut next = other.clone();
                place.join(&mut next, from_new);
                let draw = self.draw(&next, 0, false);
                let (old, new) = self.both(&mut next, &draw);
                difference(&old.outcome, &new.outcome).map(|_| next)
            });
            let Some(next) = joined else { return false };
            other = next;
            input.clone_from(&other);
        }
        false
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
    fn fresh(&mut self, lost: bool) -> Input {
        let mut input = Input::default();
        for (name, range) in [("block_number", 1_000_000), ("block_timestamp", 100_000_000)] {
            let usual = input.field(name)[0];
            input.info.insert(name, vec![usual + Felt252::from(self.random.below(range))]);
        }
        if self.random.chance(10) {
            input.info.insert("caller", vec![Felt252::ZERO]);
        }
        if self.random.chance(20) {
            self.change(&mut input, "signature", Kind::List);
        }
        let fields: Vec<_> = fields().collect();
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
                7 => {
                    // A value that the entry point compares with may be an argument or in storage.
                    let stored = input.storage.values();
                    let values: Vec<_> =
                        stored.chain(input.args.iter().flatten()).copied().collect();
                    let value = self.random.pick(&values).unwrap_or_default();
                    let fields: Vec<_> = fields().collect();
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
        let fields: Vec<_> = fields().filter(|(_, kind)| single(kind)).collect();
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
        if self.kind != "constructor" {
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

    /// A simpler input with a difference of the same kind.
    fn simplify(&self, mut input: Input, what: &str) -> Input {
        let kind = |what: &str| what.split(" at ").next().map(str::to_owned);
        let mut left = SIMPLER;
        let mut attempt = |input: &mut Input, change: &dyn Fn(&mut Input)| {
            let mut other = input.clone();
            change(&mut other);
            if left == 0 || other == *input {
                return;
            }
            left -= 1;
            let draw = self.draw(&other, 0, false);
            let (old, new) = self.both(&mut other, &draw);
            if difference(&old.outcome, &new.outcome)
                .is_some_and(|other| kind(&other) == kind(what))
            {
                *input = other;
            }
        };
        attempt(&mut input, &|i| {
            i.storage.clear();
            i.answers.clear();
        });
        for key in input.storage.keys().copied().collect::<Vec<_>>() {
            attempt(&mut input, &|i| {
                i.storage.remove(&key);
            });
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
        let (Run { outcome: old, ran, .. }, Run { outcome: new, ran: ran_new, .. }) =
            self.both(input, draw);
        let what = difference(&old, &new);
        let nothing = match (&old, &new) {
            (Outcome::Unknown(why), _) | (_, Outcome::Unknown(why)) => Some(why.clone()),
            _ if what.is_some() || old == new => None,
            _ => Some("a stored value that does not fit its type".to_owned()),
        };
        if let Some(why) = nothing {
            *found.unknown.entry(why).or_default() += 1;
            return None;
        }
        // The obstacle of the proof is where a difference is most likely.
        let near = (
            self.near.0.is_some_and(|at| ran.contains(&at)),
            self.near.1.is_some_and(|at| ran_new.contains(&at)),
        );
        let mut fresh = false;
        for statement in ran {
            fresh |= found.seen.0.insert(statement);
        }
        for statement in ran_new {
            fresh |= found.seen.1.insert(statement);
        }
        if what.is_some() {
            return what;
        }
        found.agreed += 1;
        match old {
            Outcome::Panicked(data) => *found.panics.entry(data).or_default() += 1,
            _ => found.returned += 1,
        }
        found.reached.0 += usize::from(near.0);
        found.reached.1 += usize::from(near.1);
        let near = near.0 || near.1;
        if fresh || (near && found.near.len() < 20) {
            let list = if near { &mut found.near } else { &mut found.kept };
            list.push(input.clone());
            if list.len() <= SPECIAL {
                found.special.extend(self.special(input));
            }
        }
        None
    }

    fn run(mut self, limits: Limits) -> Value {
        let start = Instant::now();
        let mut found = Found::default();
        let mut runs = 0;
        let mut end = limits.inputs;
        let mut shown = Value::Null;
        while runs < end && start.elapsed() < limits.time {
            let kept = match self.random.below(10) {
                0..4 => &found.near,
                4..8 => &found.kept,
                _ => &vec![],
            };
            let special = if runs % 2 == 0 { found.special.pop_front() } else { None };
            let mut input = if let Some(input) = special {
                input
            } else if kept.is_empty() {
                self.fresh(self.near != (None, None) && found.near.is_empty() && runs >= 100)
            } else {
                // The newest inputs reach furthest.
                let n = kept.len();
                let back = self.random.below(n).min(self.random.below(n));
                let mut input = kept[n - 1 - back].clone();
                self.mutate(&mut input);
                input
            };
            let wild = self.kind != "constructor" && runs >= 8;
            let seed = self.random.next();
            let draw = self.draw(&input, seed, wild);
            runs += 1;
            if self.attempt(&mut input, &draw, &mut found).is_none() {
                continue;
            }
            let joined = self.join(&mut input);
            let Some(mut what) = self.again(&input) else {
                *found.unknown.entry(LOST.into()).or_default() += 1;
                continue;
            };
            // A call that fails in both classes matters less than one that ends well in one, and so does a
            // difference that needs two answers.
            if (what == PANIC || !joined) && !shown.is_null() {
                continue;
            }
            let mut input = self.simplify(input, &what);
            // A simpler input can have a simple answer for one of the calls only.
            let joined = self.join(&mut input);
            // Run it again without any answer that is not in the input.
            let mut again = input.clone();
            let draw = self.draw(&again, 0, false);
            let (old, new) = self.both(&mut again, &draw);
            if again == input
                && let Some(found_again) = difference(&old.outcome, &new.outcome)
            {
                what = found_again;
                shown = self.shown(&what, &input, old, new);
                if what != PANIC && joined {
                    break;
                }
                end = end.min(runs + LARGER);
                found.near.push(input);
                continue;
            }
            *found.unknown.entry(LOST.into()).or_default() += 1;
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

    /// What differs for this input, with answers for all calls.
    fn again(&self, input: &Input) -> Option<String> {
        let mut input = input.clone();
        let draw = self.draw(&input, 0, false);
        let (old, new) = self.both(&mut input, &draw);
        difference(&old.outcome, &new.outcome)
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
        let places = old.hashes.with(new.hashes).places(addresses.iter());
        json!({ "what": what, "input": self.show(input), "old": a, "new": b, "first": first,
            "places": places })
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
        let used = input.storage.iter().filter(|(_, value)| **value != Felt252::ZERO);
        let mut row = json!({
            "types": form.from,
            "arguments": args.collect::<Vec<_>>(),
            "calldata": input.args.iter().flatten().map(hex).collect::<Vec<_>>(),
            "storage": pairs(used),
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

fn hex(value: &Felt252) -> String {
    value.to_hex_string()
}

fn felts(values: &[Felt252]) -> Vec<String> {
    values.iter().map(hex).collect()
}

fn pairs<'a>(values: impl Iterator<Item = (&'a Felt252, &'a Felt252)>) -> Vec<[String; 2]> {
    values.map(|(key, value)| [hex(key), hex(value)]).collect()
}

fn outcome(outcome: &Outcome) -> Value {
    match outcome {
        Outcome::Unknown(why) => json!({ "ending": "unknown", "reason": why }),
        Outcome::Panicked(data) => json!({ "ending": "panic", "data": felts(data) }),
        Outcome::Returned(data, storage, effects) => {
            json!({ "ending": "return", "data": felts(data), "storage": pairs(storage.iter()),
                "effects": effects.iter().map(show_effect).collect::<Vec<_>>() })
        }
    }
}

fn show_effect(effect: &Effect) -> Value {
    match effect {
        Effect::Event(keys, data) => {
            json!({ "kind": "event", "keys": felts(keys), "data": felts(data) })
        }
        Effect::Message(to, data) => {
            json!({ "kind": "message", "to": hex(to), "data": felts(data) })
        }
        Effect::Call(call, storage) => json!({ "kind": call.kind,
            "target": hex(&call.target), "selector": hex(&call.selector),
            "calldata": felts(&call.calldata), "storage": pairs(storage.iter()) }),
    }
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
        let search = Search {
            old: old_entry,
            new: new_entry,
            kind,
            selector,
            near,
            forms,
            pool,
            random: Random(limits.seed),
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
