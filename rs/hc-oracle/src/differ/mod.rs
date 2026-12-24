//! The search for an input on which two contract classes behave differently.
//!
//! Both classes run on the official runner with the same arguments, storage, answers of other
//! contracts and execution info. A difference is reported only for an input that both runs end on,
//! and only after running it again. What counts is what others can see: the result or the panic,
//! the changed storage, and the events, messages and calls in their order, with the storage that a
//! called contract can see. Gas does not count, and a run without enough gas shows nothing.

mod abi;
mod draw;
mod host;

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail, ensure};
use cairo_lang_runner::{
    Arg, CairoHintProcessor, PreparedStarknetContext, ProfilingInfoCollectionConfig,
    RunResultValue, SierraCasmRunner, StarknetExecutionResources, StarknetState,
};
use cairo_lang_sierra::program::{Function, GenericArg, Program};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_starknet_classes::contract_class::ContractClass;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::Felt252;
use cairo_vm::vm::runners::cairo_runner::RunResources;
use serde_json::{Value, json};

use self::abi::{Abi, Param};
use self::draw::{Draw, Pool, Random};
use self::host::{Answer, Effect, Host, Input};
use crate::run::AVAILABLE_GAS;

/// Format of the report.
pub const FORMAT: &str = "hc-meta/class-differ/v1";
/// Longer runs show nothing.
const MAX_STEPS: usize = 1_000_000;
/// The difference between two runs that both fail.
const PANIC: &str = "the panic data";
/// Inputs that may be spent on a larger difference than that.
const LARGER: usize = 500;
/// Runs that may be spent on a simpler input.
const SIMPLER: usize = 200;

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

/// One contract class, ready to run.
struct Side {
    program: Program,
    runner: SierraCasmRunner,
    entries: BTreeMap<(&'static str, Felt252), usize>,
    abi: Abi,
}

/// One entry point, ready to run.
struct Entry<'a> {
    side: &'a Side,
    function: &'a Function,
    processor: CairoHintProcessor<'a>,
    context: PreparedStarknetContext,
}

impl Side {
    fn read(bytes: &[u8]) -> Result<Self> {
        let mut raw: Value = serde_json::from_slice(bytes).context("not a contract class")?;
        let abi = Abi::read(&raw);
        // The network gives the ABI as text, which the official reader does not take.
        raw["abi"] = Value::Null;
        let class: ContractClass = serde_json::from_value(raw).context("not a contract class")?;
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
        Ok(Self { program, runner, entries, abi })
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
        Ok(Entry { side: self, function, processor, context })
    }

    fn constants(&self) -> BTreeSet<Felt252> {
        let types = self.program.type_declarations.iter().map(|d| &d.long_id.generic_args);
        let libfuncs = self.program.libfunc_declarations.iter().map(|d| &d.long_id.generic_args);
        let values = types.chain(libfuncs).flatten();
        values
            .filter_map(
                |arg| if let GenericArg::Value(n) = arg { Some(Felt252::from(n)) } else { None },
            )
            .collect()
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
    /// Runs the entry point, and adds the answers that it needed to the input. The second result
    /// has the statements that ran.
    fn run(&self, input: &mut Input, selector: Felt252, draw: &Draw) -> (Outcome, Vec<usize>) {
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
        let result = match result {
            Ok(Ok(result)) => result,
            Ok(Err(error)) if error.to_string().contains("no remaining steps") => {
                return (Outcome::Unknown(format!("more than {MAX_STEPS} steps")), vec![]);
            }
            Ok(Err(_)) => return (Outcome::Unknown("the machine stopped".into()), vec![]),
            Err(_) => return (Outcome::Unknown("the runner stopped".into()), vec![]),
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
                Some(data) => Outcome::Returned(data, changed, host.effects),
                None => Outcome::Unknown("a result of an unknown form".into()),
            },
        };
        (outcome, ran)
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

/// The simplest input.
fn plain() -> Input {
    Input {
        caller: Felt252::from(0xca11),
        contract: Felt252::from(0xc0de),
        block: Felt252::from(1000),
        time: Felt252::from(1_700_000_000),
        version: Felt252::from(3),
        ..Input::default()
    }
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
    agreed: usize,
    unknown: BTreeMap<String, usize>,
}

impl Found {
    fn report(&self, inputs: usize, difference: &Value) -> Value {
        json!({ "inputs": inputs, "agreed": self.agreed, "unknown": self.unknown,
            "reached_obstacle": !self.near.is_empty(), "difference": difference })
    }
}

/// The search for one entry point.
struct Search<'a> {
    old: Entry<'a>,
    new: Entry<'a>,
    kind: &'a str,
    selector: Felt252,
    near: (usize, usize),
    abi: &'a Abi,
    /// Nothing if the ABI does not have the entry point.
    params: Option<Vec<Param>>,
    pool: Arc<Pool>,
    random: Random,
}

impl Search<'_> {
    fn draw(&self, input: &Input, seed: u64, wild: bool) -> Draw {
        let mut used = vec![input.caller, input.contract];
        used.extend(input.args.iter().flatten().take(64));
        used.extend(input.storage.values().take(64));
        Draw { seed, wild, used, pool: Arc::clone(&self.pool) }
    }

    /// Runs both classes on one input, which gets all answers that they need.
    fn both(&self, input: &mut Input, draw: &Draw) -> (Outcome, Outcome) {
        let (old, _) = self.old.run(input, self.selector, draw);
        let (new, _) = self.new.run(input, self.selector, draw);
        (old, new)
    }

    fn fresh(&mut self) -> Input {
        let mut input = plain();
        input.block += Felt252::from(self.random.below(1_000_000));
        input.time += Felt252::from(self.random.below(100_000_000));
        if self.random.chance(10) {
            input.caller = Felt252::ZERO;
        }
        if self.random.chance(20) {
            let draw = self.draw(&input, 0, true);
            input.signature = (0..3).map(|_| draw.value(&mut self.random)).collect();
        }
        let Some(params) = &self.params else {
            for _ in 0..self.random.below(6) {
                let draw = self.draw(&input, 0, true);
                input.args.push(vec![draw.value(&mut self.random)]);
            }
            return input;
        };
        for param in params {
            let draw = self.draw(&input, 0, true);
            input.args.push(self.abi.value(&param.ty, &draw, &mut self.random));
        }
        if self.random.chance(5) {
            // Calldata of the wrong length.
            if self.random.chance(50) || input.args.is_empty() {
                input.args.push(vec![Felt252::ONE]);
            } else {
                input.args.pop();
            }
        }
        input
    }

    /// Changes one or two things of an input that did something new.
    fn mutate(&mut self, input: &mut Input) {
        for _ in 0..=self.random.below(2) {
            let draw = self.draw(input, 0, true);
            let random = &mut self.random;
            let params = self.params.as_deref().unwrap_or_default();
            match random.below(8) {
                0 | 1 if !params.is_empty() => {
                    let i = random.below(params.len());
                    let value = self.abi.value(&params[i].ty, &draw, random);
                    if let Some(arg) = input.args.get_mut(i) {
                        *arg = value;
                    }
                }
                2 => {
                    let felts: usize = input.args.iter().map(Vec::len).sum();
                    let at = random.below(felts);
                    if let Some(felt) = input.args.iter_mut().flatten().nth(at) {
                        *felt = draw.value(random);
                    }
                }
                3..6 if !input.storage.is_empty() => {
                    let at = random.below(input.storage.len());
                    if let Some(value) = input.storage.values_mut().nth(at) {
                        *value = draw.value(random);
                    }
                }
                6 if !input.answers.is_empty() => {
                    let at = random.below(input.answers.len());
                    if let Some(answer) = input.answers.values_mut().nth(at) {
                        let fails = random.chance(10);
                        let length = random.below(4);
                        let data = (0..length).map(|_| draw.value(random)).collect();
                        *answer = Answer { fails, data };
                    }
                }
                7 => {
                    let stored = input.storage.values();
                    let values: Vec<_> =
                        stored.chain(input.args.iter().flatten()).copied().collect();
                    let value = random.pick(&values).unwrap_or_default().to_biguint();
                    let number = Felt252::from(&value % draw::power(64) + random.below(3));
                    match random.below(3) {
                        0 => input.caller = Felt252::from(value % draw::power(251)),
                        1 => input.time = number,
                        _ => input.block = number,
                    }
                }
                _ => {}
            }
        }
        if self.kind == "constructor" {
            input.storage.clear();
        }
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
            if difference(&old, &new).is_some_and(|other| kind(&other) == kind(what)) {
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
        attempt(&mut input, &|i| i.signature.clear());
        attempt(&mut input, &|i| i.caller = plain().caller);
        attempt(&mut input, &|i| i.block = plain().block);
        attempt(&mut input, &|i| i.time = plain().time);
        for (at, param) in self.params.iter().flatten().enumerate() {
            let simplest = self.abi.simplest(&param.ty);
            attempt(&mut input, &|i| {
                if let Some(arg) = i.args.get_mut(at) {
                    arg.clone_from(&simplest);
                }
            });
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
        let (old, ran) = self.old.run(input, self.selector, draw);
        let (new, ran_new) = self.new.run(input, self.selector, draw);
        if let Some(what) = difference(&old, &new) {
            return Some(what);
        }
        for outcome in [&old, &new] {
            if let Outcome::Unknown(why) = outcome {
                *found.unknown.entry(why.clone()).or_default() += 1;
                return None;
            }
        }
        if old != new {
            *found
                .unknown
                .entry("a stored value that does not fit its type".into())
                .or_default() += 1;
            return None;
        }
        found.agreed += 1;
        // The obstacle of the proof is where a difference is most likely.
        let near = ran.contains(&self.near.0) || ran_new.contains(&self.near.1);
        let mut fresh = false;
        for statement in ran {
            fresh |= found.seen.0.insert(statement);
        }
        for statement in ran_new {
            fresh |= found.seen.1.insert(statement);
        }
        if fresh || (near && found.near.len() < 20) {
            if near { &mut found.near } else { &mut found.kept }.push(input.clone());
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
            let mut input = if kept.is_empty() {
                self.fresh()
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
            let Some(what) = self.attempt(&mut input, &draw, &mut found) else { continue };
            if what == PANIC && !shown.is_null() {
                continue;
            }
            let input = self.simplify(input, &what);
            // Run it again without any answer that is not in the input.
            let mut again = input.clone();
            let draw = self.draw(&again, 0, false);
            let (old, new) = self.both(&mut again, &draw);
            if again == input
                && let Some(what) = difference(&old, &new)
            {
                shown = json!({ "what": what, "input": self.show(&input),
                    "old": outcome(&old), "new": outcome(&new) });
                if what != PANIC {
                    break;
                }
                // A call that fails in both classes matters less than one that ends well in one.
                end = end.min(runs + LARGER);
                found.near.push(input);
                continue;
            }
            *found.unknown.entry("a difference that did not come back".into()).or_default() += 1;
        }
        let ended_by = match () {
            () if !shown.is_null() => "difference",
            () if runs >= end => "inputs",
            () => "time",
        };
        let mut report = found.report(runs, &shown);
        report["ended_by"] = json!(ended_by);
        report
    }

    fn show(&self, input: &Input) -> Value {
        let params = self.params.as_deref().unwrap_or_default();
        let args = input.args.iter().enumerate().map(|(i, value)| match params.get(i) {
            Some(param) => json!({ "name": param.name, "type": param.ty, "felts": felts(value) }),
            None => json!({ "name": null, "type": null, "felts": felts(value) }),
        });
        let answers = input.answers.iter().map(|(call, answer)| {
            json!({ "kind": call.kind, "target": hex(&call.target), "selector": hex(&call.selector),
                "calldata": felts(&call.calldata), "fails": answer.fails, "data": felts(&answer.data) })
        });
        let used = input.storage.iter().filter(|(_, value)| **value != Felt252::ZERO);
        json!({
            "arguments": args.collect::<Vec<_>>(),
            "calldata": input.args.iter().flatten().map(hex).collect::<Vec<_>>(),
            "storage": pairs(used),
            "answers": answers.collect::<Vec<_>>(),
            "caller": hex(&input.caller), "contract": hex(&input.contract),
            "block_number": hex(&input.block), "block_timestamp": hex(&input.time),
            "transaction_version": hex(&input.version), "signature": felts(&input.signature),
        })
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
            let effects = effects.iter().map(|effect| match effect {
                Effect::Event(keys, data) => {
                    json!({ "kind": "event", "keys": felts(keys), "data": felts(data) })
                }
                Effect::Message(to, data) => {
                    json!({ "kind": "message", "to": hex(to), "data": felts(data) })
                }
                Effect::Call(call, storage) => json!({ "kind": call.kind,
                    "target": hex(&call.target), "selector": hex(&call.selector),
                    "calldata": felts(&call.calldata), "storage": pairs(storage.iter()) }),
                Effect::Other(name, data) => json!({ "kind": name, "data": felts(data) }),
            });
            json!({ "ending": "return", "data": felts(data), "storage": pairs(storage.iter()),
                "effects": effects.collect::<Vec<_>>() })
        }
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
    pub near: (usize, usize),
}

/// Search for inputs on which two classes differ.
pub fn search(old: &[u8], new: &[u8], targets: &[Target], limits: Limits) -> Result<Value> {
    let (old, new) = (Side::read(old).context("old class")?, Side::read(new).context("new class")?);
    let (a, b) = (old.constants(), new.constants());
    let pool = Arc::new(Pool {
        constants: a.union(&b).copied().collect(),
        changed: a.symmetric_difference(&b).copied().collect(),
    });
    let mut rows = Vec::new();
    for Target { kind, selector: text, near } in targets {
        let Ok(selector) = Felt252::from_hex(text) else { bail!("{text} is not a selector") };
        let abi = if new.abi.function(&selector).is_some() { &new.abi } else { &old.abi };
        let search = Search {
            old: old.entry(kind, &selector).with_context(|| format!("old class, {kind} {text}"))?,
            new: new.entry(kind, &selector).with_context(|| format!("new class, {kind} {text}"))?,
            kind,
            selector,
            near: *near,
            abi,
            params: abi.function(&selector).map(|(_, params)| params.clone()),
            pool: Arc::clone(&pool),
            random: Random(limits.seed),
        };
        let mut row = search.run(limits);
        row["kind"] = json!(kind);
        row["selector"] = json!(text);
        rows.push(row);
    }
    Ok(
        json!({ "format": FORMAT, "runner": format!("cairo-lang-runner {}", crate::UPSTREAM_VERSION),
        "seed": limits.seed, "entry_points": rows }),
    )
}
