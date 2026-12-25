//! One run of an entry point, and what two runs disagree on.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

use anyhow::{Context, Result, ensure};
use cairo_lang_runnable_utils::builder::{EntryCodeConfig, RunnableBuilder};
use cairo_lang_runner::{
    Arg, CairoHintProcessor, PreparedStarknetContext, ProfilingInfoCollectionConfig,
    RunResultValue, SierraCasmRunner, StarknetExecutionResources, StarknetState,
};
use cairo_lang_sierra::program::{Function, GenericArg, Program};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::Felt252;
use cairo_vm::vm::runners::cairo_runner::RunResources;
use num_bigint::BigUint;
use serde_json::{Value, json};

use super::abi::Abi;
use super::draw::{Draw, power};
use super::host::{self, Call, Effect, Host, Input};
use super::observe::Log;
use super::places::Hashes;
use super::reach::Reach;
use super::sign::{Check, Functions, add};
use super::solve::{self, Seen, Test};
use crate::run::AVAILABLE_GAS;

/// Longer runs show nothing.
const MAX_STEPS: usize = 1_000_000;
/// The difference between two runs that both fail.
pub(super) const PANIC: &str = "the panic data";
/// The difference between a run that fails and one that does not.
const ENDING: &str = "whether the call panics";

/// What a run showed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    /// Returned data, storage that changed, and effects.
    Returned(Vec<Felt252>, BTreeMap<Felt252, Felt252>, Vec<Effect>),
    /// Panic data. Everything else is undone.
    Panicked(Vec<Felt252>),
    /// The run did not end, or ran out of gas.
    Unknown(String),
}

/// All about one run.
#[derive(Debug)]
pub(super) struct Run {
    pub(super) outcome: Outcome,
    /// The statements that ran.
    pub(super) ran: Vec<usize>,
    /// The places of the storage before the run that it read, in their order.
    pub(super) reads: Vec<Felt252>,
    /// The places that it wrote to until it ended or failed.
    pub(super) writes: Vec<Felt252>,
    /// What it did until it ended or failed.
    pub(super) effects: Vec<Effect>,
    pub(super) hashes: Hashes,
    /// The signatures that it checked.
    pub(super) checks: Vec<Check>,
    /// The differences that it compared with zero.
    pub(super) tests: Vec<Seen>,
    /// The questions to the network that it asked.
    pub(super) asked: Vec<Call>,
}

/// One contract class, ready to run.
pub(super) struct Side {
    program: Program,
    runner: SierraCasmRunner,
    /// Whether each statement has machine code.
    code: Vec<bool>,
    pub(super) entries: BTreeMap<(&'static str, Felt252), usize>,
    pub(super) abi: Abi,
    /// The functions that check a signature.
    signed: Functions,
    /// The tests for equality by their statement.
    tests: HashMap<usize, Vec<(usize, Test)>>,
    /// Words that the runner puts before the code, for each entry point.
    before: HashMap<usize, usize>,
}

/// One entry point, ready to run.
pub(super) struct Entry<'a> {
    side: &'a Side,
    function: &'a Function,
    pub(super) reach: Reach,
    processor: CairoHintProcessor<'a>,
    context: PreparedStarknetContext,
    /// Gets everything that the runs do, if somebody wants to know.
    pub(super) log: Option<Rc<RefCell<Log>>>,
}

impl Side {
    pub(super) fn read(bytes: &[u8]) -> Result<Self> {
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
        let signed = Functions::of(&program, &built);
        let tests = solve::tests(&program, built.casm_program());
        let mut before = HashMap::new();
        for &entry in entries.values() {
            let config = EntryCodeConfig::testing();
            let header = built.create_wrapper_info(&program.funcs[entry], config)?.header;
            before.insert(entry, header.iter().map(|word| word.body.op_size()).sum());
        }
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
        Ok(Self { program, runner, code, entries, abi, signed, tests, before })
    }

    /// What the function at this position can reach.
    pub(super) fn reach(&self, function: usize) -> Reach {
        Reach::of(&self.program, function, &self.code)
    }

    pub(super) fn entry(&self, kind: &str, selector: &Felt252) -> Result<Entry<'_>> {
        let found = self.entries.iter().find(|((k, s), _)| *k == kind && s == selector);
        let (_, index) = found.context("a class does not have this entry point")?;
        let function = &self.program.funcs[*index];
        let (processor, mut context) = self.runner.prepare_starknet_context(
            function,
            vec![Arg::Array(vec![])],
            Some(AVAILABLE_GAS),
            StarknetState::default(),
        )?;
        let reach = self.reach(*index);
        let before = *self.before.get(index).context("an entry point without a start")?;
        self.signed.watch(before, &mut context.hints_dict);
        for (at, test) in reach.statements.iter().filter_map(|at| self.tests.get(at)).flatten() {
            add(&mut context.hints_dict, before + at, test.code());
        }
        Ok(Entry { side: self, function, reach, processor, context, log: None })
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
    pub(super) fn run(&self, input: &mut Input, selector: Felt252, draw: &Draw) -> Run {
        let run = self.once(input, selector, draw);
        if let Some(log) = &self.log {
            log.borrow_mut().add(&run);
        }
        run
    }

    fn once(&self, input: &mut Input, selector: Felt252, draw: &Draw) -> Run {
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
            reads: vec![],
            effects: vec![],
            hashes: Hashes::default(),
            checks: vec![],
            tests: vec![],
            asked: vec![],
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
        let mut run = Run {
            outcome: Outcome::Unknown(String::new()),
            ran: vec![],
            reads: host.reads,
            writes: host.written.into_keys().collect(),
            effects: host.effects,
            hashes: host.hashes,
            checks: host.checks,
            tests: host.tests,
            asked: host.asked,
        };
        let result = match result {
            Ok(Ok(result)) => result,
            stopped => {
                let why = match stopped {
                    Ok(Err(error)) if error.to_string().contains("no remaining steps") => {
                        format!("more than {MAX_STEPS} steps")
                    }
                    Ok(_) => "the machine stopped".into(),
                    Err(_) => "the runner stopped".into(),
                };
                run.outcome = Outcome::Unknown(why);
                return run;
            }
        };
        let ran = result.profiling_info.iter().flat_map(|info| {
            info.sierra_statement_weights.iter_sorted().map(|(statement, _)| statement.0)
        });
        run.ran = ran.collect();
        run.outcome = match result.value {
            RunResultValue::Panic(data) if data.iter().any(|v| host::name(v) == "Out of gas") => {
                Outcome::Unknown("out of gas".into())
            }
            RunResultValue::Panic(data) => Outcome::Panicked(data),
            RunResultValue::Success(span) => match returned(&span, &result.memory) {
                Some(data) => Outcome::Returned(data, changed, run.effects.clone()),
                None => Outcome::Unknown("a result of an unknown form".into()),
            },
        };
        run
    }
}

/// The data between the two pointers of a span.
fn returned(span: &[Felt252], memory: &[Option<Felt252>]) -> Option<Vec<Felt252>> {
    let [start, end] = span else { return None };
    let at = |felt: &Felt252| usize::try_from(felt.to_biguint()).ok();
    memory.get(at(start)?..at(end)?)?.iter().copied().collect()
}

/// How a stored value has to change to fit the type that a run wanted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Misfit {
    /// It has more bits.
    Bits(u32),
    /// An enum does not have this variant.
    Variant,
}

impl Misfit {
    /// Why a run ended, if a stored value did not fit its type. The core library has these texts.
    pub(super) fn of(outcome: &Outcome) -> Option<Self> {
        let Outcome::Panicked(data) = outcome else { return None };
        data.iter().map(host::name).find_map(|text| {
            if let Some((_, wanted)) =
                text.split_once(" - non ").filter(|_| text.starts_with("Store"))
            {
                let start = wanted.find(|c: char| c.is_ascii_digit())?;
                let size: u32 = wanted[start..].parse().ok()?;
                return Some(Self::Bits(match &wanted[..start] {
                    "u" => size,
                    "i" => size - 1,
                    _ => 8 * size,
                }));
            }
            match text.as_str() {
                "Non ContractAddress" | "Non ClassHash" | "Non StorageAddress" => {
                    Some(Self::Bits(251))
                }
                "Unknown enum indicator:" | "Incorrect index:" => Some(Self::Variant),
                _ => None,
            }
        })
    }

    /// The smallest number that does not fit.
    pub(super) fn smallest(self) -> Option<Felt252> {
        match self {
            Self::Bits(bits) => Some(Felt252::from(power(bits))),
            Self::Variant => None,
        }
    }

    /// A value that may fit, or nothing if this is not the reason.
    pub(super) fn repair(self, value: Felt252) -> Option<Felt252> {
        let number = value.to_biguint();
        let other = match self {
            Self::Bits(bits) => number.clone() % power(bits),
            // The number of variants is not known, but it is small.
            Self::Variant if number > BigUint::from(4u8) => number.clone() % 5u8,
            Self::Variant if number > BigUint::ZERO => number.clone() - 1u8,
            Self::Variant => return None,
        };
        (other != number).then(|| Felt252::from(other))
    }
}

/// The first thing that two outcomes disagree on.
pub(super) fn difference(old: &Outcome, new: &Outcome) -> Option<String> {
    match (old, new) {
        (Outcome::Unknown(_), _) | (_, Outcome::Unknown(_)) => None,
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
        _ => Some(ENDING.into()),
    }
}

/// The part of the state or of the answer that differs, without an address.
pub(super) fn part(what: &str) -> &str {
    what.split(" at ").next().unwrap_or(what)
}

/// The same in the words of a reader. It matters which version refuses a call that the other one accepts.
pub(super) fn kind(what: &str, old: &Outcome) -> String {
    match (what, old) {
        (ENDING, Outcome::Panicked(_)) => "only the old version fails",
        (ENDING, _) => "only the new version fails",
        (PANIC, _) => "both fail, with other panic data",
        _ => part(what),
    }
    .to_owned()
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

pub(super) fn hex(value: &Felt252) -> String {
    value.to_hex_string()
}

pub(super) fn felts(values: &[Felt252]) -> Vec<String> {
    values.iter().map(hex).collect()
}

pub(super) fn pairs<'a>(
    values: impl Iterator<Item = (&'a Felt252, &'a Felt252)>,
) -> Vec<[String; 2]> {
    values.map(|(key, value)| [hex(key), hex(value)]).collect()
}

pub(super) fn outcome(outcome: &Outcome) -> Value {
    match outcome {
        Outcome::Unknown(why) => json!({ "ending": "unknown", "reason": why }),
        Outcome::Panicked(data) => json!({ "ending": "panic", "data": felts(data) }),
        Outcome::Returned(data, storage, effects) => {
            json!({ "ending": "return", "data": felts(data), "storage": pairs(storage.iter()),
                "effects": effects.iter().map(show_effect).collect::<Vec<_>>() })
        }
    }
}

pub(super) fn show_effect(effect: &Effect) -> Value {
    match effect {
        Effect::Event(keys, data) => {
            json!({ "kind": "event", "keys": felts(keys), "data": felts(data) })
        }
        Effect::Message(to, data) => {
            json!({ "kind": "message", "to": hex(to), "data": felts(data) })
        }
        Effect::Call(call, storage) => json!({ "kind": call.kind,
            "target": hex(&call.target), "selector": hex(&call.selector),
            "calldata": felts(&call.calldata), "storage": storage.as_ref().map(|storage| pairs(storage.iter())) }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_that_does_not_fit_its_type_is_repaired() {
        let ended = |text: &str| {
            Misfit::of(&Outcome::Panicked(vec![Felt252::from_bytes_be_slice(text.as_bytes())]))
        };
        let wide = Felt252::from(power(200) + 7u8);
        for (text, bits) in [
            ("StoreU128 - non u128", 128),
            ("StoreI8 - non i8", 7),
            ("StoreEthAddress - non u160", 160),
            ("StoreBytes31 - non bytes31", 248),
            ("Non ClassHash", 251),
        ] {
            assert_eq!(ended(text), Some(Misfit::Bits(bits)), "{text}");
            let repaired = Misfit::Bits(bits).repair(wide);
            assert_eq!(repaired, (bits < 200).then(|| Felt252::from(7)), "{text}");
        }
        assert_eq!(ended("Store is closed"), None);
        // Any number of variants is found in a few steps.
        let mut index = wide;
        assert_eq!(ended("Incorrect index:"), ended("Unknown enum indicator:"));
        while let Some(next) =
            ended("Unknown enum indicator:").and_then(|misfit| misfit.repair(index))
        {
            assert!(next < Felt252::from(5) && next != index);
            index = next;
        }
        assert_eq!(index, Felt252::ZERO);
    }
}
