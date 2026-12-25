//! The network that a run of an entry point sees, and what the run does to it.
//!
//! The official hint processor executes everything except the system calls that depend on other
//! state: storage, the execution info, block hashes and everything about other contracts and classes.
//! Their answers are part of the input, so that two classes run in the same state. An answer that the
//! input does not have yet is drawn from a hash of the question and of the seed, and written into the
//! input.

use std::any::Any;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use cairo_lang_casm::hints::{Hint, StarknetHint};
use cairo_lang_runner::casm_run::{
    MemBuffer, StarknetHintProcessor, StarknetState, extract_relocatable,
};
use cairo_lang_runner::{CairoHintProcessor, StarknetExecutionResources};
use cairo_vm::Felt252;
use cairo_vm::hint_processor::hint_processor_definition::{HintProcessorLogic, HintReference};
use cairo_vm::serde::deserialize_program::ApTracking;
use cairo_vm::types::exec_scope::ExecutionScopes;
use cairo_vm::types::relocatable::Relocatable;
use cairo_vm::vm::errors::hint_errors::HintError;
use cairo_vm::vm::errors::vm_errors::VirtualMachineError;
use cairo_vm::vm::runners::cairo_runner::{ResourceTracker, RunResources};
use cairo_vm::vm::vm_core::VirtualMachine;

use super::draw::Draw;
use super::places::Hashes;
use super::sign::{Check, Watch};
use super::solve::{Seen, Test};
use super::state::Step;

/// The values that a field of the execution info can have.
#[derive(Clone, Copy, Debug)]
pub(super) enum Kind {
    /// Any felt.
    Felt,
    /// An address.
    Address,
    /// A number below this power of two.
    Bits(u32),
    /// Any number of felts.
    List,
    /// Resource, amount and price, any number of times.
    Bounds,
}

/// Tests of one run that are kept.
const TESTS: usize = 4096;

/// Fields of the block, in the order of the execution info.
const BLOCK: [(&str, Kind); 3] = [
    ("block_number", Kind::Bits(64)),
    ("block_timestamp", Kind::Bits(64)),
    ("sequencer", Kind::Address),
];

/// Fields of the transaction, in the order of the newest execution info.
const TRANSACTION: [(&str, Kind); 14] = [
    ("transaction_version", Kind::Felt),
    ("account", Kind::Address),
    ("max_fee", Kind::Bits(128)),
    ("signature", Kind::List),
    ("transaction_hash", Kind::Felt),
    ("chain_id", Kind::Felt),
    ("nonce", Kind::Felt),
    ("resource_bounds", Kind::Bounds),
    ("tip", Kind::Bits(128)),
    ("paymaster_data", Kind::List),
    ("nonce_data_availability_mode", Kind::Bits(32)),
    ("fee_data_availability_mode", Kind::Bits(32)),
    ("account_deployment_data", Kind::List),
    ("proof_facts", Kind::List),
];

/// All fields that the search can choose. Only the selector is missing, which belongs to the call.
pub(super) fn fields() -> impl Iterator<Item = (&'static str, Kind)> {
    let call = [("caller", Kind::Address), ("contract", Kind::Address)];
    call.into_iter().chain(BLOCK).chain(TRANSACTION)
}

/// A question to the network, by which its answer is looked up.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Call {
    /// `call`, `library call`, `deployment`, `class replacement`, `block hash` or `class hash`.
    pub kind: &'static str,
    /// Contract address, class hash or block number.
    pub target: Felt252,
    /// Entry point selector, or 0.
    pub selector: Felt252,
    /// Arguments.
    pub calldata: Vec<Felt252>,
}

/// What the network or another contract answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    /// The call fails, and `data` is the reason.
    pub fails: bool,
    /// Returned data. For a deployment the new address comes first.
    pub data: Vec<Felt252>,
}

/// One input of an entry point: everything that its behaviour can depend on, except the gas.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Input {
    /// Arguments by position. Their felts one after the other are the calldata.
    pub args: Vec<Vec<Felt252>>,
    /// Position of the list of parameters that the arguments follow.
    pub form: usize,
    /// Storage before the run, for all addresses that a run asked for.
    pub storage: BTreeMap<Felt252, Felt252>,
    /// Answers of the network, for all calls that a run made.
    pub answers: BTreeMap<Call, Answer>,
    /// Fields of the execution info that do not have their usual value.
    pub info: BTreeMap<&'static str, Vec<Felt252>>,
    /// The calls of the old version that make this storage. None if the search chose it.
    pub(super) before: Option<Arc<Vec<Step>>>,
}

impl Input {
    /// Puts another caller in the place of one, also where its address is an argument.
    pub(super) fn rename(&mut self, old: Felt252, new: Felt252) {
        if self.field("caller") == [old] {
            self.info.insert("caller", vec![new]);
        }
        let change = |felts: &mut Vec<Felt252>| {
            felts.iter_mut().filter(|felt| **felt == old).for_each(|felt| *felt = new);
        };
        self.args.iter_mut().for_each(change);
        let answers =
            std::mem::take(&mut self.answers).into_iter().map(|(mut call, mut answer)| {
                change(&mut call.calldata);
                change(&mut answer.data);
                (call, answer)
            });
        self.answers = answers.collect();
    }

    /// A field of the execution info.
    pub(super) fn field(&self, name: &str) -> Vec<Felt252> {
        if let Some(value) = self.info.get(name) {
            return value.clone();
        }
        let usual: u64 = match name {
            "caller" => 0xca11,
            // Most calls come straight from the account.
            "account" => return self.field("caller"),
            "contract" => 0xc0de,
            "block_number" => 1000,
            "block_timestamp" => 1_700_000_000,
            "sequencer" => 0x5e9,
            "transaction_version" => 3,
            "transaction_hash" => 0x7a5,
            // The text SN_MAIN.
            "chain_id" => 0x0053_4e5f_4d41_494e,
            _ => match fields().find(|(field, _)| *field == name) {
                Some((_, Kind::List | Kind::Bounds)) => return vec![],
                _ => 0,
            },
        };
        vec![Felt252::from(usual)]
    }
}

/// The kind of a class replacement.
const REPLACEMENT: &str = "class replacement";

/// Something that others can see, in the order in which it happens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effect {
    /// An event with its keys and data.
    Event(Vec<Felt252>, Vec<Felt252>),
    /// A message to the address on L1.
    Message(Felt252, Vec<Felt252>),
    /// A call or a deployment, with the storage that the run had changed by then. The called contract can see it.
    /// A class replacement has none, because it runs no code of another contract.
    Call(Call, Option<BTreeMap<Felt252, Felt252>>),
}

/// The hint processor of one run.
#[allow(missing_debug_implementations)] // The official processor has no `Debug`.
pub(super) struct Host<'a> {
    pub(super) inner: CairoHintProcessor<'a>,
    pub(super) input: Input,
    pub(super) selector: Felt252,
    pub(super) draw: Draw,
    /// Values written by the run.
    pub(super) written: BTreeMap<Felt252, Felt252>,
    /// Places of the storage before the run that it read, in their order.
    pub(super) reads: Vec<Felt252>,
    pub(super) effects: Vec<Effect>,
    /// Hashes that the run has made before it used the storage.
    pub(super) hashes: Hashes,
    /// Signatures that it checked.
    pub(super) checks: Vec<Check>,
    /// The differences that it compared with zero.
    pub(super) tests: Vec<Seen>,
    /// Questions that it asked, in their order.
    pub(super) asked: Vec<Call>,
}

impl Host<'_> {
    /// Storage that differs from the one before the run.
    pub(super) fn changed(&self) -> BTreeMap<Felt252, Felt252> {
        let before = |key| self.input.storage.get(key).copied().unwrap_or_default();
        self.written.iter().filter(|(k, v)| before(*k) != **v).map(|(k, v)| (*k, *v)).collect()
    }

    fn read(&mut self, key: Felt252) -> Felt252 {
        if let Some(value) = self.written.get(&key) {
            return *value;
        }
        self.reads.push(key);
        self.before(key)
    }

    /// The value before the run.
    fn before(&mut self, key: Felt252) -> Felt252 {
        let draw = &self.draw;
        *self.input.storage.entry(key).or_insert_with(|| draw.stored(&key))
    }

    /// The answer to a question. Others can see one that has an `effect`. If it runs their code, they see the
    /// storage by then, too.
    fn ask(&mut self, call: Call, effect: bool) -> Answer {
        let draw = &self.draw;
        let answer = self.input.answers.entry(call.clone()).or_insert_with(|| draw.answer(&call));
        let answer = answer.clone();
        self.asked.push(call.clone());
        if effect {
            let storage = (call.kind != REPLACEMENT).then(|| self.changed());
            self.effects.push(Effect::Call(call, storage));
        }
        answer
    }

    /// Whether this system call was answered here.
    fn answer(&mut self, vm: &mut VirtualMachine, at: Relocatable) -> Result<bool, HintError> {
        let mut buffer = MemBuffer::new(vm, at);
        let name = name(&*buffer.next_felt252()?);
        let gas = *buffer.next_felt252()?;
        if name.starts_with("Storage") {
            self.hashes.read(buffer_vm(&mut buffer));
        }
        // Only one address domain exists. The official processor refuses the others.
        if name.starts_with("Storage") && *buffer.next_felt252()? != Felt252::ZERO {
            return Ok(false);
        }
        match name.as_str() {
            "StorageRead" => {
                let key = *buffer.next_felt252()?;
                let value = self.read(key);
                buffer.write_data([gas, Felt252::ZERO, value].into_iter())?;
            }
            "StorageWrite" => {
                let key = *buffer.next_felt252()?;
                let value = *buffer.next_felt252()?;
                // The old value is part of the input, because a change is relative to it.
                self.before(key);
                self.written.insert(key, value);
                buffer.write_data([gas, Felt252::ZERO].into_iter())?;
            }
            "CallContract" | "LibraryCall" => {
                let target = *buffer.next_felt252()?;
                let selector = *buffer.next_felt252()?;
                let calldata = buffer.next_arr()?;
                let kind = if name == "CallContract" { "call" } else { "library call" };
                let answer = self.ask(Call { kind, target, selector, calldata }, true);
                buffer.write_data([gas, Felt252::from(answer.fails)].into_iter())?;
                buffer.write_arr(answer.data.into_iter())?;
            }
            "Deploy" => {
                let target = *buffer.next_felt252()?;
                let mut calldata = vec![*buffer.next_felt252()?];
                calldata.extend(buffer.next_arr()?);
                calldata.push(*buffer.next_felt252()?);
                let call = Call { kind: "deployment", target, selector: Felt252::ZERO, calldata };
                let mut answer = self.ask(call, true);
                buffer.write_data([gas, Felt252::from(answer.fails)].into_iter())?;
                if !answer.fails {
                    let address = answer.data.first().copied().unwrap_or_default();
                    buffer.write(address)?;
                    answer.data = answer.data.split_off(1.min(answer.data.len()));
                }
                buffer.write_arr(answer.data.into_iter())?;
            }
            "ReplaceClass" | "GetBlockHash" | "GetClassHashAt" => {
                let target = *buffer.next_felt252()?;
                let kind = match name.as_str() {
                    "ReplaceClass" => REPLACEMENT,
                    "GetBlockHash" => "block hash",
                    _ => "class hash",
                };
                let call = Call { kind, target, selector: Felt252::ZERO, calldata: vec![] };
                let answer = self.ask(call, name == "ReplaceClass");
                buffer.write_data([gas, Felt252::from(answer.fails)].into_iter())?;
                if answer.fails {
                    buffer.write_arr(answer.data.into_iter())?;
                } else if name != "ReplaceClass" {
                    buffer.write(answer.data.first().copied().unwrap_or_default())?;
                }
            }
            "GetExecutionInfo" => {
                let info = self.info(buffer_vm(&mut buffer))?;
                buffer.write_data([gas, Felt252::ZERO].into_iter())?;
                buffer.write(info)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// Writes the execution info in the layout of the newest version, which starts with the older ones.
    fn info(&self, vm: &mut VirtualMachine) -> Result<Relocatable, HintError> {
        let input = &self.input;
        let mut out = MemBuffer::new_segment(vm);
        // The lists come first. The transaction has the two ends of each one.
        let mut lists = BTreeMap::new();
        for (name, kind) in TRANSACTION {
            if matches!(kind, Kind::List | Kind::Bounds) {
                let start = out.ptr;
                out.write_data(input.field(name).into_iter())?;
                lists.insert(name, (start, out.ptr));
            }
        }
        let tx = out.ptr;
        for (name, _) in TRANSACTION {
            if let Some((start, end)) = lists.get(name) {
                out.write(*start)?;
                out.write(*end)?;
            } else {
                out.write_data(input.field(name).into_iter())?;
            }
        }
        let block = out.ptr;
        for (name, _) in BLOCK {
            out.write_data(input.field(name).into_iter())?;
        }
        let info = out.ptr;
        out.write(block)?;
        out.write(tx)?;
        out.write_data(input.field("caller").into_iter())?;
        out.write_data(input.field("contract").into_iter())?;
        out.write(self.selector)?;
        Ok(info)
    }

    /// Records a system call that the official processor answers.
    fn record(&mut self, vm: &mut VirtualMachine, at: Relocatable) -> Result<(), HintError> {
        let mut buffer = MemBuffer::new(vm, at);
        let name = name(&*buffer.next_felt252()?);
        buffer.next_felt252()?;
        let effect = match name.as_str() {
            "EmitEvent" => Effect::Event(buffer.next_arr()?, buffer.next_arr()?),
            "SendMessageToL1" => {
                let to = *buffer.next_felt252()?;
                Effect::Message(to, buffer.next_arr()?)
            }
            _ => return Ok(()),
        };
        self.effects.push(effect);
        Ok(())
    }
}

fn buffer_vm<'b>(buffer: &'b mut MemBuffer<'_>) -> &'b mut VirtualMachine {
    use cairo_lang_runner::casm_run::VMWrapper;
    buffer.vm()
}

/// A short string, such as the name of a system call.
pub(super) fn name(felt: &Felt252) -> String {
    let bytes = felt.to_bytes_be();
    let start = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
    String::from_utf8_lossy(&bytes[start..]).into_owned()
}

impl HintProcessorLogic for Host<'_> {
    fn execute_hint(
        &mut self,
        vm: &mut VirtualMachine,
        scopes: &mut ExecutionScopes,
        data: &Box<dyn Any>,
    ) -> Result<(), HintError> {
        if let Some(test) = data.downcast_ref::<Test>() {
            if self.tests.len() < TESTS {
                self.tests.extend(test.read(vm));
            }
            return Ok(());
        }
        if data.is::<Watch>() {
            self.checks.extend(Check::read(vm));
            return Ok(());
        }
        if let Some(Hint::Starknet(StarknetHint::SystemCall { system })) =
            data.downcast_ref::<Hint>()
        {
            let at = extract_relocatable(vm, system)?;
            if self.answer(vm, at)? {
                return Ok(());
            }
            self.record(vm, at)?;
        }
        self.inner.execute_hint(vm, scopes, data)
    }

    fn compile_hint(
        &self,
        code: &str,
        tracking: &ApTracking,
        ids: &HashMap<String, usize>,
        references: &[HintReference],
        scopes: &[String],
        constants: Arc<HashMap<String, Felt252>>,
    ) -> Result<Box<dyn Any>, VirtualMachineError> {
        if let Some(test) = Test::parse(code) {
            return Ok(Box::new(test));
        }
        if code == Watch::NAME {
            return Ok(Box::new(Watch));
        }
        self.inner.compile_hint(code, tracking, ids, references, scopes, constants)
    }
}

impl ResourceTracker for Host<'_> {
    fn consumed(&self) -> bool {
        self.inner.consumed()
    }

    fn consume_step(&mut self) {
        self.inner.consume_step();
    }

    fn get_n_steps(&self) -> Option<usize> {
        self.inner.get_n_steps()
    }

    fn run_resources(&self) -> &RunResources {
        self.inner.run_resources()
    }
}

impl StarknetHintProcessor for Host<'_> {
    fn take_starknet_state(&mut self) -> StarknetState {
        self.inner.take_starknet_state()
    }

    fn take_syscalls_used_resources(&mut self) -> StarknetExecutionResources {
        self.inner.take_syscalls_used_resources()
    }
}
