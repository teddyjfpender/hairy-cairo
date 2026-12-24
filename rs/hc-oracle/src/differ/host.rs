//! The network that a run of an entry point sees, and what the run does to it.
//!
//! The official hint processor executes everything except the system calls that depend on other
//! state: storage, calls of other contracts and the execution info. Their answers are part of the
//! input, so that two classes run in the same state. An answer that the input does not have yet is
//! drawn from a hash of the question and of the seed, and written into the input.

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

/// A call of another contract, by which its answer is looked up.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Call {
    /// `call` or `library call`.
    pub kind: &'static str,
    /// Contract address or class hash.
    pub target: Felt252,
    /// Entry point selector.
    pub selector: Felt252,
    /// Arguments.
    pub calldata: Vec<Felt252>,
}

/// What another contract answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    /// The call fails, and `data` is the reason.
    pub fails: bool,
    /// Returned data.
    pub data: Vec<Felt252>,
}

/// One input of an entry point: everything that its behaviour can depend on, except the gas.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Input {
    /// Arguments by position. Their felts one after the other are the calldata.
    pub args: Vec<Vec<Felt252>>,
    /// Storage before the run, for all addresses that a run asked for.
    pub storage: BTreeMap<Felt252, Felt252>,
    /// Answers of other contracts, for all calls that a run made.
    pub answers: BTreeMap<Call, Answer>,
    /// Caller of the entry point.
    pub caller: Felt252,
    /// Address of the contract.
    pub contract: Felt252,
    /// Block number.
    pub block: Felt252,
    /// Block timestamp.
    pub time: Felt252,
    /// Transaction version.
    pub version: Felt252,
    /// Transaction signature.
    pub signature: Vec<Felt252>,
}

/// Something that others can see, in the order in which it happens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effect {
    /// An event with its keys and data.
    Event(Vec<Felt252>, Vec<Felt252>),
    /// A message to the address on L1.
    Message(Felt252, Vec<Felt252>),
    /// A call, with the storage that the run had changed by then. The called contract can see it.
    Call(Call, BTreeMap<Felt252, Felt252>),
    /// Any other system call that changes the state, by name and operands.
    Other(String, Vec<Felt252>),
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
    pub(super) effects: Vec<Effect>,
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
        let draw = &self.draw;
        *self.input.storage.entry(key).or_insert_with(|| draw.stored(&key))
    }

    /// Whether this system call was answered here.
    fn answer(&mut self, vm: &mut VirtualMachine, at: Relocatable) -> Result<bool, HintError> {
        let mut buffer = MemBuffer::new(vm, at);
        let name = name(&*buffer.next_felt252()?);
        let gas = *buffer.next_felt252()?;
        match name.as_str() {
            "StorageRead" => {
                buffer.next_felt252()?;
                let key = *buffer.next_felt252()?;
                let value = self.read(key);
                buffer.write_data([gas, Felt252::ZERO, value].into_iter())?;
            }
            "StorageWrite" => {
                buffer.next_felt252()?;
                let key = *buffer.next_felt252()?;
                let value = *buffer.next_felt252()?;
                // The old value is part of the input, because a change is relative to it.
                self.read(key);
                self.written.insert(key, value);
                buffer.write_data([gas, Felt252::ZERO].into_iter())?;
            }
            "CallContract" | "LibraryCall" => {
                let target = *buffer.next_felt252()?;
                let selector = *buffer.next_felt252()?;
                let calldata = buffer.next_arr()?;
                let kind = if name == "CallContract" { "call" } else { "library call" };
                let call = Call { kind, target, selector, calldata };
                let draw = &self.draw;
                let answer =
                    self.input.answers.entry(call.clone()).or_insert_with(|| draw.answer(&call));
                let (fails, data) = (answer.fails, answer.data.clone());
                self.effects.push(Effect::Call(call, self.changed()));
                buffer.write_data([gas, Felt252::from(fails)].into_iter())?;
                buffer.write_arr(data.into_iter())?;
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
        let start = out.ptr;
        out.write_data(input.signature.iter().copied())?;
        let end = out.ptr;
        let tx = out.ptr;
        out.write_data([input.version, input.caller, Felt252::ZERO].into_iter())?;
        out.write(start)?;
        out.write(end)?;
        // Hash, chain and nonce.
        out.write_data([0x7a5_u64, 0x0053_4e5f_4d41_494e, 0].map(Felt252::from).into_iter())?;
        // Resource bounds.
        out.write(end)?;
        out.write(end)?;
        // Tip.
        out.write(Felt252::ZERO)?;
        // Paymaster data.
        out.write(end)?;
        out.write(end)?;
        // Data availability modes.
        out.write_data([Felt252::ZERO, Felt252::ZERO].into_iter())?;
        // Account deployment data and proof facts.
        for _ in 0..4 {
            out.write(end)?;
        }
        let block = out.ptr;
        out.write_data([input.block, input.time, Felt252::from(0x5e9)].into_iter())?;
        let info = out.ptr;
        out.write(block)?;
        out.write(tx)?;
        out.write_data([input.caller, input.contract, self.selector].into_iter())?;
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
            "ReplaceClass" => Effect::Other(name, vec![*buffer.next_felt252()?]),
            "Deploy" => {
                let mut data = vec![*buffer.next_felt252()?, *buffer.next_felt252()?];
                data.extend(buffer.next_arr()?);
                data.push(*buffer.next_felt252()?);
                Effect::Other(name, data)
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
