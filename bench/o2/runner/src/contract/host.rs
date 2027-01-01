//! The upstream testing host owns state. Setup runs in a separate VM before
//! measurement. On the measured path record the actual syscall requests.
use super::*;
mod nested;
use cairo_lang_casm::hints::StarknetHint;
use cairo_lang_casm::operand::Register;
use cairo_lang_runner::CairoHintProcessor;
use cairo_lang_runner::casm_run::extract_relocatable;
use cairo_lang_utils::bigint::BigIntAsHex;
use cairo_vm::hint_processor::hint_processor_definition::{HintProcessorLogic, HintReference};
use cairo_vm::serde::deserialize_program::ApTracking;
use cairo_vm::types::exec_scope::ExecutionScopes;
use cairo_vm::types::relocatable::Relocatable;
use cairo_vm::vm::errors::hint_errors::HintError;
use cairo_vm::vm::errors::vm_errors::VirtualMachineError;
use cairo_vm::vm::runners::cairo_runner::{ResourceTracker, RunResources};
use cairo_vm::vm::vm_core::VirtualMachine;
use num_bigint::{BigInt, BigUint, Sign};
use starknet_types_core::hash::{Pedersen, Poseidon, StarkHash};
use std::{any::Any, collections::HashMap, sync::Arc};

fn ap(offset: i16) -> CellRef {
    CellRef {
        register: Register::AP,
        offset,
    }
}

fn setup(p: &mut CairoHintProcessor<'_>, name: &str, values: &[Felt]) -> Result<()> {
    let mut vm = VirtualMachine::new(false, false);
    vm.add_memory_segment();
    vm.add_memory_segment();
    let start = vm.add_memory_segment();
    let frame = vm.get_ap();
    for (i, v) in values.iter().enumerate() {
        vm.insert_value((start + i)?, *v)?;
    }
    vm.insert_value(frame, start)?;
    let op = if name == "StorageWrite" {
        StarknetHint::SystemCall {
            system: ResOperand::Deref(ap(0)),
        }
    } else {
        vm.insert_value((frame + 1usize)?, (start + values.len())?)?;
        StarknetHint::Cheatcode {
            selector: BigIntAsHex {
                value: BigInt::from_bytes_be(Sign::Plus, name.as_bytes()),
            },
            input_start: ResOperand::Deref(ap(0)),
            input_end: ResOperand::Deref(ap(1)),
            output_start: ap(2),
            output_end: ap(3),
        }
    };
    let hint: Box<dyn Any> = Box::new(Hint::Starknet(op));
    p.execute_hint(&mut vm, &mut ExecutionScopes::new(), &hint)?;
    if name == "StorageWrite" {
        ensure!(
            *vm.get_integer((start + 6usize)?)? == Felt::ZERO,
            "fixture write failed"
        );
    }
    Ok(())
}

pub(super) fn storage_key(key: &Value, at: &str) -> Result<Felt> {
    let bound = (BigUint::from(1u32) << 251usize) - BigUint::from(256u32);
    // Some user-defined storage maps use a Poseidon sequence instead of
    // the default Pedersen chain. Compute the base before the field offset.
    if let Some(items) = key.get("poseidon") {
        let path = items.as_array().context("expected Poseidon storage path")?;
        let (first, tail) = path.split_first().context("empty Poseidon path")?;
        let mut values = vec![selector(first.as_str().context("expected storage base")?)];
        for (i, part) in tail.iter().enumerate() {
            values.push(scenario::word(part, &format!("{at}.poseidon[{}]", i + 1))?);
        }
        let offset = key.get("offset").map(number).transpose()?.unwrap_or(0);
        ensure!(offset < 256, "storage offset out of range");
        let address = Poseidon::hash_array(&values).to_biguint() % &bound + offset;
        return Ok(Felt::from_bytes_be_slice(&address.to_bytes_be()));
    }
    // A map path is [base name, k0, ...]. Consecutive Pedersen hashes
    // are reduced to a StorageBaseAddress only at the end of the path.
    let Some(path) = key.as_array() else {
        return scenario::word(key, at);
    };
    let mut v = selector(
        path.first()
            .and_then(Value::as_str)
            .context("expected map name")?,
    );
    for (i, k) in path.iter().enumerate().skip(1) {
        v = Pedersen::hash(&v, &scenario::word(k, &format!("{at}[{i}]"))?);
    }
    Ok(Felt::from_bytes_be_slice(
        &(v.to_biguint() % bound).to_bytes_be(),
    ))
}

pub(super) fn prepare(p: &mut CairoHintProcessor<'_>, step: &Request) -> Result<()> {
    for (command, value) in [
        ("set_contract_address", step.address),
        ("set_caller_address", step.caller),
        ("set_block_timestamp", step.timestamp),
        ("set_block_number", step.block),
        ("set_transaction_hash", step.transaction_hash),
    ] {
        setup(p, command, &[value])?;
    }
    // Never carry a previous call's transaction fields into another call.
    setup(p, "set_signature", &step.signature)?;
    for (key, v) in &step.seed {
        setup(
            p,
            "StorageWrite",
            &[
                Felt::from_bytes_be_slice(b"StorageWrite"),
                Felt::from(1u64 << 40),
                Felt::ZERO,
                *key,
                *v,
            ],
        )?;
    }
    p.syscalls_used_resources = Default::default();
    p.run_resources = RunResources::new(2_000_000);
    Ok(())
}

pub(super) struct Trace<'a, 'call> {
    pub request: &'call Request,
    pub transaction: &'call Transaction<'call>,
    pub depth: usize,
    pub active: Felt,
    pub inner: CairoHintProcessor<'a>,
    pub effects: Vec<Value>,
    pub children: Vec<resources::Frame>,
}

fn span(vm: &VirtualMachine, p: Relocatable) -> Result<Vec<String>, HintError> {
    let start = vm.get_relocatable(p)?;
    let end = vm.get_relocatable((p + 1usize)?)?;
    Ok(vm
        .get_integer_range(start, (end - start)?)?
        .iter()
        .map(ToString::to_string)
        .collect())
}

impl Trace<'_, '_> {
    // cairo-lang-runner 2.22.0 has no setter for the selector. Its
    // get_execution_info creates a fresh segment and leaves this cell at
    // zero. Complete that response inside the same hint, before the VM can
    // observe it. Never replace a cell in a previously allocated segment.
    fn bind_context(
        &self,
        vm: &mut VirtualMachine,
        syscall: Relocatable,
        next_segment: usize,
    ) -> Result<(), HintError> {
        let info = vm.get_relocatable((syscall + 4usize)?)?;
        let block = vm.get_relocatable(info)?;
        let tx = vm.get_relocatable((info + 1usize)?)?;
        let selector_cell = (info + 4usize)?;
        let request = self.request;
        if usize::try_from(info.segment_index).ok() != Some(next_segment)
            || info.segment_index != block.segment_index
            || info.segment_index != tx.segment_index
            || *vm.get_integer((info + 2usize)?)? != request.caller
            || *vm.get_integer((info + 3usize)?)? != request.address
            || *vm.get_integer(selector_cell)? != Felt::ZERO
            || *vm.get_integer(block)? != request.block
            || *vm.get_integer((block + 1usize)?)? != request.timestamp
            || *vm.get_integer((tx + 5usize)?)? != request.transaction_hash
            || span(vm, (tx + 3usize)?)?
                != request
                    .signature
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
        {
            return Err(HintError::CustomHint(
                "unexpected GetExecutionInfo context".into(),
            ));
        }
        vm.delete_unaccessed(selector_cell)?;
        vm.insert_value(selector_cell, self.active)?;
        Ok(())
    }
}

impl HintProcessorLogic for Trace<'_, '_> {
    fn execute_hint(
        &mut self,
        vm: &mut VirtualMachine,
        scopes: &mut ExecutionScopes,
        data: &Box<dyn Any>,
    ) -> Result<(), HintError> {
        let syscall = match data.downcast_ref::<Hint>() {
            Some(Hint::Starknet(StarknetHint::SystemCall { system })) => {
                Some(extract_relocatable(vm, system)?)
            }
            Some(Hint::Starknet(StarknetHint::Cheatcode { .. })) => {
                return Err(HintError::CustomHint(
                    "host setup inside measured class".to_owned().into(),
                ));
            }
            _ => None,
        };
        if let Some(p) = syscall {
            let raw = vm.get_integer(p)?.to_bytes_be();
            let name = String::from_utf8_lossy(&raw);
            let name = name.trim_start_matches('\0');
            // In the failure arm Cairo returns a span of revert data. In
            // particular StorageRead no longer has a felt at response[2].
            let tag = match name {
                "StorageRead" | "Keccak" => 5,
                "StorageWrite" | "SendMessageToL1" => 6,
                "EmitEvent" => 7,
                "GetExecutionInfo" => 3,
                // The testing runner has an empty declared-class map. Let
                // upstream execute the syscall and record *only* a failure.
                "LibraryCall" => 7,
                // The pinned testing host has no deployed contracts. In
                // this explicit profile let it charge and produce the
                // response, retaining the ordinary registry path otherwise.
                "CallContract" if self.transaction.empty_deployments => 7,
                "CallContract" => {
                    return self.call_contract(vm, p).map_err(|err| {
                        HintError::CustomHint(format!("CallContract: {err:#}").into_boxed_str())
                    });
                }
                _ => {
                    return Err(HintError::CustomHint(
                        format!("unrecorded syscall {name}").into_boxed_str(),
                    ));
                }
            };
            let next_segment = vm.segments.num_segments();
            self.inner.execute_hint(vm, scopes, data)?;
            let integer = |i: usize| -> Result<String, HintError> {
                Ok(vm.get_integer((p + i)?)?.to_string())
            };
            let gas = integer(1)?;
            let failed = match integer(tag)?.as_str() {
                "0" => false,
                "1" => true,
                _ => return Err(HintError::CustomHint("invalid syscall tag".into())),
            };
            let mut effect = match name {
                // The upstream host performs Keccak. Retain the entire input
                // span, charge, failure tag and either the two limbs or panic data.
                "Keccak" if failed => json!([
                    name,
                    gas,
                    span(vm, (p + 2usize)?)?,
                    integer(4)?,
                    integer(5)?
                ]),
                "Keccak" => json!([
                    name,
                    gas,
                    span(vm, (p + 2usize)?)?,
                    integer(4)?,
                    integer(5)?,
                    integer(6)?,
                    integer(7)?
                ]),
                "StorageRead" if failed => {
                    json!([
                        name,
                        gas,
                        integer(2)?,
                        integer(3)?,
                        integer(4)?,
                        integer(5)?
                    ])
                }
                "StorageWrite" | "StorageRead" => json!([
                    name,
                    gas,
                    integer(2)?,
                    integer(3)?,
                    integer(4)?,
                    integer(5)?,
                    integer(6)?
                ]),
                "EmitEvent" => json!([
                    name,
                    gas,
                    span(vm, (p + 2usize)?)?,
                    span(vm, (p + 4usize)?)?,
                    integer(6)?,
                    integer(7)?
                ]),
                "SendMessageToL1" => json!([
                    name,
                    gas,
                    integer(2)?,
                    span(vm, (p + 3usize)?)?,
                    integer(5)?,
                    integer(6)?
                ]),
                "GetExecutionInfo" => json!([name, gas, integer(2)?, integer(3)?]),
                "LibraryCall" | "CallContract" if failed => json!([
                    name,
                    gas,
                    integer(2)?,
                    integer(3)?,
                    span(vm, (p + 4usize)?)?,
                    integer(6)?,
                    integer(7)?
                ]),
                _ => {
                    return Err(HintError::CustomHint(
                        format!("unrecorded syscall {name}").into_boxed_str(),
                    ));
                }
            };
            if failed {
                let data = span(vm, (p + (tag + 1))?)?;
                let row = effect
                    .as_array_mut()
                    .ok_or_else(|| HintError::CustomHint("invalid syscall effect".into()))?;
                row.push(json!(data));
                if name == "CallContract" {
                    // Same row shape as a registered call. No child ran.
                    row.push(Value::Null);
                }
            }
            if name == "GetExecutionInfo" && !failed {
                self.bind_context(vm, p, next_segment)?;
            }
            self.effects.push(effect);
        } else {
            self.inner.execute_hint(vm, scopes, data)?;
        }
        Ok(())
    }

    fn compile_hint(
        &self,
        code: &str,
        ap: &ApTracking,
        ids: &HashMap<String, usize>,
        refs: &[HintReference],
        scopes: &[String],
        constants: Arc<HashMap<String, Felt>>,
    ) -> Result<Box<dyn Any>, VirtualMachineError> {
        self.inner
            .compile_hint(code, ap, ids, refs, scopes, constants)
    }
}

impl ResourceTracker for Trace<'_, '_> {
    fn consumed(&self) -> bool {
        self.inner.consumed()
    }
    fn consume_step(&mut self) {
        self.inner.consume_step()
    }
    fn get_n_steps(&self) -> Option<usize> {
        self.inner.get_n_steps()
    }
    fn run_resources(&self) -> &RunResources {
        self.inner.run_resources()
    }
}
