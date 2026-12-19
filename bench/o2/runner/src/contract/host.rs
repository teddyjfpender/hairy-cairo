//! The upstream testing host owns state. Setup runs in a separate VM before
//! measurement. On the measured path record the actual syscall requests.
use super::*;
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

pub(super) fn storage_key(key: &Value) -> Result<Felt> {
    let bound = (BigUint::from(1u32) << 251usize) - BigUint::from(256u32);
    // Some user-defined storage maps use a Poseidon sequence instead of
    // the default Pedersen chain. Compute the base before the field offset.
    if let Some(items) = key.get("poseidon") {
        let path = items.as_array().context("expected Poseidon storage path")?;
        let (first, tail) = path.split_first().context("empty Poseidon path")?;
        let mut values = vec![selector(first.as_str().context("expected storage base")?)];
        for part in tail {
            values.push(felt(part)?);
        }
        let offset = key.get("offset").map(number).transpose()?.unwrap_or(0);
        ensure!(offset < 256, "storage offset out of range");
        let address = Poseidon::hash_array(&values).to_biguint() % &bound + offset;
        return Ok(Felt::from_bytes_be_slice(&address.to_bytes_be()));
    }
    // A map path is [base name, k0, ...]. Consecutive Pedersen hashes
    // are reduced to a StorageBaseAddress only at the end of the path.
    let Some(path) = key.as_array() else {
        return felt(key);
    };
    let mut v = selector(
        path.first()
            .and_then(Value::as_str)
            .context("expected map name")?,
    );
    for k in &path[1..] {
        v = Pedersen::hash(&v, &felt(k)?);
    }
    Ok(Felt::from_bytes_be_slice(
        &(v.to_biguint() % bound).to_bytes_be(),
    ))
}

pub(super) fn prepare(p: &mut CairoHintProcessor<'_>, step: &Value) -> Result<()> {
    for (field, command) in [
        ("address", "set_contract_address"),
        ("caller", "set_caller_address"),
        ("timestamp", "set_block_timestamp"),
        ("block", "set_block_number"),
    ] {
        let value = step.get(field).map(felt).transpose()?.unwrap_or(Felt::ZERO);
        setup(p, command, &[value])?;
    }
    // Explicit transaction fields are injected outside the measurement.
    // Never carry a previous call's signature or hash into another call.
    setup(
        p,
        "set_transaction_hash",
        &[step
            .get("transaction_hash")
            .map(felt)
            .transpose()?
            .unwrap_or(Felt::ZERO)],
    )?;
    let signature = step
        .get("signature")
        .map(cells)
        .transpose()?
        .unwrap_or_default();
    setup(p, "set_signature", &signature)?;
    if let Some(seed) = step.get("seed") {
        for pair in seed.as_array().context("expected storage pairs")? {
            let [key, v] = pair.as_array().context("expected key, value")?.as_slice() else {
                bail!("expected key, value")
            };
            setup(
                p,
                "StorageWrite",
                &[
                    Felt::from_bytes_be_slice(b"StorageWrite"),
                    Felt::from(1u64 << 40),
                    Felt::ZERO,
                    storage_key(key)?,
                    felt(v)?,
                ],
            )?;
        }
    }
    p.syscalls_used_resources = Default::default();
    p.run_resources = RunResources::new(2_000_000);
    Ok(())
}

pub(super) struct Trace<'a> {
    pub inner: CairoHintProcessor<'a>,
    pub effects: Vec<Value>,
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

impl HintProcessorLogic for Trace<'_> {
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
        self.inner.execute_hint(vm, scopes, data)?;
        if let Some(p) = syscall {
            let raw = vm.get_integer(p)?.to_bytes_be();
            let name = String::from_utf8_lossy(&raw);
            let name = name.trim_start_matches('\0');
            let integer = |i: usize| -> Result<String, HintError> {
                Ok(vm.get_integer((p + i)?)?.to_string())
            };
            let gas = integer(1)?;
            // In the failure arm Cairo returns a span of revert data. In
            // particular StorageRead no longer has a felt at response[2].
            let tag = match name {
                "StorageRead" => 5,
                "StorageWrite" | "SendMessageToL1" => 6,
                "EmitEvent" => 7,
                "GetExecutionInfo" => 3,
                _ => {
                    return Err(HintError::CustomHint(
                        format!("unrecorded syscall {name}").into_boxed_str(),
                    ));
                }
            };
            let failed = match integer(tag)?.as_str() {
                "0" => false,
                "1" => true,
                _ => return Err(HintError::CustomHint("invalid syscall tag".into())),
            };
            let mut effect = match name {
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
                _ => {
                    return Err(HintError::CustomHint(
                        format!("unrecorded syscall {name}").into_boxed_str(),
                    ));
                }
            };
            if failed {
                let data = span(vm, (p + (tag + 1))?)?;
                effect
                    .as_array_mut()
                    .ok_or_else(|| HintError::CustomHint("invalid syscall effect".into()))?
                    .push(json!(data));
            }
            self.effects.push(effect);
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

impl ResourceTracker for Trace<'_> {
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
