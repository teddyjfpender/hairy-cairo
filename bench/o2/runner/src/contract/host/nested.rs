//! Execute CallContract in a fresh VM over a copy of the calling frame's
//! world. The request and response follow cairo-lang-runner 2.22.0's
//! casm_run::call_contract and call_entry_point testing ABI.
use super::*;
use cairo_lang_starknet_classes::casm_contract_class::ENTRY_POINT_COST;

// The upstream private CALL_CONTRACT charge includes the fixed entry
// budget. Credit it back exactly once as prepare_starknet_context charges
// the callee again. The boundary test below probes the pinned host.
const ENTRY: usize = ENTRY_POINT_COST as usize;
const CHARGE: usize = 51_000 + ENTRY;

fn strings(words: &[Felt]) -> Vec<String> {
    words.iter().map(ToString::to_string).collect()
}

impl Trace<'_, '_> {
    pub(super) fn call_contract(&mut self, vm: &mut VirtualMachine, p: Relocatable) -> Result<()> {
        let gas = usize::try_from(vm.get_integer((p + 1usize)?)?.to_biguint())?;
        let address = *vm.get_integer((p + 2usize)?)?;
        let selector = *vm.get_integer((p + 3usize)?)?;
        let start = vm.get_relocatable((p + 4usize)?)?;
        let end = vm.get_relocatable((p + 5usize)?)?;
        let calldata: Vec<_> = vm
            .get_integer_range(start, (end - start)?)?
            .into_iter()
            .map(|value| value.into_owned())
            .collect();
        let input = strings(&calldata);
        let (left, tag, retdata, child) = if let Some(remainder) = gas.checked_sub(CHARGE) {
            let request = self
                .request
                .nested(address, selector, calldata, remainder + ENTRY);
            let mut outcome =
                self.transaction
                    .call(&request, &mut self.inner.starknet_state, self.depth + 1)?;
            self.inner.syscalls_used_resources.basic_resources += &outcome.resources;
            if let Some(frame) = outcome.frame {
                self.children.push(frame);
            }
            if outcome.failed {
                // The child's panic payload excludes the marker observed by
                // its caller. A failed invocation never commits its world.
                outcome
                    .values
                    .push(Felt::from_bytes_be_slice(b"ENTRYPOINT_FAILED"));
            } else {
                // Its committed state carries the child's call context.
                // Restore just these two fields, preserving all nested writes.
                setup(
                    &mut self.inner,
                    "set_contract_address",
                    &[self.request.address],
                )?;
                setup(
                    &mut self.inner,
                    "set_caller_address",
                    &[self.request.caller],
                )?;
            }
            (
                outcome.gas_left,
                u8::from(outcome.failed),
                outcome.values,
                outcome.report,
            )
        } else {
            // Missing bindings are fixture errors even in a budget probe.
            self.transaction.target(address, selector, self.depth + 1)?;
            if self.transaction.measure {
                self.children
                    .push(resources::Frame::skipped(address, selector));
            }
            (
                gas,
                1,
                vec![Felt::from_bytes_be_slice(b"Syscall out of gas")],
                Value::Null,
            )
        };
        let reply = vm.add_memory_segment();
        for (i, value) in retdata.iter().enumerate() {
            vm.insert_value((reply + i)?, *value)?;
        }
        vm.insert_value((p + 6usize)?, Felt::from(left))?;
        vm.insert_value((p + 7usize)?, Felt::from(tag))?;
        vm.insert_value((p + 8usize)?, reply)?;
        vm.insert_value((p + 9usize)?, (reply + retdata.len())?)?;
        *self
            .inner
            .syscalls_used_resources
            .syscalls
            .entry("CallContract".into())
            .or_default() += 1;
        self.effects.push(json!([
            "CallContract",
            gas.to_string(),
            address.to_string(),
            selector.to_string(),
            input,
            left.to_string(),
            tag.to_string(),
            strings(&retdata),
            child
        ]));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn call_charge_agrees_with_pinned_testing_host() -> Result<()> {
        // An undeployed address reaches the host's gas check and the
        // subsequent lookup, without requiring a fixture or a registry.
        let mut host = CairoHintProcessor {
            runner: None,
            starknet_state: StarknetState::default(),
            user_args: vec![],
            markers: vec![],
            panic_traceback: vec![],
            no_temporary_segments: true,
            run_resources: RunResources::default(),
            string_to_hint: Default::default(),
            syscalls_used_resources: Default::default(),
        };
        for gas in [CHARGE - 1, CHARGE, CHARGE + 1] {
            let mut vm = VirtualMachine::new(false, false);
            vm.add_memory_segment();
            vm.add_memory_segment();
            let p = vm.add_memory_segment();
            let data = vm.add_memory_segment();
            vm.insert_value(vm.get_ap(), p)?;
            vm.insert_value(p, Felt::from_bytes_be_slice(b"CallContract"))?;
            vm.insert_value((p + 1usize)?, gas)?;
            vm.insert_value((p + 2usize)?, 777usize)?;
            vm.insert_value((p + 3usize)?, selector("touch"))?;
            vm.insert_value((p + 4usize)?, data)?;
            vm.insert_value((p + 5usize)?, data)?;
            let hint: Box<dyn Any> = Box::new(Hint::Starknet(StarknetHint::SystemCall {
                system: ResOperand::Deref(ap(0)),
            }));
            host.execute_hint(&mut vm, &mut ExecutionScopes::new(), &hint)?;
            assert_eq!(
                *vm.get_integer((p + 6usize)?)?,
                Felt::from(gas.checked_sub(CHARGE).unwrap_or(gas))
            );
            assert_eq!(*vm.get_integer((p + 7usize)?)?, Felt::ONE);
            let reason = span(&vm, (p + 8usize)?)?;
            let expected = if gas < CHARGE {
                vec![Felt::from_bytes_be_slice(b"Syscall out of gas")]
            } else {
                vec![
                    Felt::from_bytes_be_slice(b"CONTRACT_NOT_DEPLOYED"),
                    Felt::from_bytes_be_slice(b"ENTRYPOINT_FAILED"),
                ]
            };
            assert_eq!(reason, strings(&expected));
        }
        Ok(())
    }
}
