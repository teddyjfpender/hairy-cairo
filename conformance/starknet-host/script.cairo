//! A contract that makes the system calls written in its calldata and reports what it saw.
//!
//! The report has one record per call: code, gas before, gas after, 0 or 1 for success or failure,
//! number of lists, and each list with its length. `tools/check_starknet_host.py` writes the
//! scripts and reads the reports. The runner checks the two gas values of the first frame against
//! the memory of the system call.
#[starknet::contract]
mod script {
    use core::testing::get_available_gas;
    use starknet::syscalls::{
        call_contract_syscall, deploy_syscall, emit_event_syscall, get_block_hash_syscall,
        get_class_hash_at_syscall, get_execution_info_v3_syscall, library_call_syscall,
        replace_class_syscall, send_message_to_l1_syscall, storage_read_syscall,
        storage_write_syscall,
    };
    use starknet::SyscallResult;

    #[storage]
    struct Storage {}

    #[constructor]
    #[raw_output]
    fn constructor(ref self: ContractState, script: Span<felt252>) -> Span<felt252> {
        interpret(script)
    }

    #[external(v0)]
    #[raw_output]
    fn first(ref self: ContractState, script: Span<felt252>) -> Span<felt252> {
        interpret(script)
    }

    #[external(v0)]
    #[raw_output]
    fn second(ref self: ContractState, script: Span<felt252>) -> Span<felt252> {
        interpret(script)
    }

    fn word(ref s: Span<felt252>) -> felt252 {
        *s.pop_front().unwrap()
    }

    fn list(ref s: Span<felt252>) -> Span<felt252> {
        let n: u32 = word(ref s).try_into().unwrap();
        let out = s.slice(0, n);
        s = s.slice(n, s.len() - n);
        out
    }

    fn put(ref log: Array<felt252>, data: Span<felt252>) {
        log.append(data.len().into());
        log.append_span(data);
    }

    /// The head of a record. A failure is complete with it.
    fn head<T, +Drop<T>>(
        ref log: Array<felt252>, code: felt252, before: u128, after: u128, r: SyscallResult<T>,
    ) -> Option<T> {
        log.append(code);
        log.append(before.into());
        log.append(after.into());
        match r {
            Ok(x) => {
                log.append(0);
                Some(x)
            },
            Err(why) => {
                log.append(1);
                log.append(1);
                put(ref log, why.span());
                None
            },
        }
    }

    fn unit(
        ref log: Array<felt252>, code: felt252, before: u128, after: u128, r: SyscallResult<()>,
    ) {
        if head(ref log, code, before, after, r).is_some() {
            log.append(0);
        }
    }

    fn one(
        ref log: Array<felt252>,
        code: felt252,
        before: u128,
        after: u128,
        r: SyscallResult<Span<felt252>>,
    ) {
        if let Some(x) = head(ref log, code, before, after, r) {
            log.append(1);
            put(ref log, x);
        }
    }

    fn info(ref log: Array<felt252>, x: @starknet::info::v3::ExecutionInfo) {
        log.append(11);
        let block = (*x.block_info).unbox();
        let tx = (*x.tx_info).unbox();
        put(
            ref log,
            array![
                block.block_number.into(), block.block_timestamp.into(),
                block.sequencer_address.into(),
            ]
                .span(),
        );
        put(
            ref log,
            array![tx.version, tx.account_contract_address.into(), tx.max_fee.into()].span(),
        );
        put(ref log, tx.signature);
        put(ref log, array![tx.transaction_hash, tx.chain_id, tx.nonce].span());
        let mut bounds = array![];
        for b in tx.resource_bounds {
            bounds.append(*b.resource);
            bounds.append((*b.max_amount).into());
            bounds.append((*b.max_price_per_unit).into());
        }
        put(ref log, bounds.span());
        put(ref log, array![tx.tip.into()].span());
        put(ref log, tx.paymaster_data);
        put(
            ref log,
            array![tx.nonce_data_availability_mode.into(), tx.fee_data_availability_mode.into()]
                .span(),
        );
        put(ref log, tx.account_deployment_data);
        put(ref log, tx.proof_facts);
        put(
            ref log,
            array![
                (*x.caller_address).into(), (*x.contract_address).into(), *x.entry_point_selector,
            ]
                .span(),
        );
    }

    /// Codes 0 to 10 are system calls. Code 11 panics with the report, 12 panics with a given list,
    /// 13 returns a given list, and 14 publishes the report as an event. At the end of the script
    /// the report is returned.
    fn interpret(mut s: Span<felt252>) -> Span<felt252> {
        let mut log = array![];
        while let Some(code) = s.pop_front() {
            let code = *code;
            if code == 0 {
                let domain = word(ref s).try_into().unwrap();
                let key = word(ref s).try_into().unwrap();
                let before = get_available_gas();
                let r = storage_read_syscall(domain, key);
                let after = get_available_gas();
                if let Some(x) = head(ref log, code, before, after, r) {
                    log.append(1);
                    put(ref log, array![x].span());
                }
            } else if code == 1 {
                let domain = word(ref s).try_into().unwrap();
                let key = word(ref s).try_into().unwrap();
                let value = word(ref s);
                let before = get_available_gas();
                let r = storage_write_syscall(domain, key, value);
                let after = get_available_gas();
                unit(ref log, code, before, after, r);
            } else if code == 2 {
                let keys = list(ref s);
                let data = list(ref s);
                let before = get_available_gas();
                let r = emit_event_syscall(keys, data);
                let after = get_available_gas();
                unit(ref log, code, before, after, r);
            } else if code == 3 {
                let to = word(ref s);
                let payload = list(ref s);
                let before = get_available_gas();
                let r = send_message_to_l1_syscall(to, payload);
                let after = get_available_gas();
                unit(ref log, code, before, after, r);
            } else if code == 4 {
                let before = get_available_gas();
                let r = get_execution_info_v3_syscall();
                let after = get_available_gas();
                if let Some(x) = head(ref log, code, before, after, r) {
                    info(ref log, @x.unbox());
                }
            } else if code == 5 {
                let to = word(ref s).try_into().unwrap();
                let selector = word(ref s);
                let data = list(ref s);
                let before = get_available_gas();
                let r = call_contract_syscall(to, selector, data);
                let after = get_available_gas();
                one(ref log, code, before, after, r);
            } else if code == 6 {
                let class = word(ref s).try_into().unwrap();
                let selector = word(ref s);
                let data = list(ref s);
                let before = get_available_gas();
                let r = library_call_syscall(class, selector, data);
                let after = get_available_gas();
                one(ref log, code, before, after, r);
            } else if code == 7 {
                let class = word(ref s).try_into().unwrap();
                let salt = word(ref s);
                let data = list(ref s);
                let zero = word(ref s) != 0;
                let before = get_available_gas();
                let r = deploy_syscall(class, salt, data, zero);
                let after = get_available_gas();
                if let Some((address, x)) = head(ref log, code, before, after, r) {
                    log.append(2);
                    put(ref log, array![address.into()].span());
                    put(ref log, x);
                }
            } else if code == 8 {
                let class = word(ref s).try_into().unwrap();
                let before = get_available_gas();
                let r = replace_class_syscall(class);
                let after = get_available_gas();
                unit(ref log, code, before, after, r);
            } else if code == 9 {
                let address = word(ref s).try_into().unwrap();
                let before = get_available_gas();
                let r = get_class_hash_at_syscall(address);
                let after = get_available_gas();
                if let Some(x) = head(ref log, code, before, after, r) {
                    log.append(1);
                    put(ref log, array![x.into()].span());
                }
            } else if code == 10 {
                let number = word(ref s).try_into().unwrap();
                let before = get_available_gas();
                let r = get_block_hash_syscall(number);
                let after = get_available_gas();
                if let Some(x) = head(ref log, code, before, after, r) {
                    log.append(1);
                    put(ref log, array![x].span());
                }
            } else if code == 11 {
                core::panics::panic(log);
            } else if code == 12 {
                let mut data = array![];
                data.append_span(list(ref s));
                core::panics::panic(data);
            } else if code == 13 {
                return list(ref s);
            } else {
                let keys = array!['report'].span();
                let data = log.span();
                let before = get_available_gas();
                let r = emit_event_syscall(keys, data);
                let after = get_available_gas();
                unit(ref log, code, before, after, r);
            }
        }
        log.span()
    }
}
