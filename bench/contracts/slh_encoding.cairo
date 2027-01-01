use snforge_std::{declare, DeclareResultTrait, ContractClassTrait};
use pqbench_slh_dsa_128s::fixtures::bench::{msg, public_key, signature};
use starknet::SyscallResultTrait;

fn check(sig: Array<felt252>, expected: felt252) {
    let class = declare("SlhDsa128sAccount").unwrap().contract_class();
    let mut init = array![];
    public_key().serialize(ref init);
    let (addr, _) = class.deploy(@init).unwrap();
    let mut args = array![msg()];
    sig.serialize(ref args);
    let result = starknet::syscalls::call_contract_syscall(
        addr, selector!("is_valid_signature"), args.span(),
    ).unwrap_syscall();
    assert!(*result.at(0) == expected);
}


fn with(felts: Span<felt252>, index: u32, value: felt252) -> Array<felt252> {
    let mut out: Array<felt252> = array![];
    let mut i = 0;
    for felt in felts {
        out.append(if i == index {
            value
        } else {
            *felt
        });
        i += 1;
    }
    out
}


#[test]
fn accepted() { check(signature(), starknet::VALIDATED); }

#[test]
fn malformed_tail() {
    let sig = signature();
    check(with(sig.span(), 253, *sig.at(253) + 0x100000000000000000000000000), 0);
}
#[test]
fn malformed_full() {
    let sig = signature();
    check(with(sig.span(), 0, *sig.at(0) + 0x100000000000000000000000000000000000000000000000000000000000000), 0);
}
#[test]
fn wrong_message_bytes() {
    let sig = signature();
    check(with(sig.span(), 94, *sig.at(94) + 1), 0);
}
