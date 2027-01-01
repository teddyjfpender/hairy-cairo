use snforge_std::{declare, DeclareResultTrait, ContractClassTrait};
use starknet::SyscallResultTrait;
fn check(n: u32, expected: felt252) {
    let class = declare("Sum").unwrap().contract_class();
    let (addr, _) = class.deploy(@array![]).unwrap();
    let mut args: Array<felt252> = array![n.into()];
    for i in 0..n { args.append(i.into()); }
    let ret = starknet::syscalls::call_contract_syscall(
        addr, selector!("sum"), args.span(),
    ).unwrap_syscall();
    assert!(*ret.at(0) == expected);
}
#[test]
fn long() { check(256, 32640); }
#[test]
fn short() { check(0, 0); check(1,0); check(7,21); check(8,28); check(9,36); }
