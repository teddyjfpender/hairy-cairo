use snforge_std::{declare, DeclareResultTrait, ContractClassTrait};
use starknet::SyscallResultTrait;

fn invoke(which: felt252, args: Array<felt252>) -> Span<felt252> {
    let class = declare("Hashes").unwrap().contract_class();
    let (addr, _) = class.deploy(@array![]).unwrap();
    starknet::syscalls::call_contract_syscall(addr, which, args.span()).unwrap_syscall()
}

fn run(n: u32, lanes: u32) {
    let mut args = array![lanes.into()];
    let mut input: Array<u64> = array![];
    for i in 0..lanes {
        args.append(i.into());
        input.append(i.into());
    }
    args.append(n.into());
    let expected: felt252 = if n == 0 { 0 } else {
        starknet::syscalls::keccak_syscall(input.span()).unwrap_syscall().low.into()
    };
    assert!(*invoke(selector!("repeated"), args).at(0) == expected * n.into());
}
#[test]
fn many() { run(64, 17); }
#[test]
fn longer() { run(16, 34); }
#[test]
fn once() { run(1, 17); }
#[test]
fn skipped() { run(0, 1); }
#[test]
fn domain() {
    let expected = core::keccak::compute_keccak_byte_array(@"account-v1");
    let ret = invoke(selector!("domain"), array![]);
    assert!(*ret.at(0) == expected.low.into() && *ret.at(1) == expected.high.into());
}
#[test]
fn changing() {
    let mut args = array![34];
    let mut input: Array<u64> = array![];
    for i in 0_u32..34 {
        args.append(i.into());
        input.append(i.into());
    }
    let a: felt252 = starknet::syscalls::keccak_syscall(input.span()).unwrap_syscall().low.into();
    let b: felt252 = starknet::syscalls::keccak_syscall(
        input.span().slice(17, 17),
    ).unwrap_syscall().low.into();
    assert!(*invoke(selector!("changing"), args).at(0) == a + b);
}

fn digest(n: u32, expected: Array<u8>) {
    let mut args: Array<felt252> = array![n.into()];
    for i in 0..n { args.append((i % 256).into()); }
    let out = invoke(selector!("padded"), args);
    assert!(out.len() == 33 && *out.at(0) == 32);
    for j in 0_u32..32 { assert!(*out.at(j + 1) == (*expected.at(j)).into()); }
}

#[test]
fn address_bytes() {
    let ret = invoke(selector!("address_bytes"), array![0xff010203, 0xff10203040506070]);
    let expected: Array<felt252> = array![
        32, 255,1,2,3, 0,0,0,0, 255,16,32,48,64,80,96,112, 0,0,0,2, 0,0,0,3, 0,0,0,4, 0,0,0,5,
    ];
    assert!(ret == expected.span());
}

fn check_combined(n: u32, expected: Array<u8>) {
    let mut args: Array<felt252> = array![16];
    for i in 0_u32..16 { args.append(i.into()); }
    args.append(n.into());
    for i in 0..n { args.append((i % 256).into()); }
    let out = invoke(selector!("combined"), args);
    assert!(out.len() == 17 && *out.at(0) == 16);
    for j in 0_u32..16 { assert!(*out.at(j + 1) == (*expected.at(j)).into()); }
}
