// Contract interaction syscalls. Nothing is deployed in the oracle runner's state, so every call
// fails and the revert reason is folded into the result; `meta_tx_v0` is compiled but not run
// (the runner does not serve it).
#[feature("deprecated-starknet-consts")]
use starknet::class_hash::class_hash_const;
#[feature("deprecated-starknet-consts")]
use starknet::contract_address::contract_address_const;
use starknet::syscalls::{
    call_contract_syscall, deploy_syscall, get_class_hash_at_syscall, library_call_syscall,
    meta_tx_v0_syscall, replace_class_syscall,
};

// Precomputed with upstream starknet_keccak because the oracle runs without the selector! plugin.
const F_SELECTOR: felt252 = 0x1e8aeb79500496ef3dc2e57ba746a8315d048b7a664a2bf948db4fa91960483;
const G_SELECTOR: felt252 = 0xbcc435f49d130d189737f9762feb25c44ef5b886bef833e31a702af6be4748;
const H_SELECTOR: felt252 = 0x366932420cc6e9072394bef2c036ad8972c44696fee29397bd5e2c06001f615;

fn reason(r: Array<felt252>) -> felt252 {
    let mut acc = 0;
    for x in r.span() {
        acc += *x;
    }
    acc
}

#[inline(never)]
fn call(n: felt252) -> felt252 {
    let to = contract_address_const::<0x111>();
    match call_contract_syscall(to, F_SELECTOR, array![n].span()) {
        Result::Ok(ret) => *ret.at(0),
        Result::Err(r) => reason(r),
    }
}

#[inline(never)]
fn lib_call(n: felt252) -> felt252 {
    match library_call_syscall(class_hash_const::<0x222>(), G_SELECTOR, array![n, n].span()) {
        Result::Ok(ret) => *ret.at(0),
        Result::Err(r) => reason(r),
    }
}

#[inline(never)]
fn deploy(salt: felt252) -> felt252 {
    match deploy_syscall(class_hash_const::<0x333>(), salt, array![1, 2].span(), false) {
        Result::Ok((addr, ret)) => addr.into() + ret.len().into(),
        Result::Err(r) => reason(r),
    }
}

#[inline(never)]
fn replace(h: felt252) -> felt252 {
    match replace_class_syscall(h.try_into().unwrap()) {
        Result::Ok(()) => 0,
        Result::Err(r) => reason(r),
    }
}

#[inline(never)]
fn class_at(a: felt252) -> felt252 {
    match get_class_hash_at_syscall(a.try_into().unwrap()) {
        Result::Ok(h) => h.into(),
        Result::Err(r) => reason(r),
    }
}

#[inline(never)]
fn meta(run: bool) -> felt252 {
    if !run {
        return 0;
    }
    let to = contract_address_const::<0x444>();
    match meta_tx_v0_syscall(to, H_SELECTOR, array![1].span(), array![2, 3].span()) {
        Result::Ok(ret) => ret.len().into(),
        Result::Err(r) => reason(r),
    }
}

fn main() -> felt252 {
    call(5) + lib_call(6) + deploy(7) + replace(0x555) + class_at(0x666) + meta(false)
}
