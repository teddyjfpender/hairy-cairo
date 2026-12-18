// ContractAddress and ClassHash: constants, checked conversions from felt252 and back.
#[feature("deprecated-starknet-consts")]
use starknet::class_hash::class_hash_const;
#[feature("deprecated-starknet-consts")]
use starknet::contract_address::contract_address_const;
use starknet::{ClassHash, ContractAddress};

#[inline(never)]
fn to_address(raw: felt252) -> felt252 {
    let a: Option<ContractAddress> = raw.try_into();
    match a {
        Option::Some(a) => a.into(),
        Option::None => 1,
    }
}

#[inline(never)]
fn to_class_hash(raw: felt252) -> felt252 {
    let h: Option<ClassHash> = raw.try_into();
    match h {
        Option::Some(h) => h.into(),
        Option::None => 2,
    }
}

#[inline(never)]
fn consts() -> felt252 {
    let a: felt252 = contract_address_const::<0xabc>().into();
    let h: felt252 = class_hash_const::<0xdef>().into();
    a + h
}

fn main() -> felt252 {
    to_address(0x123) + to_address(-1) + to_address(0x800000000000000000000000000000000000000000000000000000000000000)
        + to_class_hash(0x456) + to_class_hash(-5) + consts()
}
