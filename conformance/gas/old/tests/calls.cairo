use snforge_std::{ContractClassTrait, DeclareResultTrait, declare};
use till::{ITillDispatcher, ITillDispatcherTrait};

fn deploy() -> ITillDispatcher {
    let class = declare("Till").unwrap().contract_class();
    let (contract_address, _) = class.deploy(@array![]).unwrap();
    ITillDispatcher { contract_address }
}

#[test]
fn pays() {
    let till = deploy();
    till.pay(5);
    till.pay(6);
}

#[test]
fn small_fee() {
    assert!(deploy().fee(7) == 1);
}

#[test]
fn large_fee() {
    assert!(deploy().fee(70000) > 1);
}

#[test]
fn hashes() {
    let mut words: Array<u64> = array![];
    for i in 0..34_u64 {
        words.append(i);
    }
    deploy().hash(words.span());
}

#[test]
fn relays() {
    deploy().relay(deploy().contract_address, 5);
}

#[test]
fn repeats() {
    deploy().repeat(5);
}

#[test]
fn counts() {
    let till = deploy();
    till.count([5, 6, 5, 7, 5].span());
    till.count([5, 6].span());
}
