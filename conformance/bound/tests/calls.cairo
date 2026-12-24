//! Each test makes one measured call of the function in its name, close to the dearest one.

use limits::{ICountsDispatcher, ICountsDispatcherTrait, ILimitsDispatcher, ILimitsDispatcherTrait};
use snforge_std::{ContractClassTrait, DeclareResultTrait, declare};

fn deploy() -> ILimitsDispatcher {
    let class = declare("Limits").unwrap().contract_class();
    let (contract_address, _) = class.deploy(@array![7]).unwrap();
    ILimitsDispatcher { contract_address }
}

fn counts() -> ICountsDispatcher {
    let class = declare("Counts").unwrap().contract_class();
    let (contract_address, _) = class.deploy(@array![]).unwrap();
    ICountsDispatcher { contract_address }
}

const MAX: u128 = 0xffffffffffffffffffffffffffffffff;

#[test]
fn fixed_read() {
    deploy().fixed_read();
}

#[test]
fn fixed_branch_low() {
    deploy().fixed_branch(99);
}

#[test]
fn fixed_branch_middle() {
    deploy().fixed_branch(999);
}

#[test]
fn fixed_branch_high() {
    deploy().fixed_branch(99999);
}

#[test]
fn fixed_range() {
    deploy().fixed_range(-1);
}

#[test]
fn fixed_while() {
    deploy().fixed_while(MAX);
}

#[test]
fn fixed_down() {
    deploy().fixed_down(0xffffffffffffffff);
}

#[test]
fn fixed_break_late() {
    deploy().fixed_break(1);
}

#[test]
fn fixed_break_early() {
    deploy().fixed_break(0);
}

#[test]
fn fixed_nested() {
    deploy().fixed_nested(MAX - 100);
}

#[test]
fn fixed_span() {
    deploy().fixed_span(MAX);
}

#[test]
fn fixed_event() {
    deploy().fixed_event(0xffffffffffffffffffffffffffffffffffffffff);
}

#[test]
fn fixed_events() {
    deploy().fixed_events(MAX);
}

#[test]
fn fixed_choice_high() {
    deploy().fixed_choice(MAX, true);
}

#[test]
fn fixed_choice_low() {
    deploy().fixed_choice(MAX, false);
}

#[test]
fn fixed_keccak() {
    deploy().fixed_keccak(0xffffffffffffffff);
}

#[test]
fn fixed_sha() {
    deploy().fixed_sha(0xffffffff);
}

#[test]
fn fixed_curve() {
    deploy().fixed_curve(12345678901234567890);
}

#[test]
fn fixed_power() {
    deploy().fixed_power(MAX);
}

#[test]
fn fixed_dict() {
    counts().fixed_dict(-5);
}

#[test]
fn fixed_pair() {
    deploy().fixed_pair(-5);
}

#[test]
fn fixed_message() {
    deploy().fixed_message(-5);
}

#[test]
fn fixed_signed() {
    deploy().fixed_signed(100);
}

#[test]
fn fixed_casts() {
    deploy().fixed_casts();
}

#[test]
fn open_count_12() {
    deploy().open_count(12);
}

#[test]
fn open_nested_9() {
    deploy().open_nested(9);
}

#[test]
fn open_words_11() {
    deploy().open_words(array![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].span());
}

#[test]
fn open_event_5() {
    deploy().open_event(array![1, 2, 3, 4, 5].span());
}

#[test]
fn open_keccak_17() {
    deploy().open_keccak(array![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].span());
}

#[test]
fn open_power_15() {
    deploy().open_power(MAX, 15);
}

#[test]
fn open_text_70() {
    deploy().open_text("0123456789012345678901234567890123456789012345678901234567890123456789");
}

#[test]
fn open_call() {
    let to = deploy();
    to.open_call(to.contract_address, 0xffffffffffffffffffffffffffffffffffffffff);
}

#[test]
fn open_calls_3() {
    let to = deploy();
    to.open_calls(to.contract_address, 3);
}

#[test]
fn open_library() {
    let class = *declare("Limits").unwrap().contract_class().class_hash;
    deploy().open_library(class, 9);
}

#[test]
fn open_deploy() {
    let class = *declare("Limits").unwrap().contract_class().class_hash;
    deploy().open_deploy(class, 9);
}

#[test]
fn open_dict_8() {
    counts().open_dict(array![1, 2, 3, 1, 1, 2, 7, 8].span());
}
