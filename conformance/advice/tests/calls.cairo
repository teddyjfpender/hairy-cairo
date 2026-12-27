use shop::{IShopDispatcher, IShopDispatcherTrait};
use snforge_std::{
    ContractClassTrait, DeclareResultTrait, EventSpyTrait, MessageToL1SpyTrait, declare, spy_events,
    spy_messages_to_l1,
};
use starknet::ContractAddress;

fn deploy() -> IShopDispatcher {
    let class = declare("Shop").unwrap().contract_class();
    let (contract_address, _) = class.deploy(@array![]).unwrap();
    IShopDispatcher { contract_address }
}

fn user(id: felt252) -> ContractAddress {
    id.try_into().unwrap()
}

#[test]
fn values() {
    let shop = deploy();
    assert_eq!(shop.good_read(5), 999995);
    assert_eq!(shop.good_written(5), 10);
    assert_eq!(shop.good_read(5), 999985);
    assert_eq!(shop.good_call(3), 4);
    assert_eq!(shop.good_loop(4), 0);
    assert_eq!(shop.good_division(12345), 357);
    assert_eq!(shop.good_product(3650, 20, 7), 340);
    assert_eq!(shop.trap_product(3650, 20), 200);
    assert_eq!(shop.trap_neighbours(), 0);
    assert_eq!(shop.good_clone(array![1, 0, 3, 4, 5]), 4);
}

#[test]
fn addresses() {
    let shop = deploy();
    shop.good_address(user(1), 5);
    shop.good_address(user(1), 6);
    shop.good_nested_address(user(1), 5);
    assert_eq!(shop.trap_other_key(user(1), user(2)), 22);
}

#[test]
fn infos() {
    let shop = deploy();
    assert!(!shop.good_info(user(1)));
    let (_, time) = shop.good_infos();
    assert_eq!(time, 0);
}

#[test]
fn orders() {
    assert_eq!(deploy().good_order(3, 1000), 0);
}

#[test]
fn small_branch() {
    let shop = deploy();
    assert_eq!(shop.good_branch(0), 0);
    assert_eq!(shop.trap_branch(0), 0);
}

#[test]
fn large_branch() {
    let shop = deploy();
    assert_eq!(shop.good_branch(1000), 12994);
    assert_eq!(shop.trap_branch(1000), 12994);
}

// Each of these fails if the value from before the change is used again.
#[test]
fn traps() {
    let shop = deploy();
    assert_eq!(shop.trap_outside(shop.contract_address), 1);
    assert_eq!(shop.trap_hidden_write(), 3);
    assert_eq!(shop.trap_macro(), 5);
    assert_eq!(shop.trap_branch_read(9), 6);
    assert_eq!(shop.trap_store(), 44);
    assert_eq!(shop.trap_loop_call(shop.contract_address, 3), 126);
    assert_eq!(shop.trap_call(1), 11);
    assert_eq!(shop.trap_loop_write(3), 36);
    assert_eq!(shop.trap_text(), 0);
    assert!(shop.trap_member(4));
    assert_eq!(shop.trap_clone(array![1, 0, 3]), 5);
}

#[test]
fn trap_keys() {
    let shop = deploy();
    shop.good_address(user(1), 5);
    shop.good_address(user(2), 7);
    assert_eq!(shop.trap_new_key(array![user(1), user(2)].span()), 12);
    assert_eq!(shop.trap_shadow(user(1), user(2)), 12);
    assert_eq!(shop.trap_two_functions(user(1)), 7);
    // The two keys are the same place.
    assert_eq!(shop.trap_other_key(user(1), user(1)), 11);
}

#[test]
fn ways() {
    let shop = deploy();
    shop.good_written(8);
    assert_eq!(shop.good_both_ways(9), 24);
    assert_eq!(shop.good_both_ways(1), 32);
    assert_eq!(shop.good_nested_ways(0), 32);
    assert_eq!(shop.good_nested_ways(9), 40);
    assert_eq!(shop.good_nested_ways(1), 33);
    assert_eq!(shop.good_two_reads(), 16);
    assert_eq!(shop.good_core(7), 32);
    assert_eq!(shop.good_after_condition(9), 16);
    assert_eq!(shop.good_after_condition(1), 32);
}

#[test]
fn trap_ways() {
    let shop = deploy();
    assert_eq!(shop.trap_ways(9), 2);
    assert_eq!(shop.trap_ways(1), 3);
    assert_eq!(shop.trap_early_end(9), 2);
    assert_eq!(shop.trap_early_end(1), 1);
    assert_eq!(shop.trap_packed(127), 240);
    assert_eq!(shop.trap_raw_read(), 10);
}

#[test]
fn members() {
    let shop = deploy();
    assert_eq!(shop.trap_whole(), 0);
    assert!(!shop.good_member());
    assert!(shop.good_member());
    assert_eq!(shop.trap_whole(), 6);
    assert!(shop.trap_member(2));
    assert_eq!(shop.good_direct_member(2), 3);
}

#[test]
fn pools() {
    let shop = deploy();
    shop.new_pool(1, 10);
    assert_eq!(shop.good_changed(1, 1), 0);
    assert_eq!(shop.good_changed(1, 4), 30);
    assert_eq!(shop.whole_pool(1), (100, 40, 4));
    assert_eq!(shop.good_assigned(1, 5), 105);
    assert_eq!(shop.whole_pool(1), (105, 40, 7));
    shop.good_rest(1);
    assert_eq!(shop.whole_pool(1), (105, 40, 5));
    assert_eq!(shop.good_two_names(1, 2), 105);
    shop.trap_changed(1);
    assert_eq!(shop.whole_pool(1), (105, 40, 9));
    shop.trap_moved(1);
    assert_eq!(shop.whole_pool(2), (105, 40, 9));
    shop.trap_late_value(1);
    assert_eq!(shop.whole_pool(1), (40, 1, 9));
}

#[test]
fn sent() {
    let shop = deploy();
    let (mut events, mut messages) = (spy_events(), spy_messages_to_l1());
    assert_eq!(shop.trap_event(5), 10);
    assert_eq!(shop.trap_message(5), 10);
    assert_eq!(events.get_events().events.len(), 2);
    assert_eq!(messages.get_messages().messages.len(), 2);
}

// The name of a value means something else at the second place.
#[test]
fn names() {
    let shop = deploy();
    assert_eq!(shop.good_two_divisions(12345, 67089), 12673539);
    assert_eq!(shop.trap_new_operand(12345), 23);
    assert_eq!(shop.trap_operand_between(12345), 30);
    assert_eq!(shop.trap_new_state(), 90);
    assert_eq!(shop.trap_closure(shop.contract_address), 13);
    assert!(shop.trap_pointer(4));
}

#[test]
fn width() {
    let shop = deploy();
    assert_eq!(shop.wide_values(7), 7);
    assert_eq!(shop.small_values(7), 7);
}

#[test]
fn trap_moves() {
    let shop = deploy();
    assert_eq!(shop.trap_stored_dispatcher(), 1);
    assert_eq!(shop.trap_loop_key(3), 0);
    assert_eq!(shop.trap_loop_key(0), 0);
    assert_eq!(shop.trap_loop_branch(3, 1), 0);
    assert_eq!(shop.trap_loop_branch(3, 0), 0);
    assert_eq!(shop.trap_new_name(12345, 1), 358);
    assert!(shop.trap_box(1));
}
