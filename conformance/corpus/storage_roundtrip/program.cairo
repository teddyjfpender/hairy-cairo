use starknet::StorageAddress;

#[inline(never)]
fn roundtrip(x: felt252) -> felt252 {
    let address: StorageAddress = x.try_into().unwrap();
    address.into()
}

fn main() -> felt252 {
    roundtrip(0x11223344)
}
