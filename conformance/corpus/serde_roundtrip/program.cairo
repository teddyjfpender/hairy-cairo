// Serde: serialize a calldata-shaped struct (u256, nested struct, array,
// option) to felt252s and deserialize it back, as contract ABIs do.
#[derive(Copy, Drop, Serde, PartialEq)]
struct Fee {
    max_amount: u128,
    max_price_per_unit: u128,
}

#[derive(Drop, Serde, PartialEq)]
struct Order {
    owner: felt252,
    amount: u256,
    fee: Fee,
    path: Array<felt252>,
    deadline: Option<u64>,
}

#[inline(never)]
fn roundtrip(order: @Order) -> (u32, felt252, bool) {
    let mut out: Array<felt252> = array![];
    order.serialize(ref out);
    let len = out.len();
    let mut span = out.span();
    let back: Order = Serde::deserialize(ref span).unwrap();
    let mut checksum = 0;
    for x in out.span() {
        checksum = checksum * 3 + *x;
    };
    (len, checksum, @back == order && span.is_empty())
}

fn main() -> (u32, felt252, bool) {
    let order = Order {
        owner: 0x0123456789abcdef,
        amount: 0x2_00000000000000000000000000000005,
        fee: Fee { max_amount: 10000, max_price_per_unit: 7 },
        path: array!['ETH', 'USDC', 'STRK'],
        deadline: Option::Some(1_700_000_000),
    };
    roundtrip(@order)
}
