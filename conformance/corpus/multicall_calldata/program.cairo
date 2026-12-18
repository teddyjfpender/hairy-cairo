// Account multicall: deserialize Array<Call> from flat calldata (to, selector,
// calldata span), as __execute__ does, and fold over the calls.
#[derive(Drop, Serde)]
struct Call {
    to: felt252,
    selector: felt252,
    calldata: Span<felt252>,
}

#[inline(never)]
fn decode(mut calldata: Span<felt252>) -> Array<Call> {
    Serde::<Array<Call>>::deserialize(ref calldata).expect('bad calldata')
}

fn main() -> (u32, u32, felt252) {
    let calldata = array![
        3, // three calls
        0x49d36570d4e46f48e99674bd3fcc84644ddd6b96f7c741b1562b82f9e004dc7, 'transfer', 3, 0xabc, 1000, 0,
        0x4718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d, 'approve', 3, 0xdef, 5, 0,
        0x1234, 'swap', 0,
    ];
    let calls = decode(calldata.span());
    // Counted in the loop rather than with calls.len(): hc-check does not yet accept the
    // certificate of a store_temp of Array<Call>'s length (a `/ 4` reference).
    let mut n_calls: u32 = 0;
    let mut args: u32 = 0;
    let mut digest = 0;
    for call in calls.span() {
        n_calls += 1;
        args += (*call.calldata).len();
        digest = digest * 31 + *call.selector + *call.to;
        for x in *call.calldata {
            digest += *x;
        };
    };
    (n_calls, args, digest)
}
