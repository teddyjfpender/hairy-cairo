// Constant-product AMM swaps (x * y = k) with a 0.3% fee on u256 reserves.
#[derive(Copy, Drop)]
struct Pool {
    reserve_in: u256,
    reserve_out: u256,
}

#[inline(never)]
fn get_amount_out(pool: Pool, amount_in: u256) -> u256 {
    let amount_in_with_fee = amount_in * 997;
    let numerator = amount_in_with_fee * pool.reserve_out;
    let denominator = pool.reserve_in * 1000 + amount_in_with_fee;
    numerator / denominator
}

#[inline(never)]
fn swap(pool: Pool, amount_in: u256) -> (Pool, u256) {
    let out = get_amount_out(pool, amount_in);
    assert(out < pool.reserve_out, 'insufficient liquidity');
    (Pool { reserve_in: pool.reserve_in + amount_in, reserve_out: pool.reserve_out - out }, out)
}

fn main() -> (u256, u256, u256) {
    let mut pool = Pool {
        reserve_in: 5_000_000_000_000_000_000_000,
        reserve_out: 12_500_000_000_000,
    };
    let mut total_out: u256 = 0;
    let mut i: u32 = 0;
    while i != 6 {
        let (next, out) = swap(pool, 100_000_000_000_000_000_000);
        pool = next;
        total_out += out;
        i += 1;
    };
    (pool.reserve_in, pool.reserve_out, total_out)
}
