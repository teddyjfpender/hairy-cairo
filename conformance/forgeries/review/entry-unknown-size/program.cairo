// Review counterexample base: complete-scope variant. `a: felt252` precedes `p: EcPoint`, whose
// size (2 cells upstream) is outside the checker's claimable-size table.
use core::ec::EcPoint;

#[inline(never)]
fn twice(a: felt252, p: EcPoint) -> felt252 {
    let _ = p;
    a + a
}

fn main(a: felt252, p: EcPoint) -> felt252 {
    twice(a, p)
}
