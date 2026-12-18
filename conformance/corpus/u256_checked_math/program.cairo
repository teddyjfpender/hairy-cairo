// SafeMath-style u256 arithmetic: checked add / sub / mul and division by a
// non-zero, with saturating fallbacks, over a batch of operand pairs.
use core::num::traits::{CheckedAdd, CheckedMul, CheckedSub, Bounded};

#[inline(never)]
fn combine(a: u256, b: u256) -> (u256, u32) {
    let mut failures: u32 = 0;
    let sum = match a.checked_add(b) {
        Option::Some(v) => v,
        Option::None => { failures += 1; Bounded::MAX },
    };
    let diff = match a.checked_sub(b) {
        Option::Some(v) => v,
        Option::None => { failures += 1; 0 },
    };
    let prod = match a.checked_mul(b) {
        Option::Some(v) => v,
        Option::None => { failures += 1; Bounded::MAX },
    };
    let quot = match b.try_into() {
        Option::Some(nz) => {
            let (q, _) = DivRem::div_rem(a, nz);
            q
        },
        Option::None => { failures += 1; 0 },
    };
    ((sum ^ diff) ^ (prod & 0xffffffffffffffff) ^ quot, failures)
}

fn main() -> (u256, u32) {
    let pairs = array![
        (5_u256, 7_u256),
        (0x1_00000000000000000000000000000000, 0xffffffffffffffffffffffffffffffff),
        (Bounded::MAX, 1),
        (0x1_0000000000000000_0000000000000000_0000000000000000, 0x1_0000000000000000_0000000000000000),
        (123456789, 0),
    ];
    let mut acc: u256 = 0;
    let mut failures: u32 = 0;
    for (a, b) in pairs {
        let (v, f) = combine(a, b);
        acc = acc ^ v;
        failures += f;
    };
    (acc, failures)
}
