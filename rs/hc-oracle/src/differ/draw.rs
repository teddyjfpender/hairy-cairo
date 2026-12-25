//! Values for inputs: borders of the types, constants of the two programs and repeated values.

use std::hash::{Hash, Hasher};

use cairo_vm::Felt252;
use num_bigint::BigUint;

use super::host::{Answer, Call, Kind};

/// A small generator of random numbers (`splitmix64`). The same seed gives the same inputs.
#[derive(Clone, Debug)]
pub(super) struct Random(pub(super) u64);

impl Random {
    pub(super) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n`.
    pub(super) fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n.max(1)).unwrap_or(1)).unwrap_or(0)
    }

    /// True in `percent` of the cases.
    pub(super) fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub(super) fn pick<T: Copy>(&mut self, items: &[T]) -> Option<T> {
        (!items.is_empty()).then(|| items[self.below(items.len())])
    }

    fn wide(&mut self) -> BigUint {
        (0..4).fold(BigUint::ZERO, |n, _| (n << 64) + self.next())
    }
}

/// 2 to the power of `bits`.
pub(super) fn power(bits: u32) -> BigUint {
    BigUint::from(1u8) << bits
}

/// The largest value of a felt.
pub(super) fn largest() -> BigUint {
    Felt252::MAX.to_biguint()
}

/// What new values are made of.
#[derive(Clone, Debug, Default)]
pub(super) struct Pool {
    /// Constants of both programs.
    pub(super) constants: Vec<Felt252>,
    /// Constants that only one of the programs has. A change often comes with one.
    pub(super) changed: Vec<Felt252>,
}

/// Answers for one input that depend on the question and the seed, and not on the order.
#[derive(Clone, Debug)]
pub(super) struct Draw {
    pub(super) seed: u64,
    /// Draw stored values that the input does not say. Without it they are zero.
    pub(super) storage: bool,
    /// Draw answers that the input does not say. Without it a call returns 1.
    pub(super) answers: bool,
    /// Values that the input has already: arguments and addresses.
    pub(super) used: Vec<Felt252>,
    pub(super) pool: std::sync::Arc<Pool>,
}

impl Draw {
    fn random(&self, question: &impl Hash) -> Random {
        // The keys of this hasher are fixed.
        let mut hasher = std::hash::DefaultHasher::new();
        (self.seed, question).hash(&mut hasher);
        Random(hasher.finish())
    }

    pub(super) fn stored(&self, key: &Felt252) -> Felt252 {
        if self.storage {
            let mut random = self.random(key);
            if random.chance(35) { Felt252::ZERO } else { self.value(&mut random) }
        } else {
            Felt252::ZERO
        }
    }

    pub(super) fn answer(&self, call: &Call) -> Answer {
        let mut random = self.random(call);
        if !self.answers {
            return Answer { fails: false, data: vec![Felt252::ONE] };
        }
        // The class hash of an address without a contract is 0.
        let fails = call.kind != "class hash" && random.chance(5);
        let length = [1, 1, 1, 2, 2, 3, 4, 0][random.below(8)];
        let data = (0..length)
            .map(|_| match random.below(3) {
                0 => Felt252::ONE,
                1 => Felt252::ZERO,
                _ => self.value(&mut random),
            })
            .collect();
        Answer { fails, data }
    }

    /// A value whose type is not known.
    pub(super) fn value(&self, random: &mut Random) -> Felt252 {
        match random.below(10) {
            0..3 => Felt252::from(random.below(12)),
            3..6 => {
                let value = random.pick(&self.used).unwrap_or(Felt252::ONE);
                if random.chance(80) { value } else { value + Felt252::ONE }
            }
            6 | 7 => self.constant(random),
            _ => Felt252::from(number(random, &power([8, 32, 64, 128][random.clone().below(4)]))),
        }
    }

    /// A value for a field of the execution info.
    pub(super) fn field(&self, kind: Kind, random: &mut Random) -> Vec<Felt252> {
        match kind {
            Kind::Felt | Kind::Address | Kind::Bits(_) => vec![fit(kind, self.value(random))],
            Kind::List => (0..random.below(4)).map(|_| self.value(random)).collect(),
            Kind::Bounds => {
                let bounds = [Kind::Felt, Kind::Bits(64), Kind::Bits(128)];
                let count = 3 * random.below(4);
                bounds.into_iter().cycle().take(count).map(|k| fit(k, self.value(random))).collect()
            }
        }
    }

    /// A constant of the programs or a neighbour of one.
    pub(super) fn constant(&self, random: &mut Random) -> Felt252 {
        let list = if !self.pool.changed.is_empty() && random.chance(60) {
            &self.pool.changed
        } else {
            &self.pool.constants
        };
        let value = random.pick(list).unwrap_or(Felt252::ONE);
        match random.below(6) {
            0 => value + Felt252::ONE,
            1 => value - Felt252::ONE,
            _ => value,
        }
    }

    /// A value below `end`.
    pub(super) fn below(&self, random: &mut Random, end: &BigUint) -> BigUint {
        let used = match random.below(10) {
            0 | 1 => random.pick(&self.used),
            2..5 => Some(self.constant(random)),
            _ => None,
        };
        match used.map(|value| value.to_biguint()) {
            Some(value) if value < *end => value,
            _ => number(random, end),
        }
    }
}

/// A value that a field of one felt can have.
pub(super) fn fit(kind: Kind, value: Felt252) -> Felt252 {
    let bits = match kind {
        Kind::Address => 251,
        Kind::Bits(bits) => bits,
        _ => return value,
    };
    Felt252::from(value.to_biguint() % power(bits))
}

/// A number below `end`: small, near the end, near a power of two or anywhere.
fn number(random: &mut Random, end: &BigUint) -> BigUint {
    let small = BigUint::from(random.below(12));
    let value = match random.below(8) {
        0..3 => small,
        3 | 4 if small < *end => end - 1u8 - small,
        5 => {
            let bits = u32::try_from(random.below(usize::try_from(end.bits()).unwrap_or(1)));
            power(bits.unwrap_or(0)) + small
        }
        _ => random.wide(),
    };
    value % end
}
