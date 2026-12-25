//! What operations compute on numbers: one table that a search evaluates and a solver reads.
//!
//! The table is a search aid. A run on the VM confirms each counterexample that comes from it, and
//! `hc rule` compares each sample with it.

use hc_compile::registry::prime;
use num_bigint::BigInt;

/// How two numbers become one. Quotients round down, and no divisor here is negative.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::engine) enum Sign {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Xor,
    Or,
}

/// A number that an operation computes from its operands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::engine) enum Term {
    /// Operand number `i`, without cursors.
    Operand(usize),
    Is(BigInt),
    Pair(Sign, Box<Term>, Box<Term>),
}

/// When an operation takes a branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::engine) enum When {
    Always,
    Less(Term, Term),
    Equal(Term, Term),
    /// The number is between these two, or one of them.
    Within(Term, BigInt, BigInt),
}

/// A branch with its results. The first way whose condition holds counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::engine) struct Way {
    pub(in crate::engine) when: When,
    pub(in crate::engine) branch: usize,
    pub(in crate::engine) outs: Vec<Term>,
}

fn pair(sign: Sign, a: &Term, b: &Term) -> Term {
    Term::Pair(sign, Box::new(a.clone()), Box::new(b.clone()))
}

fn way(when: When, branch: usize, outs: Vec<Term>) -> Way {
    Way { when, branch, outs }
}

fn always(outs: Vec<Term>) -> Vec<Way> {
    vec![way(When::Always, 0, outs)]
}

/// The word operations are the same for each of these.
pub(super) fn word(name: &str) -> Option<(u32, &str)> {
    let (bits, rest) = name.strip_prefix('u')?.split_once('_')?;
    Some((bits.parse().ok().filter(|n| [8, 16, 32, 64, 128].contains(n))?, rest))
}

/// The ways of an operation, if this table has it. `fits` is the range of its first result.
pub(in crate::engine) fn ways(name: &str, fits: Option<&(BigInt, BigInt)>) -> Option<Vec<Way>> {
    use Sign::{Add, And, Div, Mul, Or, Rem, Sub, Xor};
    let (a, b) = (&Term::Operand(0), &Term::Operand(1));
    let zero = Term::Is(BigInt::ZERO);
    let field = |sign| always(vec![pair(Rem, &pair(sign, a, b), &Term::Is(prime()))]);
    let divided = || always(vec![pair(Div, a, b), pair(Rem, a, b)]);
    let is_zero = || {
        vec![
            way(When::Equal(a.clone(), zero.clone()), 0, vec![]),
            way(When::Always, 1, vec![a.clone()]),
        ]
    };
    // The value goes on if it is in the range, and otherwise `other` does.
    let inside = |lo: BigInt, hi: BigInt, other: Vec<Term>| {
        vec![way(When::Within(a.clone(), lo, hi), 0, vec![a.clone()]), way(When::Always, 1, other)]
    };
    if super::moves(name) {
        return Some(always(vec![a.clone()]));
    }
    if let Some((bits, rest)) = word(name) {
        let limit = Term::Is(BigInt::from(1) << bits);
        return match rest {
            "overflowing_add" => {
                let sum = pair(Add, a, b);
                Some(vec![
                    way(When::Less(sum.clone(), limit.clone()), 0, vec![sum.clone()]),
                    way(When::Always, 1, vec![pair(Sub, &sum, &limit)]),
                ])
            }
            "overflowing_sub" => {
                let difference = pair(Sub, a, b);
                Some(vec![
                    way(When::Less(a.clone(), b.clone()), 1, vec![pair(Add, &difference, &limit)]),
                    way(When::Always, 0, vec![difference]),
                ])
            }
            "safe_divmod" => Some(divided()),
            "eq" => Some(vec![
                way(When::Equal(a.clone(), b.clone()), 1, vec![]),
                way(When::Always, 0, vec![]),
            ]),
            "wide_mul" => Some(always(vec![pair(Mul, a, b)])),
            "is_zero" => Some(is_zero()),
            "try_from_felt252" if bits < 128 => {
                Some(inside(BigInt::ZERO, (BigInt::from(1) << bits) - 1, vec![]))
            }
            _ => None,
        };
    }
    Some(match name {
        "felt252_add" => field(Add),
        "felt252_sub" => field(Sub),
        "felt252_mul" => field(Mul),
        "bounded_int_add" => always(vec![pair(Add, a, b)]),
        "bounded_int_sub" => always(vec![pair(Sub, a, b)]),
        "bounded_int_mul" => always(vec![pair(Mul, a, b)]),
        "bounded_int_div_rem" => divided(),
        "felt252_is_zero" | "bounded_int_is_zero" => is_zero(),
        "bitwise" => always([And, Xor, Or].map(|sign| pair(sign, a, b)).to_vec()),
        "u128s_from_felt252" => {
            let limit: BigInt = BigInt::from(1) << 128;
            let wide = [Div, Rem].map(|sign| pair(sign, a, &Term::Is(limit.clone())));
            inside(BigInt::ZERO, limit - 1, wide.to_vec())
        }
        "downcast" => {
            let (lo, hi) = fits?;
            inside(lo.clone(), hi.clone(), vec![])
        }
        "bounded_int_constrain" => {
            // The first result has the lower part of the range of the operand.
            let (_, hi) = fits?;
            vec![
                way(When::Less(Term::Is(hi.clone()), a.clone()), 1, vec![a.clone()]),
                way(When::Always, 0, vec![a.clone()]),
            ]
        }
        _ => return None,
    })
}

impl Term {
    fn value(&self, args: &[BigInt]) -> Option<BigInt> {
        Some(match self {
            Self::Operand(i) => args.get(*i)?.clone(),
            Self::Is(n) => n.clone(),
            Self::Pair(sign, a, b) => {
                let (a, b) = (a.value(args)?, b.value(args)?);
                match sign {
                    Sign::Add => a + b,
                    Sign::Sub => a - b,
                    Sign::Mul => a * b,
                    Sign::Div | Sign::Rem => {
                        if b <= BigInt::ZERO {
                            return None;
                        }
                        let rest = ((&a % &b) + &b) % &b;
                        if *sign == Sign::Rem { rest } else { (a - rest) / b }
                    }
                    Sign::And => a & b,
                    Sign::Xor => a ^ b,
                    Sign::Or => a | b,
                }
            }
        })
    }
}

/// The branch and the results of an operation on numbers.
pub(in crate::engine) fn outcome(
    name: &str,
    args: &[BigInt],
    fits: Option<&(BigInt, BigInt)>,
) -> Option<(usize, Vec<BigInt>)> {
    for way in ways(name, fits)? {
        let holds = match &way.when {
            When::Always => true,
            When::Less(a, b) => a.value(args)? < b.value(args)?,
            When::Equal(a, b) => a.value(args)? == b.value(args)?,
            When::Within(a, lo, hi) => {
                let a = a.value(args)?;
                *lo <= a && a <= *hi
            }
        };
        if holds {
            let outs = way.outs.iter().map(|t| t.value(args)).collect::<Option<_>>()?;
            return Some((way.branch, outs));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use hc_compile::registry::prime;
    use num_bigint::BigInt;

    use super::outcome;

    fn run(name: &str, args: &[i64]) -> Option<(usize, Vec<BigInt>)> {
        let args: Vec<_> = args.iter().copied().map(BigInt::from).collect();
        outcome(name, &args, Some(&(0.into(), 9.into())))
    }

    #[test]
    fn operations_compute_what_the_vm_does() {
        let gives =
            |b: usize, outs: &[i64]| Some((b, outs.iter().copied().map(BigInt::from).collect()));
        assert_eq!(run("u8_overflowing_add", &[250, 6]), gives(1, &[0]));
        assert_eq!(run("u8_overflowing_add", &[250, 5]), gives(0, &[255]));
        assert_eq!(run("u8_overflowing_sub", &[0, 1]), gives(1, &[255]));
        assert_eq!(run("u64_safe_divmod", &[17, 5]), gives(0, &[3, 2]));
        assert_eq!(run("u64_safe_divmod", &[17, 0]), None);
        assert_eq!(run("u64_eq", &[5, 5]), gives(1, &[]));
        assert_eq!(run("u32_is_zero", &[4]), gives(1, &[4]));
        assert_eq!(run("bounded_int_sub", &[3, 5]), gives(0, &[-2]));
        assert_eq!(run("felt252_sub", &[3, 5]), Some((0, vec![prime() - 2])));
        assert_eq!(run("bitwise", &[12, 10]), gives(0, &[8, 6, 14]));
        assert_eq!(run("downcast", &[9]), gives(0, &[9]));
        assert_eq!(run("downcast", &[10]), gives(1, &[]));
        assert_eq!(run("bounded_int_constrain", &[-4]), gives(0, &[-4]));
        assert_eq!(run("bounded_int_constrain", &[10]), gives(1, &[10]));
        assert_eq!(run("upcast", &[10]), gives(0, &[10]));
        assert_eq!(run("pedersen", &[1, 2]), None);
    }
}
