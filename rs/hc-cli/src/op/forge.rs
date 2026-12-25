//! A search for memory that a dishonest prover could write: values for every cell that the code
//! leaves open, for which all assertions and range checks hold but the result is wrong.
//!
//! The search eliminates linear equations. With one unknown left, it finds all values that pass
//! the range checks, including those where a sum or product wraps around the prime. With more, it
//! tries values that are likely to matter. So a result is always real, and the lack of one is a
//! proof only for an input where every choice was finite and tried.

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Euclid, One, Signed, Zero};

use super::path::{At, Linear, P, Path, Segment, Value, reduce};

fn floor(a: &BigInt, b: &BigInt) -> BigInt {
    if b.is_negative() { (-a).div_euclid(&-b) } else { a.div_euclid(b) }
}

fn ceiling(a: &BigInt, b: &BigInt) -> BigInt {
    -floor(&-a, b)
}

/// Memory that the checks accept.
#[derive(Debug, Clone)]
pub(super) struct Forgery {
    pub(super) branch: usize,
    /// Every cell that the code uses, apart from the arguments.
    pub(super) cells: Vec<(At, BigInt)>,
}

/// The result of a search on one input.
#[derive(Debug, Default)]
pub(super) struct Search {
    pub(super) found: Option<Forgery>,
    /// Every choice of the prover was tried or excluded.
    pub(super) exhausted: bool,
}

/// The right values of the owed cells for the other cells.
pub(super) type Owe<'a> = dyn Fn(&[Option<BigInt>]) -> Vec<(usize, BigInt)> + 'a;

/// Whether the cells of a result in a branch have values of their types.
pub(super) type Fits<'a> = dyn Fn(usize, &[BigInt]) -> bool + 'a;

/// What the honest result is.
pub(super) struct Truth<'a> {
    pub(super) branch: usize,
    pub(super) cells: &'a [Option<BigInt>],
    /// Cells that a later operation checks.
    pub(super) owed: &'a [usize],
    /// The right values of these cells for the other cells.
    pub(super) owe: &'a Owe<'a>,
    /// An output that the meaning leaves open still has a type.
    pub(super) fits: &'a Fits<'a>,
}

struct Hunt<'a> {
    truth: &'a Truth<'a>,
    /// Values to try for an unknown.
    pool: &'a [BigInt],
    budget: usize,
    exact: bool,
    path: &'a Path,
}

/// The constraints that are left, and the unknowns that are known by now.
#[derive(Clone)]
struct Open {
    /// The owed cells are still open.
    owes: bool,
    equations: Vec<Linear>,
    products: Vec<[Linear; 3]>,
    nonzero: Vec<Linear>,
    ranges: Vec<(Linear, u32)>,
    solved: BTreeMap<usize, Linear>,
}

/// Searches every path for a result that is not the honest one. `without` leaves out the range
/// checks of one instruction.
pub(super) fn search(
    paths: &[Path],
    truth: &Truth<'_>,
    pool: &[BigInt],
    budget: usize,
    without: Option<usize>,
) -> Search {
    let mut out = Search { found: None, exhausted: true };
    for path in paths {
        let mut hunt = Hunt { truth, pool, budget, exact: true, path };
        let open = Open {
            owes: path.branch == truth.branch && !truth.owed.is_empty(),
            equations: path.equations.clone(),
            products: path.products.clone(),
            nonzero: path.nonzero.clone(),
            ranges: path
                .ranges
                .iter()
                .zip(&path.checked)
                .filter(|(_, at)| Some(**at) != without)
                .map(|(range, _)| range.clone())
                .collect(),
            solved: BTreeMap::new(),
        };
        out.found = hunt.descend(open);
        out.exhausted &= hunt.exact;
        if out.found.is_some() {
            return out;
        }
    }
    out
}

impl Open {
    fn each(&mut self, mut f: impl FnMut(&mut Linear)) {
        self.equations.iter_mut().for_each(&mut f);
        self.products.iter_mut().flatten().for_each(&mut f);
        self.nonzero.iter_mut().for_each(&mut f);
        self.ranges.iter_mut().for_each(|(l, _)| f(l));
        self.solved.values_mut().for_each(&mut f);
    }

    fn assign(&mut self, u: usize, value: &Linear) {
        self.each(|l| l.replace(u, value));
        self.solved.insert(u, value.clone());
    }

    /// Eliminates what the equations give. False if they contradict each other.
    fn simplify(&mut self) -> bool {
        loop {
            while let Some(e) = self.equations.pop() {
                match e.solve() {
                    None if e.constant.is_zero() => {}
                    None => return false,
                    Some((u, value)) => self.assign(u, &value),
                }
            }
            let mut rest = Vec::new();
            for [a, b, c] in std::mem::take(&mut self.products) {
                if a.is_known() || b.is_known() {
                    let (n, l) = if a.is_known() { (&a, &b) } else { (&b, &a) };
                    self.equations.push(c.plus(l, &-&n.constant));
                } else {
                    rest.push([a, b, c]);
                }
            }
            self.products = rest;
            if self.equations.is_empty() {
                break;
            }
        }
        if self.nonzero.iter().any(|l| l.is_known() && l.constant.is_zero()) {
            return false;
        }
        self.nonzero.retain(|l| !l.is_known());
        if self.ranges.iter().any(|(l, bits)| l.is_known() && l.constant.bits() > u64::from(*bits))
        {
            return false;
        }
        self.ranges.retain(|(l, _)| !l.is_known());
        true
    }

    fn unknowns(&self) -> BTreeSet<usize> {
        let products = self.products.iter().flatten();
        let all = products.chain(&self.nonzero).chain(self.ranges.iter().map(|(l, _)| l));
        all.flat_map(|l| l.terms.keys().copied()).collect()
    }
}

fn bound(bits: u32) -> BigInt {
    BigInt::one() << bits
}

/// The values of one unknown for which every range check on it alone passes, as intervals of the
/// first checked expression, with that expression. The flag says that no interval is missing.
fn intervals(ranges: &[(Linear, u32)], u: usize) -> Option<(Linear, Vec<[BigInt; 2]>, bool)> {
    let alone = |l: &Linear| l.terms.len() == 1 && l.terms.contains_key(&u);
    let mine: Vec<_> = ranges.iter().filter(|(l, _)| alone(l)).collect();
    // The factor between two expressions. A small one leaves few intervals.
    let factor = |a: &Linear, b: &Linear| {
        let by_a = a.preimage(&BigInt::one()).zip(a.preimage(&BigInt::zero()));
        let slope = by_a.map_or_else(BigInt::zero, |(x, y)| &b.terms[&u] * (x - y));
        let slope = reduce(&slope);
        (&*P - &slope).min(slope)
    };
    let first = (0..mine.len()).min_by_key(|i| {
        let (base, bits) = mine[*i];
        (mine.iter().map(|(l, _)| factor(base, l)).max(), *bits)
    })?;
    let (base, bits) = mine[first];
    let others = mine.iter().enumerate().filter(|(i, _)| *i != first).map(|(_, m)| m);
    let mut found = vec![[BigInt::zero(), bound(*bits) - 1]];
    let mut complete = true;
    // Each other expression is `slope * base + shift` in the field.
    let mut lines: Vec<_> = others
        .filter_map(|(l, bits)| {
            let zero = l.plus(&Linear::known(&BigInt::zero()), &BigInt::one());
            let at = |v: BigInt| {
                let u_value = base.preimage(&v)?;
                let mut l = zero.clone();
                l.replace(u, &Linear::known(&u_value));
                Some(l.constant)
            };
            let shift = at(BigInt::zero())?;
            let slope = reduce(&(at(BigInt::one())? - &shift));
            let slope = if &slope * 2 > *P { slope - &*P } else { slope };
            Some((slope, shift, bound(*bits)))
        })
        .collect();
    lines.sort_by_key(|(slope, ..)| slope.abs());
    for (slope, shift, limit) in lines {
        let mut next = Vec::new();
        for [lo, hi] in &found {
            // 0 <= slope * v + shift - k * P < limit
            let ends = [&slope * lo + &shift, &slope * hi + &shift];
            let (low, high) = (ends.iter().min()?, ends.iter().max()?);
            let first = ceiling(&(low - &limit + 1i32), &P);
            let last = floor(high, &P);
            let count = &last - &first + 1i32;
            let few = count <= BigInt::from(64);
            complete &= few;
            let ks: Vec<BigInt> = if few {
                std::iter::successors(Some(first), |k| Some(k + 1i32))
                    .take_while(|k| *k <= last)
                    .collect()
            } else {
                let steps = (0..12).map(|i| &first + &count * i / 12i32);
                steps.chain([BigInt::zero(), last.clone()]).collect()
            };
            for k in ks {
                let (from, to) = (&k * &*P - &shift, &k * &*P - &shift + &limit - 1i32);
                let [a, b] = if slope.is_positive() {
                    [ceiling(&from, &slope), floor(&to, &slope)]
                } else {
                    [ceiling(&to, &slope), floor(&from, &slope)]
                };
                let (a, b) = (a.max(lo.clone()), b.min(hi.clone()));
                if a <= b {
                    next.push([a, b]);
                }
            }
        }
        if next.len() > 256 {
            next.truncate(256);
            complete = false;
        }
        found = next;
    }
    Some((base.clone(), found, complete))
}

impl Hunt<'_> {
    fn descend(&mut self, mut open: Open) -> Option<Forgery> {
        if self.budget == 0 {
            self.exact = false;
            return None;
        }
        self.budget -= 1;
        if !open.simplify() {
            return None;
        }
        if open.owes {
            let cells = self.outputs(&open);
            let owed = |i: &usize| self.truth.owed.contains(i);
            if (0..cells.len()).filter(|i| !owed(i)).all(|i| cells[i].is_known()) {
                let known = cells.iter().enumerate();
                let known: Vec<_> =
                    known.map(|(i, l)| (!owed(&i)).then(|| l.constant.clone())).collect();
                open.owes = false;
                for (i, value) in (self.truth.owe)(&known) {
                    open.equations.push(cells[i].minus(&Linear::known(&value)));
                }
                return self.descend(open);
            }
        }
        self.avoid_zero(&mut open);
        if let Some(cases) = split(&open) {
            return cases.into_iter().find_map(|case| {
                let mut next = open.clone();
                next.equations.push(case);
                self.descend(next)
            });
        }
        let unknowns = open.unknowns();
        let Some(&first) = unknowns.first() else { return self.judge(&open) };
        let in_products: BTreeSet<usize> =
            open.products.iter().flatten().flat_map(|l| l.terms.keys().copied()).collect();
        let u = in_products.first().copied().unwrap_or(first);
        for value in self.candidates(&open, u, unknowns.len() == 1 && in_products.is_empty()) {
            let mut next = open.clone();
            next.assign(u, &Linear::known(&value));
            if let Some(found) = self.descend(next) {
                return Some(found);
            }
        }
        None
    }

    /// A value that only has to differ from zero, through an unknown that nothing else uses, is
    /// one.
    fn avoid_zero(&self, open: &mut Open) {
        let mut i = 0;
        while i < open.nonzero.len() {
            let l = open.nonzero[i].clone();
            let products = open.products.iter().flatten();
            let others = open.nonzero.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, l)| l);
            let outputs = self.outputs(open);
            let used: BTreeSet<usize> = products
                .chain(open.ranges.iter().map(|(l, _)| l))
                .chain(others)
                .chain(&outputs)
                .flat_map(|l| l.terms.keys().copied())
                .collect();
            let Some(free) = l.terms.keys().copied().find(|u| !used.contains(u)) else {
                i += 1;
                continue;
            };
            open.nonzero.remove(i);
            open.assign(free, &l.minus(&Linear::known(&BigInt::one())).isolate(free));
        }
    }

    fn candidates(&mut self, open: &Open, u: usize, last: bool) -> Vec<BigInt> {
        let mut out = Vec::new();
        let checked = intervals(&open.ranges, u);
        if let Some((base, found, complete)) = &checked {
            let few: BigInt = found.iter().map(|[a, b]| b - a + 1i32).sum();
            let mut points = Vec::new();
            if few <= BigInt::from(16) {
                for [a, b] in found {
                    let mut v = a.clone();
                    while v <= *b {
                        points.push(v.clone());
                        v += 1i32;
                    }
                }
                self.exact &= *complete;
            } else {
                for [a, b] in found.iter().take(24) {
                    let middle = (a + b) / 2i32;
                    points.extend([a.clone(), b.clone(), a + 1i32, b - 1i32, middle]);
                }
                // A value that reaches neither the result nor another constraint is irrelevant.
                self.exact &= *complete && last && !self.matters(open, u);
            }
            out.extend(points.iter().filter_map(|v| base.preimage(v)));
        } else {
            self.exact = false;
        }
        if checked.is_none() || !last {
            out.extend(self.pool.iter().cloned());
            let products = open.products.iter().flatten().filter(|l| l.terms.len() == 1);
            for l in products.filter(|l| l.terms.contains_key(&u)) {
                out.extend([0, 1].iter().filter_map(|n| l.preimage(&BigInt::from(*n))));
            }
            out.extend(roots(open, u));
        }
        let mut seen = BTreeSet::new();
        out.retain(|v| seen.insert(v.clone()));
        out
    }

    /// The outputs in terms of the unknowns that are left.
    fn outputs(&self, open: &Open) -> Vec<Linear> {
        let felts = self.path.outputs.iter().flatten().filter_map(|v| match v {
            Value::Felt(l) => Some(settle(l, open)),
            Value::Pointer(..) => None,
        });
        felts.collect()
    }

    fn matters(&self, open: &Open, u: usize) -> bool {
        self.outputs(open).iter().chain(&open.nonzero).any(|l| l.terms.contains_key(&u))
    }

    /// Every constraint holds. The result is a forgery unless it is the honest one.
    fn judge(&mut self, open: &Open) -> Option<Forgery> {
        let outputs = self.outputs(open);
        let free: BTreeSet<usize> = outputs.iter().flat_map(|l| l.terms.keys().copied()).collect();
        // An output that nothing fixes takes any value.
        for value in if free.is_empty() { &[0][..] } else { &[0, 1, 2, -1][..] } {
            let value = Linear::known(&BigInt::from(*value));
            let known = |l: &Linear| {
                let mut l = settle(l, open);
                for u in l.terms.keys().copied().collect::<Vec<_>>() {
                    l.replace(u, &value);
                }
                l.constant
            };
            let result: Vec<_> = outputs.iter().map(known).collect();
            // The owed cells of a result that is wrong elsewhere were never compared.
            if open.owes {
                self.exact = false;
                return None;
            }
            let honest = self.path.branch == self.truth.branch
                && result
                    .iter()
                    .zip(self.truth.cells)
                    .all(|(a, b)| b.as_ref().is_none_or(|b| a == b))
                && (self.truth.fits)(self.path.branch, &result);
            if honest {
                continue;
            }
            let cells = self.path.cells.iter().filter_map(|(at, v)| match (at, v) {
                ((Segment::Frame, i), _) if *i < 0 => None,
                (_, Value::Felt(l)) => Some((*at, known(l))),
                (_, Value::Pointer(..)) => None,
            });
            return Some(Forgery { branch: self.path.branch, cells: cells.collect() });
        }
        None
    }
}

/// Values of an unknown whose square is checked to be near some number: the roots of that number
/// and of the numbers that are equal to it in the field.
fn roots(open: &Open, u: usize) -> Vec<BigInt> {
    let mut out = Vec::new();
    for [a, b, square] in &open.products {
        if a != b || a.terms.len() != 1 || !a.terms.contains_key(&u) {
            continue;
        }
        let near = open.ranges.iter().filter(|(l, _)| l.terms.keys().eq(square.terms.keys()));
        for zero in near.filter_map(|(l, _)| l.preimage(&BigInt::zero())) {
            let mut target = square.clone();
            for s in square.terms.keys() {
                target.replace(*s, &Linear::known(&zero));
            }
            for k in 0..32 {
                let square: BigInt = &target.constant + &*P * k;
                let root = square.sqrt();
                out.extend([a.preimage(&root), a.preimage(&(root + 1i32))].into_iter().flatten());
            }
        }
    }
    out
}

fn settle(l: &Linear, open: &Open) -> Linear {
    let mut l = l.clone();
    while let Some(u) = l.terms.keys().find(|u| open.solved.contains_key(u)).copied() {
        l.replace(u, &open.solved[&u]);
    }
    l
}

/// A square root in the field, if there is one, by Cipolla's method: for a number `t` for which
/// `t^2 - n` has no root `w`, it is `(t + w)^((P + 1) / 2)`.
fn root(n: &BigInt) -> Option<BigInt> {
    if n.is_zero() {
        return Some(BigInt::zero());
    }
    let half: BigInt = (&*P - 1i32) / 2i32;
    let is_square = |v: &BigInt| v.is_zero() || v.modpow(&half, &P).is_one();
    if !is_square(n) {
        return None;
    }
    let (t, square) = (1i32..).map(BigInt::from).find_map(|t| {
        let square = reduce(&(&t * &t - n));
        (!is_square(&square)).then_some((t, square))
    })?;
    let times = |a: &[BigInt; 2], b: &[BigInt; 2]| {
        [
            reduce(&(&a[0] * &b[0] + &a[1] * &b[1] * &square)),
            reduce(&(&a[0] * &b[1] + &a[1] * &b[0])),
        ]
    };
    let (mut out, mut power) = ([BigInt::one(), BigInt::zero()], [t, BigInt::one()]);
    let exponent: BigInt = half + 1i32;
    for bit in 0..exponent.bits() {
        if exponent.bit(bit) {
            out = times(&out, &power);
        }
        power = times(&power, &power);
    }
    let [root, _] = out;
    Some(root)
}

/// All values of the only unknown in `a * b = c`. A prover can take each of them.
fn quadratic([a, b, c]: &[Linear; 3]) -> Option<Vec<Linear>> {
    let mut unknowns = a.terms.keys().chain(b.terms.keys()).chain(c.terms.keys());
    let u = *unknowns.next()?;
    if a.is_known() || b.is_known() || !unknowns.all(|other| *other == u) {
        return None;
    }
    let [left, right, sum] = [a, b, c].map(|l| l.terms.get(&u).cloned().unwrap_or_default());
    let square = reduce(&(&left * &right));
    let middle = reduce(&(&left * &b.constant + &right * &a.constant - sum));
    let rest = &a.constant * &b.constant - &c.constant;
    let Some(root) = root(&reduce(&(&middle * &middle - 4i32 * &square * rest))) else {
        return Some(vec![]);
    };
    let line = |r: BigInt| Linear {
        constant: reduce(&(&middle - r)),
        terms: BTreeMap::from([(u, reduce(&(2i32 * &square)))]),
    };
    Some(vec![line(root.clone()), line(-root)])
}

/// A product that is zero, a value equal to its square, or any other equation of degree two for one
/// unknown leaves two cases or none.
fn split(open: &Open) -> Option<Vec<Linear>> {
    let zero = |l: &Linear| l.is_known() && l.constant.is_zero();
    open.products.iter().find_map(|[a, b, c]| {
        if zero(c) {
            Some(vec![a.clone(), b.clone()])
        } else if a == b && a == c {
            Some(vec![a.clone(), a.minus(&Linear::known(&BigInt::one()))])
        } else {
            quadratic(&[a.clone(), b.clone(), c.clone()])
        }
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use num_bigint::BigInt;

    use super::{Linear, quadratic, reduce, root};

    #[test]
    fn an_equation_of_degree_two_has_all_its_roots() {
        for n in [0, 1, 2, 3, 5, 7, 49, 1000] {
            let n = BigInt::from(n);
            if let Some(r) = root(&n) {
                assert_eq!(reduce(&(&r * &r)), n);
            }
        }
        // `u * u = 30 - u` has the roots 5 and -6.
        let line = |slope: i32, constant: i32| Linear {
            constant: reduce(&constant.into()),
            terms: BTreeMap::from([(4, reduce(&slope.into()))]),
        };
        let cases = quadratic(&[line(1, 0), line(1, 0), line(-1, 30)]).expect("one unknown");
        let zero = BigInt::from(0);
        let mut found: Vec<_> = cases.iter().filter_map(|l| l.preimage(&zero)).collect();
        found.sort();
        assert_eq!(found, [BigInt::from(5), reduce(&BigInt::from(-6))]);
        // The other unknown is still open.
        let mut other = line(1, 0);
        other.terms.insert(5, BigInt::from(1));
        assert_eq!(quadratic(&[line(1, 0), line(1, 0), other]), None);
    }
}
