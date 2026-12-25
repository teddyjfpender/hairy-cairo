//! Inputs for a use that random ones hardly find: those that get to each branch of the last line, and
//! those next to its limits.
//!
//! A walk computes the lines of the use on numbers. Where it leaves the wanted way, or at the last line,
//! this takes the values that decide there, such as the constant of a comparison, and looks backwards for
//! arguments that give an operand such a value. Every step back is tried by computing forwards again, so no
//! operation needs its inverse. A branch that this does not reach may still be reachable.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use num_bigint::BigInt;

use super::super::pattern::{self, Types, Use};

/// Walks for one use.
const WALKS: usize = 6_000;
/// Inputs behind which this looks further, for each line.
const CENTRES: usize = 16;
/// Ways back that are followed from one value.
const BACK: usize = 6;

type Input = Vec<BigInt>;

/// The arguments of a use, each with the number of its value and its type.
pub(super) type Arguments<'a> = &'a [(u32, u64)];

/// How far an input gets.
pub(super) struct Walk {
    values: BTreeMap<u32, BigInt>,
    /// The line at which it leaves the way of the use, or the last line.
    at: usize,
    /// The branch of the last line, if it gets there.
    pub(super) end: Option<usize>,
}

pub(super) struct Aim<'a> {
    pub(super) of: &'a Use,
    pub(super) types: &'a Types,
    pub(super) arguments: Arguments<'a>,
}

impl Aim<'_> {
    /// The operands of line `k` without cursors.
    fn operands(&self, k: usize) -> &[u32] {
        let step = &self.of.steps[k];
        &step.args[self.types.lead(&step.info.params)..]
    }

    fn value<'v>(&'v self, values: &'v BTreeMap<u32, BigInt>, x: u32) -> Option<&'v BigInt> {
        self.of.constants.get(&x).or_else(|| values.get(&x))
    }

    /// Computes the lines. `None` if one of them is no calculation on numbers that this knows.
    pub(super) fn walk(&self, input: &[BigInt]) -> Option<Walk> {
        let given = self.arguments.iter().map(|a| a.0).zip(input.iter().cloned());
        let mut walk = Walk { values: given.collect(), at: 0, end: None };
        for (k, step) in self.of.steps.iter().enumerate() {
            walk.at = k;
            let args = self.operands(k).iter().map(|x| self.value(&walk.values, *x).cloned());
            let args = args.collect::<Option<Vec<_>>>()?;
            let kinds = &step.info.params[self.types.lead(&step.info.params)..];
            let zero =
                |(n, t): (&BigInt, &u64)| *n == BigInt::ZERO && self.types.positive.contains_key(t);
            if args.iter().zip(kinds).any(zero) {
                return Some(walk);
            }
            let (branch, outs) = pattern::run(&step.info, self.types, &args)?;
            let Some(wanted) = step.branch else {
                walk.end = Some(branch);
                return Some(walk);
            };
            if branch != wanted {
                return Some(walk);
            }
            let names = &step.outs[branch][self.types.lead(&step.info.outs[branch])..];
            for (x, n) in names.iter().zip(outs) {
                walk.values.entry(*x).or_insert(n);
            }
        }
        Some(walk)
    }

    /// The values that decide at line `k`, for each operand that is no constant.
    fn targets(&self, walk: &Walk) -> Vec<(u32, BigInt)> {
        let info = &self.of.steps[walk.at].info;
        let operands = self.operands(walk.at);
        let mut ends: BTreeSet<BigInt> = [0, 1].map(BigInt::from).into();
        for t in info.params.iter().chain(info.outs.iter().flatten()) {
            if let Some((lo, hi)) = self.types.ranges.get(t) {
                ends.extend([lo.clone(), hi.clone()]);
            }
        }
        let mut out = Vec::new();
        for (i, x) in operands.iter().enumerate() {
            if self.of.constants.contains_key(x) {
                continue;
            }
            let others = operands.iter().enumerate().filter(|(j, _)| *j != i);
            let others: Vec<_> = others.filter_map(|(_, y)| self.value(&walk.values, *y)).collect();
            let mut near: Vec<BigInt> = others.iter().map(|n| (*n).clone()).collect();
            near.extend(ends.iter().cloned());
            for (end, n) in ends.iter().flat_map(|e| others.iter().map(move |n| (e, *n))) {
                near.extend([end - n, end + n]);
                if *n > BigInt::ZERO {
                    near.push(end / n);
                }
            }
            let mut seen = BTreeSet::new();
            for n in near.iter().flat_map(|n| [n.clone(), n + 1, n - 1]) {
                if seen.insert(n.clone()) {
                    out.push((*x, n));
                }
            }
        }
        out
    }

    /// Changes of the arguments that give the value `x` this number, where the other values stay.
    fn back(&self, walk: &Walk, x: u32, wanted: &BigInt, depth: usize) -> Vec<(usize, BigInt)> {
        if let Some(i) = self.arguments.iter().position(|a| a.0 == x) {
            // Other values have two variants, 0 and 1.
            let one = (BigInt::ZERO, BigInt::from(1));
            let (lo, hi) = self.types.ranges.get(&self.arguments[i].1).unwrap_or(&one);
            return if lo <= wanted && wanted <= hi { vec![(i, wanted.clone())] } else { vec![] };
        }
        // The line that makes it.
        let made = self.of.steps[..walk.at].iter().enumerate().find_map(|(k, step)| {
            let b = step.branch?;
            let names = &step.outs[b][self.types.lead(&step.info.outs[b])..];
            Some((k, step, b, names.iter().position(|y| *y == x)?))
        });
        let (Some((k, step, branch, j)), Some(now)) = (made, walk.values.get(&x)) else {
            return vec![];
        };
        let mut out = Vec::new();
        if depth == 0 {
            return out;
        }
        let operands = self.operands(k);
        let args: Option<Vec<_>> =
            operands.iter().map(|y| self.value(&walk.values, *y).cloned()).collect();
        let Some(args) = args else { return out };
        for (i, y) in operands.iter().enumerate() {
            if self.of.constants.contains_key(y) || operands[..i].contains(y) {
                continue;
            }
            let mut tries =
                vec![&args[i] + (wanted - now), &args[i] - (wanted - now), wanted.clone()];
            if *wanted > BigInt::ZERO {
                tries.push(wanted.sqrt());
            }
            let wide = BigInt::from(1) << 128;
            for z in args.iter().enumerate().filter(|(l, _)| *l != i).map(|(_, z)| z).chain([&wide])
            {
                tries.extend([wanted + z, wanted - z, z - wanted, wanted * z]);
                if *z > BigInt::ZERO {
                    tries.extend([wanted * z + (&args[i] % z), wanted / z]);
                }
                if *wanted > BigInt::ZERO {
                    tries.push(z / wanted);
                }
            }
            let mut seen = BTreeSet::new();
            let mut followed = 0;
            for n in tries.into_iter().filter(|n| seen.insert(n.clone())) {
                let same = |(z, old): (&u32, &BigInt)| if z == y { n.clone() } else { old.clone() };
                let args: Vec<_> = operands.iter().zip(&args).map(same).collect();
                let gives = pattern::run(&step.info, self.types, &args)
                    .is_some_and(|(b, outs)| b == branch && outs.get(j) == Some(wanted));
                if gives && followed < BACK {
                    followed += 1;
                    out.extend(self.back(walk, *y, &n, depth - 1));
                }
            }
        }
        out
    }

    /// Up to `most` inputs for each branch of the last line, from these ones.
    pub(super) fn inputs(&self, seeds: &[Input], most: usize) -> Vec<Input> {
        let last = self.of.steps.len() - 1;
        let mut seen: BTreeSet<Input> = seeds.iter().cloned().collect();
        let mut open: Vec<VecDeque<(Input, Walk)>> = (0..=last).map(|_| VecDeque::new()).collect();
        for input in seeds {
            let Some(walk) = self.walk(input) else { return vec![] };
            open[walk.at].push_back((input.clone(), walk));
        }
        let mut found: BTreeMap<usize, Vec<Input>> = BTreeMap::new();
        let mut centres = vec![0; last + 1];
        let mut walks = 0;
        // The furthest inputs first.
        while let Some(k) = (0..=last).rev().find(|k| centres[*k] < CENTRES && !open[*k].is_empty())
        {
            centres[k] += 1;
            let Some((input, walk)) = open[k].pop_front() else { break };
            for (x, wanted) in self.targets(&walk) {
                for (i, n) in self.back(&walk, x, &wanted, self.of.steps.len()) {
                    let mut next = input.clone();
                    next[i] = n;
                    if walks >= WALKS || !seen.insert(next.clone()) {
                        continue;
                    }
                    walks += 1;
                    let Some(walk) = self.walk(&next) else { continue };
                    if let Some(branch) = walk.end {
                        let all = found.entry(branch).or_default();
                        // The first of a branch is a new centre, since the others may be next to it.
                        if all.is_empty() {
                            centres[last] = centres[last].min(CENTRES - 1);
                            open[last].push_front((next.clone(), self.walk(&next).unwrap_or(walk)));
                        }
                        if all.len() < most {
                            all.push(next);
                        }
                    } else {
                        open[walk.at].push_back((next, walk));
                    }
                }
            }
        }
        found.into_values().flatten().collect()
    }
}
