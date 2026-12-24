//! What a piece of source text costs, from the measured calls.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::tree::Tree;
use crate::gas::project::{Call, Project};
use crate::gas::source::{Chain, Place};
use crate::gas::walk::{Gap, Kind};

/// Start and end in bytes.
pub(super) type Range = (usize, usize);

/// Gas by call. The index is the position in [`Costs::calls`].
pub(super) type PerCall = BTreeMap<usize, i64>;

/// Withdrawing gas in a branch costs about this much, from builds of small contracts.
const WITHDRAW: i64 = 600;

/// Which gas a change saves.
#[derive(Clone, Debug)]
pub(super) enum Rule {
    /// All gas of these places.
    All(Vec<Range>),
    /// Only the hashes. A place in `exact` counts without the places inside of it, because the
    /// value that `map.write(key, value)` writes can have hashes too.
    Hashes { inside: Vec<Range>, exact: Vec<Range> },
    /// The code runs once in place of every time.
    Once(Vec<Range>),
    /// Calls that do not run the block pay for it.
    NotRun(Range),
    /// A type takes fewer storage slots. The range holds the code that reads and writes it.
    Slots { code: Range, before: i64, after: i64 },
    /// A fixed amount for each time that the code runs.
    Each(Range, i64),
}

impl Rule {
    /// Storage slots that a new value needs less.
    pub(super) fn slots(&self) -> i64 {
        if let Self::Slots { before, after, .. } = self { before - after } else { 0 }
    }
}

#[derive(Debug)]
pub(super) struct Costs<'a> {
    pub(super) calls: &'a [Call],
    /// Calls that returned a panic. A saving in one of them is rarely worth an edit.
    pub(super) failed: HashSet<usize>,
    /// Chains that touch a file, with the ranges of their places in it, by the start.
    chains: Vec<Vec<(Range, Chain)>>,
    gas: HashMap<Chain, Vec<(usize, Kind, i64)>>,
    runs: HashMap<Chain, Vec<(usize, u32)>>,
    /// Gas that calls burned at a choice, with the call.
    gaps: Vec<(usize, Gap)>,
}

fn range(tree: &Tree, place: Place) -> Option<Range> {
    let (line, column) = place.span.end;
    let start = tree.offset(place.line as usize, place.span.column as usize)?;
    Some((start, tree.offset(line as usize, column as usize)?))
}

fn holds(outer: Range, inner: Range) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}

impl<'a> Costs<'a> {
    /// `trees` has the tree of each file of the project, in its order.
    pub(super) fn new(project: &Project, calls: &'a [Call], trees: &[Tree]) -> Self {
        let mut costs = Self {
            calls,
            failed: HashSet::new(),
            chains: vec![Vec::new(); trees.len()],
            gas: HashMap::new(),
            runs: HashMap::new(),
            gaps: Vec::new(),
        };
        for (at, call) in calls.iter().enumerate() {
            for (&(chain, kind), &amount) in call.gas.iter().flatten() {
                costs.gas.entry(chain).or_default().push((at, kind, amount));
            }
        }
        for (at, walked) in project.walks().enumerate() {
            if walked.is_some_and(|walked| walked.failed) {
                costs.failed.insert(at);
            }
            let gaps = walked.iter().flat_map(|walked| &walked.gaps);
            costs.gaps.extend(gaps.filter(|gap| gap.burned > 0).map(|gap| (at, gap.clone())));
            for (&chain, &count) in walked.iter().flat_map(|walked| &walked.runs) {
                costs.runs.entry(chain).or_default().push((at, count));
            }
        }
        let used: HashSet<Chain> = costs.gas.keys().chain(costs.runs.keys()).copied().collect();
        let mut known: HashMap<Place, Option<Range>> = HashMap::new();
        for chain in used {
            for &place in project.sources.chain(chain) {
                let file = place.file as usize;
                let found = known.entry(place).or_insert_with(|| range(&trees[file], place));
                if let Some(range) = *found {
                    costs.chains[file].push((range, chain));
                }
            }
        }
        for chains in &mut costs.chains {
            chains.sort_unstable_by_key(|&(range, chain)| (range, chain.0));
        }
        costs
    }

    /// Chains with a place inside of one of the ranges.
    fn inside(&self, file: usize, ranges: &[Range]) -> HashSet<Chain> {
        let chains = &self.chains[file];
        let mut found = HashSet::new();
        for &range in ranges {
            let first = chains.partition_point(|(place, _)| place.0 < range.0);
            let near = chains[first..].iter().take_while(|(place, _)| place.0 <= range.1);
            found.extend(near.filter(|(place, _)| holds(range, *place)).map(|&(_, chain)| chain));
        }
        found
    }

    /// A measured call ran this code or paid for it.
    pub(super) fn reaches(&self, file: usize, rule: &Rule) -> bool {
        let ranges = match rule {
            Rule::All(ranges) | Rule::Once(ranges) => ranges.as_slice(),
            Rule::Hashes { inside, exact } => &[inside.as_slice(), exact].concat(),
            Rule::NotRun(range) | Rule::Slots { code: range, .. } | Rule::Each(range, _) => {
                std::slice::from_ref(range)
            }
        };
        !self.inside(file, ranges).is_empty()
    }

    fn sum(&self, chains: &HashSet<Chain>, wanted: impl Fn(Kind) -> bool) -> PerCall {
        let mut sums = PerCall::new();
        for (call, kind, amount) in chains.iter().filter_map(|chain| self.gas.get(chain)).flatten()
        {
            if wanted(*kind) {
                *sums.entry(*call).or_default() += amount;
            }
        }
        sums
    }

    /// How often a place ran in each call. Different ways to the place count apart.
    pub(super) fn runs(
        &self,
        project: &Project,
        file: usize,
        range: Range,
        tree: &Tree,
    ) -> PerCall {
        let mut most: HashMap<(usize, &[Place]), u32> = HashMap::new();
        for chain in self.inside(file, &[range]) {
            let places = project.sources.chain(chain);
            let within = |place: &Place| {
                place.file as usize == file
                    && self::range(tree, *place).is_some_and(|at| holds(range, at))
            };
            let outer = &places[..places.iter().position(within).unwrap_or(0)];
            for &(call, count) in self.runs.get(&chain).into_iter().flatten() {
                let most = most.entry((call, outer)).or_default();
                *most = count.max(*most);
            }
        }
        let mut runs = PerCall::new();
        for ((call, _), count) in most {
            *runs.entry(call).or_default() += i64::from(count);
        }
        runs
    }

    /// The gas that each call would save.
    pub(super) fn saving(
        &self,
        project: &Project,
        file: usize,
        tree: &Tree,
        rule: &Rule,
    ) -> PerCall {
        match rule {
            Rule::All(ranges) => self.sum(&self.inside(file, ranges), |_| true),
            Rule::Hashes { inside, exact } => {
                let mut chains = self.inside(file, inside);
                let exact = self.chains[file].iter().filter(|(place, _)| exact.contains(place));
                chains.extend(exact.map(|&(_, chain)| chain));
                self.sum(&chains, |kind| kind == Kind::Hashes)
            }
            Rule::Once(ranges) => {
                let mut sums = self.sum(&self.inside(file, ranges), |_| true);
                let mut runs = PerCall::new();
                for &range in ranges {
                    for (call, count) in self.runs(project, file, range, tree) {
                        *runs.entry(call).or_default() += count;
                    }
                }
                for (call, gas) in &mut sums {
                    let count = runs.get(call).copied().unwrap_or(1).max(1);
                    *gas -= *gas / count;
                }
                sums
            }
            Rule::NotRun(range) => self.not_run(project, file, tree, *range),
            Rule::Slots { code, before, after } => {
                let mut sums = self.sum(&self.inside(file, &[*code]), |kind| kind == Kind::Storage);
                for gas in sums.values_mut() {
                    *gas = *gas * (before - after) / before;
                }
                sums
            }
            Rule::Each(range, gas) => {
                let runs = self.runs(project, file, *range, tree);
                runs.into_iter().map(|(call, count)| (call, count * gas)).collect()
            }
        }
    }

    /// The part of a gap that goes away when the block of `chains` withdraws its own gas. If
    /// another way is nearly as dear, a call pays for that one then.
    fn part(gap: &Gap, chains: &HashSet<Chain>) -> i64 {
        if chains.contains(&gap.site) {
            return 0;
        }
        let whole: i64 = gap.lines.iter().map(|(_, gas)| gas).sum();
        let inside = gap.lines.iter().filter(|(chain, _)| chains.contains(chain));
        let inside: i64 = inside.map(|(_, gas)| (*gas).max(0)).sum();
        if whole <= 0 {
            return 0;
        }
        // Gas that the call got back is not saved again.
        gap.burned.min(inside * gap.burned / whole)
    }

    fn not_run(&self, project: &Project, file: usize, tree: &Tree, range: Range) -> PerCall {
        let chains = self.inside(file, &[range]);
        let mut sums = PerCall::new();
        for (call, gap) in &self.gaps {
            let part = Self::part(gap, &chains);
            if part > 0 {
                *sums.entry(*call).or_default() += part;
            }
        }
        if !sums.is_empty() {
            for (call, count) in self.runs(project, file, range, tree) {
                *sums.entry(call).or_default() -= count * WITHDRAW;
            }
        }
        sums
    }

    /// The largest saving of one call that does not fail. A change that costs more than it saves
    /// in these calls has none.
    pub(super) fn best(&self, saving: &PerCall) -> i64 {
        let good = || saving.iter().filter(|(call, _)| !self.failed.contains(call));
        if good().map(|(_, gas)| gas).sum::<i64>() <= 0 {
            return 0;
        }
        good().map(|(_, &gas)| gas).max().unwrap_or(0)
    }

    /// A chosen suggestion takes its gas, so that no other suggestion counts it again.
    pub(super) fn take(&mut self, file: usize, rule: &Rule) {
        let Rule::NotRun(range) = rule else { return };
        let chains = self.inside(file, &[*range]);
        for (_, gap) in &mut self.gaps {
            gap.burned -= Self::part(gap, &chains);
            gap.lines.retain(|(chain, gas)| *gas < 0 || !chains.contains(chain));
        }
        self.gaps.retain(|(_, gap)| gap.burned > 0);
    }
}
