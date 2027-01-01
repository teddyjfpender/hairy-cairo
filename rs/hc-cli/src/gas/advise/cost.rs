//! What a piece of source text costs, from the measured calls.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;
use std::rc::Rc;

use super::tree::Tree;
use super::what_if::{Needs, Payer};
use crate::gas::class::Class;
use crate::gas::project::{Call, Project};
use crate::gas::source::{Chain, Place};
use crate::gas::walk::{Gap, Kind, Lines};

/// Start and end in bytes.
pub(super) type Range = (usize, usize);

/// Gas by call. The index is the position in [`Costs::calls`].
pub(super) type PerCall = BTreeMap<usize, i64>;

/// A withdrawal in a small function can change what the compiler inlines. In a measured project that
/// cost up to 1300 gas for each run, so a saving of less than this for each choice is not certain.
const LEAST_EACH: i64 = 2000;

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
    NotRun { block: Range, whole: bool },
    /// A type takes fewer storage slots. The range holds the code that reads and writes it.
    Slots { code: Range, before: i64, after: i64 },
    /// These reads and writes, without the places inside of them, take fewer slots than `all`.
    Part { places: Vec<Share>, all: i64 },
    /// A fixed amount for each time that the code runs.
    Each(Range, i64),
    /// Chunked field sum with a scalar remainder.
    FeltSum(Range, i64),
}

/// A read or a write of all slots of a value, of which some are not needed.
#[derive(Clone, Debug)]
pub(super) struct Share {
    pub(super) place: Range,
    pub(super) less: i64,
    /// Slots that are read only if the call comes to another place.
    pub(super) later: Vec<(Range, i64)>,
}

impl Rule {
    /// All hashes that this saves are in reads and writes that the other one replaces.
    pub(super) fn covered(&self, other: &Self) -> bool {
        let (Self::Hashes { inside, .. }, Self::Part { places, .. }) = (self, other) else {
            return false;
        };
        let around = |at: &Range, one: &Share| one.place.0 <= at.0 && at.1 <= one.place.1;
        inside.iter().all(|at| places.iter().any(|one| around(at, one)))
    }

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
    /// The choices in each class that the calls made.
    classes: Vec<(&'a Class, BTreeMap<Way, Choice>)>,
    /// A call that burns less than this at all choices of a block is not worth a computation.
    least: i64,
    /// Blocks of the chosen suggestions, which withdraw their own gas.
    cuts: Vec<(Block, Payer)>,
}

/// A block of the source: the file and the range.
type Block = (usize, Range);

/// Statement, branch and token of a choice.
type Way = (usize, usize, usize);

#[derive(Debug, Default)]
struct Choice {
    /// What makes another way dearer.
    lines: Rc<Lines>,
    calls: BTreeMap<usize, Burned>,
    /// How much dearer the dearest way is: in the traces, and with the chosen suggestions.
    gap: [i64; 2],
}

#[derive(Debug, Default)]
struct Burned {
    gas: i64,
    /// How often the call made this choice, and how often no gas came back after it.
    count: i64,
    kept: i64,
}

fn range(tree: &Tree, place: Place) -> Option<Range> {
    let (line, column) = place.span.end;
    let start = tree.offset(place.line as usize, place.span.column as usize)?;
    Some((start, tree.offset(line as usize, column as usize)?))
}

fn payer(whole: bool) -> Payer {
    if whole { Payer::Function } else { Payer::Block }
}

fn within(project: &Project, chain: Chain, blocks: &[Block], trees: &[Tree]) -> bool {
    project.sources.chain(chain).iter().any(|&place| {
        blocks.iter().any(|&(file, outer)| {
            place.file as usize == file
                && range(&trees[file], place).is_some_and(|inner| holds(outer, inner))
        })
    })
}

fn holds(outer: Range, inner: Range) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}

impl<'a> Costs<'a> {
    /// `trees` has the tree of each file of the project, in its order.
    pub(super) fn new(project: &'a Project, calls: &'a [Call], trees: &[Tree], least: i64) -> Self {
        let mut costs = Self {
            calls,
            failed: HashSet::new(),
            chains: vec![Vec::new(); trees.len()],
            gas: HashMap::new(),
            runs: HashMap::new(),
            classes: Vec::new(),
            least,
            cuts: Vec::new(),
        };
        for (at, call) in calls.iter().enumerate() {
            for (&(chain, kind), &amount) in call.gas.iter().flatten() {
                costs.gas.entry(chain).or_default().push((at, kind, amount));
            }
        }
        let mut numbers: HashMap<&Path, usize> = HashMap::new();
        for (at, walked) in project.walks().enumerate() {
            if walked.is_some_and(|walked| walked.failed) {
                costs.failed.insert(at);
            }
            let class = calls[at].class.as_deref().filter(|_| walked.is_some());
            if let Some(class) = class {
                let index = *numbers.entry(class).or_insert_with(|| {
                    costs.classes.push((&project.classes[class], BTreeMap::new()));
                    costs.classes.len() - 1
                });
                costs.choices(index, at, walked.iter().flat_map(|walked| &walked.gaps));
            }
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
        costs.update(project, trees);
        costs
    }

    fn choices<'g>(&mut self, class: usize, call: usize, gaps: impl Iterator<Item = &'g Gap>) {
        let choices = &mut self.classes[class].1;
        for gap in gaps {
            let choice = choices.entry((gap.at, gap.branch, gap.token)).or_default();
            if choice.lines.is_empty() {
                choice.lines = Rc::clone(&gap.lines);
            }
            let burned = choice.calls.entry(call).or_default();
            burned.gas += gap.burned;
            burned.count += 1;
            burned.kept += i64::from(!gap.returned);
        }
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

    /// Chains with a place that is one of the ranges.
    fn at(&self, file: usize, ranges: &[Range]) -> HashSet<Chain> {
        let chains = self.chains[file].iter().filter(|(place, _)| ranges.contains(place));
        chains.map(|&(_, chain)| chain).collect()
    }

    /// A measured call ran this code or paid for it.
    pub(super) fn reaches(&self, file: usize, rule: &Rule) -> bool {
        let ranges = match rule {
            Rule::All(ranges) | Rule::Once(ranges) => ranges.as_slice(),
            Rule::Part { places, .. } => &places.iter().map(|one| one.place).collect::<Vec<_>>(),
            Rule::Hashes { inside, exact } => &[inside.as_slice(), exact].concat(),
            Rule::NotRun { block: range, .. }
            | Rule::Slots { code: range, .. }
            | Rule::FeltSum(range, _)
            | Rule::Each(range, _) => std::slice::from_ref(range),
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
        trees: &[Tree],
        rule: &Rule,
    ) -> PerCall {
        let tree = &trees[file];
        match rule {
            Rule::All(ranges) => self.sum(&self.inside(file, ranges), |_| true),
            Rule::Hashes { inside, exact } => {
                let mut chains = self.inside(file, inside);
                chains.extend(self.at(file, exact));
                self.sum(&chains, |kind| kind == Kind::Hashes)
            }
            Rule::Part { places, all } => {
                let mut sums = PerCall::new();
                for Share { place, less, later } in places {
                    let gas = self.sum(&self.at(file, &[*place]), |kind| kind == Kind::Storage);
                    let runs = self.runs(project, file, *place, tree);
                    let later: Vec<(PerCall, i64)> = later
                        .iter()
                        .map(|&(at, slots)| (self.runs(project, file, at, tree), slots))
                        .collect();
                    for (call, gas) in gas {
                        let of = |runs: &PerCall| runs.get(&call).copied().unwrap_or(0);
                        let all_runs = of(&runs).max(1);
                        let slots = later.iter().fold(less * all_runs, |sum, (runs, slots)| {
                            sum + slots * (all_runs - of(runs)).max(0)
                        });
                        *sums.entry(call).or_default() += gas * slots / (all * all_runs);
                    }
                }
                sums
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
            Rule::NotRun { block, whole } => {
                self.not_run(project, ((file, *block), payer(*whole)), trees)
            }
            Rule::Slots { code, before, after } => {
                let mut sums = self.sum(&self.inside(file, &[*code]), |kind| kind == Kind::Storage);
                for gas in sums.values_mut() {
                    *gas = *gas * (before - after) / before;
                }
                sums
            }
            Rule::FeltSum(range, width) => {
                // Calibrated on a single 256-element fold and its empty case.
                // The loop includes a final unsuccessful pop. Keep the setup
                // penalty for short calls when ranking the measured workload.
                self.runs(project, file, *range, tree)
                    .into_iter()
                    .map(|(call, n)| (call, (n - 1) / width * (1170 * width - 1440) - 2340))
                    .collect()
            }
            Rule::Each(range, gas) => {
                let runs = self.runs(project, file, *range, tree);
                runs.into_iter().map(|(call, count)| (call, count * gas)).collect()
            }
        }
    }

    /// Who pays for each statement of a class. A block pays also for functions inside of it.
    fn payers(
        project: &Project,
        class: &Class,
        cuts: &[(Block, Payer)],
        trees: &[Tree],
    ) -> Vec<Payer> {
        let find = |chain| {
            let has = |wanted: Payer| {
                let mut cuts = cuts.iter().filter(|(_, payer)| *payer == wanted);
                cuts.any(|&(block, _)| within(project, chain, &[block], trees))
            };
            let mut kinds = [Payer::Block, Payer::Function].into_iter();
            kinds.find(|&kind| has(kind)).unwrap_or(Payer::Before)
        };
        let mut known = HashMap::new();
        let rows = class.statements.iter();
        rows.map(|row| *known.entry(row.chain).or_insert_with(|| find(row.chain))).collect()
    }

    /// Compute the gaps of all choices with the chosen suggestions.
    fn update(&mut self, project: &Project, trees: &[Tree]) {
        for (class, choices) in &mut self.classes {
            let none = vec![Payer::Before; class.statements.len()];
            let payers = Self::payers(project, class, &self.cuts, trees);
            for token in 0..class.tokens.len() {
                let mut needs = Needs::new(class, token, &payers);
                let mut plain = Needs::new(class, token, &none);
                for (&(at, branch, _), choice) in
                    choices.iter_mut().filter(|(way, _)| way.2 == token)
                {
                    choice.gap[1] = needs.gap(&mut plain, at, branch).unwrap_or(0);
                    if self.cuts.is_empty() {
                        choice.gap[0] = choice.gap[1];
                    }
                }
            }
        }
    }

    /// Choices where a block makes another way dearer, if some call burned enough at them.
    fn matters(&self, choices: &BTreeMap<Way, Choice>, inside: impl Fn(Chain) -> bool) -> bool {
        let mut most: BTreeMap<usize, i64> = BTreeMap::new();
        for choice in choices.values() {
            if choice.lines.iter().any(|&(chain, gas)| gas > 0 && inside(chain)) {
                for (&call, burned) in &choice.calls {
                    *most.entry(call).or_default() += burned.gas;
                }
            }
        }
        most.values().any(|&gas| gas >= self.least)
    }

    /// What the calls burn less if the block withdraws its own gas. This follows the way in which
    /// the compiler charges, with the blocks of the chosen suggestions already changed.
    fn not_run(&self, project: &Project, cut: (Block, Payer), trees: &[Tree]) -> PerCall {
        let mut sums = PerCall::new();
        let mut visits = 0;
        let mut after = self.cuts.clone();
        after.push(cut);
        for (class, choices) in &self.classes {
            if !self.matters(choices, |chain| within(project, chain, &[cut.0], trees)) {
                continue;
            }
            let none = vec![Payer::Before; class.statements.len()];
            let payers = Self::payers(project, class, &after, trees);
            for token in 0..class.tokens.len() {
                let mut needs = Needs::new(class, token, &payers);
                let mut plain = Needs::new(class, token, &none);
                for (&(at, branch, _), choice) in choices.iter().filter(|(way, _)| way.2 == token) {
                    let [first, old] = choice.gap;
                    let less = old - needs.gap(&mut plain, at, branch).unwrap_or(old);
                    for (&call, burned) in choice.calls.iter().filter(|_| less != 0) {
                        visits += burned.count;
                        *sums.entry(call).or_default() += if first > 0 {
                            burned.gas * less / first
                        } else {
                            burned.kept * less * class.prices[token]
                        };
                    }
                }
            }
        }
        if sums.values().sum::<i64>() < visits * LEAST_EACH {
            return PerCall::new();
        }
        sums.retain(|_, gas| *gas != 0);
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
    pub(super) fn take(&mut self, project: &Project, trees: &[Tree], file: usize, rule: &Rule) {
        if let Rule::NotRun { block, whole } = rule {
            self.cuts.push(((file, *block), payer(*whole)));
            self.update(project, trees);
        }
    }
}
