//! What a new operation would save on recorded calls (`replaces` in docs/operation-workbench.md).
//!
//! The lines of a `replaces` block name the operations that the new one stands for. This finds
//! places where all of them run on the same values, multiplies their prices with the recorded runs
//! of each branch, and compares that with the price of the new operation.
//!
//! It is an estimate. Nothing is rewritten or run, and the stores, jumps and drops around the
//! operations are left out.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::gas::{ConstCost, Token, fixed_prices};
use hc_compile::registry::Registry;
use hc_sierra::{BranchTarget, SierraProgram, Statement};
use num_bigint::BigInt;
use serde_json::{Value, json};

use super::super::pattern::{self, Rule};
use super::super::refund::PRICES;
use super::{Basis, Program, Source, count, mine, sources};

/// What one branch costs, as the gas solver counts it.
pub(crate) type Price = (ConstCost, BTreeMap<Token, i64>);

/// The operations that a new one stands for.
pub(crate) struct Replaced<'a> {
    pub(crate) operation: &'a str,
    /// The line of the block, and its lines such as `0(q, r) = u128_safe_divmod(a, b)`.
    pub(crate) line: usize,
    pub(crate) lines: &'a [(usize, String)],
    /// The operands of the new operation.
    pub(crate) takes: Vec<Taken>,
    /// The names of its results.
    pub(crate) gives: BTreeSet<String>,
}

/// An operand of the new operation.
pub(crate) struct Taken {
    pub(crate) name: String,
    /// The first and the last value of its type.
    pub(crate) range: [BigInt; 2],
}

/// Gas, steps and range checks.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Cost([i64; 3]);

const PARTS: [&str; 3] = ["gas", "steps", "range_checks"];

impl Cost {
    fn new((cost, tokens): &Price) -> Self {
        let price = |t: &Token| PRICES.iter().find(|p| p.0 == *t).map_or(0, |p| i64::from(p.1));
        let builtins: i64 = tokens.iter().map(|(t, n)| price(t) * n).sum();
        Self([cost.value() + builtins, cost.steps, cost.range_checks + cost.range_checks96])
    }

    fn with(self, other: Self, f: impl Fn(i64, i64) -> i64) -> Self {
        Self(std::array::from_fn(|i| f(self.0[i], other.0[i])))
    }
}

/// The least and the most.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Span([Cost; 2]);

impl Span {
    fn of(all: impl IntoIterator<Item = Cost>) -> Option<Self> {
        all.into_iter()
            .map(|c| Self([c, c]))
            .reduce(|a, b| Self([a.0[0].with(b.0[0], i64::min), a.0[1].with(b.0[1], i64::max)]))
    }

    fn plus(self, other: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].with(other.0[i], |a, b| a + b)))
    }

    fn times(self, runs: u64) -> Self {
        let runs = i64::try_from(runs).unwrap_or(i64::MAX);
        Self(self.0.map(|c| Cost(c.0.map(|n| n.saturating_mul(runs)))))
    }

    /// What is left after a change from `self` to `new`.
    fn saved(self, new: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].with(new.0[1 - i], |a, b| a - b)))
    }

    fn part(&self, i: usize) -> [i64; 2] {
        self.0.map(|c| c.0[i])
    }

    fn json(&self) -> Value {
        PARTS
            .iter()
            .enumerate()
            .map(|(i, name)| ((*name).to_owned(), json!(self.part(i))))
            .collect()
    }
}

fn range([lo, hi]: [i64; 2]) -> String {
    if lo == hi { lo.to_string() } else { format!("{lo} to {hi}") }
}

/// The lines of a block as rules: one for each line, which it finds after the first line and
/// those whose results it uses. The first line comes last in `given`.
struct Lines {
    rules: Vec<Rule>,
    /// The names for the results of each line, and the branch that they are for. Without a branch
    /// they are for all of them, as in `either(r) = ..`.
    named: Vec<Option<(Option<usize>, Vec<String>)>>,
}

/// The word in front of results that any branch gives.
const EITHER: &str = "either";

/// The values in the list of an operation.
fn values(text: &str) -> Vec<String> {
    let inside = text.split_once('(').map_or("", |(_, rest)| rest);
    inside
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|w| w.starts_with(|c: char| c.is_ascii_lowercase()) && *w != "const")
        .map(str::to_owned)
        .collect()
}

impl Lines {
    fn read(of: &Replaced<'_>) -> Result<Self> {
        ensure!(!of.lines.is_empty(), "line {}: `replaces` has no lines", of.line);
        for Taken { name, .. } in &of.takes {
            ensure!(
                of.lines.iter().any(|(_, text)| values(text).contains(name)),
                "line {}: {} takes {name}, and no line below has it",
                of.line,
                of.operation
            );
        }
        let split: Vec<_> = of
            .lines
            .iter()
            .map(|(at, text)| match text.split_once('=') {
                Some((arm, shape)) => (*at, Some(arm.trim()), shape.trim()),
                None => (*at, None, text.trim()),
            })
            .collect();
        let text = |given: &[usize], find: usize| {
            let mut out = "\n".repeat(of.line.saturating_sub(1));
            let mut now = of.line;
            let _ = write!(out, "rule {}", of.operation.to_lowercase().replace('_', "-"));
            let mut put = |at: usize, line: String| {
                // The last line can be there twice, as `given` and as `find`.
                out.push_str(&"\n".repeat((at - now).max(1)));
                now = at;
                out.push_str(&line);
            };
            // Any branch has a name of its own here, and the rule finds every one of them.
            let arm = |j: usize| match split[j].1 {
                None => format!("B{j}(*rest{j})"),
                Some(arm) => match arm.strip_prefix(EITHER) {
                    Some(names) => format!("B{j}{names}"),
                    None => arm.to_owned(),
                },
            };
            for &j in given {
                put(split[j].0, format!("given {} = {}", arm(j), split[j].2));
            }
            put(split[find].0, format!("find {}", split[find].2));
            out.push_str("\nthen 0()");
            out
        };
        let named = |j: usize| split[j].1.map(values).unwrap_or_default();
        let one = |text: String| -> Result<Rule> {
            let mut rules = pattern::read(&text)?;
            pattern::check(&rules)?;
            let mut rule = rules.pop().context("no rule")?;
            // A result has the name that its reader gives it, so readers come first.
            rule.given.reverse();
            Ok(rule)
        };
        // All names of branches together.
        let every: Vec<_> = (0..split.len()).collect();
        one(text(&every, split.len() - 1))?;
        let mut rules = Vec::new();
        for k in every {
            let mut need = BTreeSet::new();
            let mut open = vec![k];
            while let Some(i) = open.pop() {
                let used = values(split[i].2);
                let from = (0..i).filter(|&j| named(j).iter().any(|n| used.contains(n)));
                let from: Vec<_> = from.filter(|j| need.insert(*j)).collect();
                open.extend(from);
            }
            if k > 0 {
                need.insert(0);
            }
            rules.push(one(text(&need.into_iter().collect::<Vec<_>>(), k))?);
        }
        let named = split
            .iter()
            .map(|(_, arm, _)| {
                let arm = (*arm)?;
                let branch = arm.split('(').next()?.trim();
                let branch = if branch == EITHER { None } else { Some(branch.parse().ok()?) };
                Some((branch, values(arm)))
            })
            .collect();
        Ok(Self { rules, named })
    }
}

/// One place where all lines run.
#[derive(Default)]
struct Place {
    /// For each line of the block, the statements that it stands for.
    lines: Vec<BTreeSet<usize>>,
    /// The values that the operands of the new operation are here.
    takes: BTreeMap<String, u32>,
    /// Results that the new operation does not give: the statement, its branch and the number.
    lost: BTreeSet<(usize, usize, usize)>,
    /// What an operand of the new operation is here, if that does not fit its type.
    odd: Option<String>,
}

/// Why a value of this program is no operand of the new operation.
fn misfit(taken: &Taken, found: &pattern::Use, types: &pattern::Types) -> Option<String> {
    let [lo, hi] = &taken.range;
    let (x, t) = found.names.get(&taken.name)?;
    if let Some(n) = found.constants.get(x) {
        return (n < lo || n > hi).then(|| format!("{} is {n}", taken.name));
    }
    let fits = types.ranges.get(t).is_some_and(|(a, b)| lo <= a && b <= hi);
    (!fits).then(|| format!("{} has the type {}", taken.name, types.name(*t)))
}

/// The operands of the new operation that a found line names.
fn operands(of: &Replaced<'_>, found: &pattern::Use) -> BTreeMap<String, u32> {
    let value = |t: &Taken| Some((t.name.clone(), found.names.get(&t.name)?.0));
    of.takes.iter().filter_map(value).collect()
}

/// The places of a program, by function and first statement. All lines of a place are about the same
/// operands. Where a line fits several statements with different ones, the first statement counts.
fn places(
    lines: &Lines,
    of: &Replaced<'_>,
    program: &Program,
) -> Result<BTreeMap<(usize, usize), Place>> {
    let mut out: BTreeMap<(usize, usize), Place> = BTreeMap::new();
    for (k, rule) in lines.rules.iter().enumerate() {
        let mut all = pattern::loose_uses(rule, &program.doc)?;
        all.sort_by_key(|found| found.call);
        for found in all {
            let first = found.given.last().copied().unwrap_or(found.call);
            let place = if k == 0 {
                out.entry((found.function, first)).or_default()
            } else if let Some(place) = out.get_mut(&(found.function, first)) {
                place
            } else {
                continue;
            };
            let takes = operands(of, &found);
            if takes.iter().any(|(name, x)| place.takes.get(name).is_some_and(|y| x != y)) {
                continue;
            }
            place.takes.extend(takes);
            place.lines.resize(lines.rules.len(), BTreeSet::new());
            place.lines[k].insert(found.call);
            if place.odd.is_none() {
                place.odd = of.takes.iter().find_map(|t| misfit(t, &found, &program.types));
            }
            let step = found.steps.last().context("a use without a line")?;
            for (b, results) in step.outs.iter().enumerate() {
                // The builtins come first and have no names.
                let names = lines.named[k].as_ref();
                let names = names.filter(|n| n.0.is_none_or(|of| of == b)).map(|n| &n.1);
                let builtins = program.types.lead(&step.info.outs[b]);
                for (j, x) in results.iter().enumerate().skip(builtins) {
                    let name = names.and_then(|n| n.get(j - builtins));
                    // Some operations hand on an operand.
                    if !step.args.contains(x) && name.is_none_or(|n| !of.gives.contains(n)) {
                        place.lost.insert((found.call, b, j));
                    }
                }
            }
        }
    }
    out.retain(|_, place| {
        place.lines.len() == lines.rules.len() && place.lines.iter().all(|l| !l.is_empty())
    });
    Ok(out)
}

/// A program with the statements that a jump leads to.
struct Code<'a> {
    p: &'a SierraProgram,
    marks: BTreeSet<usize>,
    registry: Registry,
}

impl<'a> Code<'a> {
    fn new(p: &'a SierraProgram) -> Result<Self> {
        let registry = Registry::new(p).map_err(|e| anyhow!("{e}"))?;
        let calls = p.statements.iter().filter_map(|s| match s {
            Statement::Invoke(call) => Some(&call.branches),
            Statement::Return(_) => None,
        });
        let marks = calls.flatten().filter_map(|b| match b.target {
            BranchTarget::Statement(i) => Some(i),
            BranchTarget::Fallthrough => None,
        });
        Ok(Self { p, marks: marks.collect(), registry })
    }
}

/// How often each branch of a statement was taken. Statements without code have no recorded runs, so
/// this reads on to the next one with code, and gives one unknown branch the runs that are left.
fn taken(code: &Code<'_>, visits: &BTreeMap<usize, u64>, at: usize) -> Option<Vec<u64>> {
    let Statement::Invoke(call) = &code.p.statements[at] else { return None };
    let to = |target: &BranchTarget, at: usize| match target {
        BranchTarget::Fallthrough => at + 1,
        BranchTarget::Statement(i) => *i,
    };
    let known: Vec<Option<u64>> = call
        .branches
        .iter()
        .map(|b| {
            let mut i = to(&b.target, at);
            loop {
                if let Some(n) = visits.get(&i) {
                    return Some(*n);
                }
                // Other ways can reach the code behind a jump, and code that one leads to.
                let Statement::Invoke(next) = &code.p.statements[i] else { return None };
                let falls = matches!(next.branches.as_slice(), [b] if b.target == BranchTarget::Fallthrough);
                if !falls || code.marks.contains(&(i + 1)) {
                    return None;
                }
                i += 1;
            }
        })
        .collect();
    let rest = visits.get(&at).copied().unwrap_or(0).checked_sub(known.iter().flatten().sum())?;
    let open = known.iter().filter(|n| n.is_none()).count();
    (rest == 0 || open == 1).then(|| known.into_iter().map(|n| n.unwrap_or(rest)).collect())
}

/// What the recorded runs of a statement cost.
fn spent(code: &Code<'_>, program: &Program, at: usize) -> Result<Span> {
    let runs = program.visits.get(&at).copied().unwrap_or(0);
    let Statement::Invoke(call) = &code.p.statements[at] else { return Ok(Span::default()) };
    let lf = code.registry.libfunc(call.libfunc).context("unknown operation")?;
    let prices = fixed_prices(lf).into_iter().map(|p| p.as_ref().map(Cost::new));
    let prices = prices.collect::<Option<Vec<_>>>().with_context(|| {
        let name = code.p.libfuncs.iter().find(|d| d.id == call.libfunc).map(|d| &*d.long.generic);
        format!("{} has no fixed price", name.unwrap_or("an operation"))
    })?;
    if let Some(taken) = taken(code, &program.visits, at).filter(|t| t.len() == prices.len()) {
        let each = prices.iter().zip(taken).map(|(c, n)| Span([*c, *c]).times(n));
        return Ok(each.fold(Span::default(), Span::plus));
    }
    Ok(Span::of(prices).unwrap_or_default().times(runs))
}

/// What one program says.
struct Row {
    name: String,
    uses: usize,
    functions: usize,
    /// Places where other code needs a result that the new operation does not give.
    kept: usize,
    /// Places where an operand does not fit the type of the new operation, and the first reason.
    odd: (usize, Option<String>),
    calls: u64,
    runs: u64,
    before: Span,
    after: Span,
    /// The gas of all recorded lines.
    total: i64,
}

fn row(source: &Source, lines: &Lines, of: &Replaced<'_>, price: Span) -> Result<Row> {
    let program = source.read()?;
    let p = hc_sierra::parse_json(&program.bytes)?;
    let code = Code::new(&p)?;
    let readers = pattern::readers(&program.doc)?;
    let (mut uses, mut kept, mut odd, mut runs) = (0, 0, (0, None), 0);
    let mut functions = BTreeSet::new();
    let mut before = Span::default();
    // A statement belongs to one place.
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    for ((function, first), place) in places(lines, of, &program)? {
        if let Some(why) = place.odd {
            odd.0 += 1;
            odd.1.get_or_insert(why);
            continue;
        }
        let all: BTreeSet<usize> = place.lines.iter().flatten().copied().collect();
        if place.lost.iter().any(|x| readers[function].beyond(*x, &all)) {
            kept += 1;
            continue;
        }
        if all.iter().any(|at| seen.contains(at)) {
            continue;
        }
        uses += 1;
        functions.insert(function);
        runs += program.visits.get(&first).copied().unwrap_or(0);
        seen.extend(&all);
        for at in all {
            before = before.plus(spent(&code, &program, at)?);
        }
    }
    Ok(Row {
        name: source.name.clone(),
        uses,
        functions: functions.len(),
        kept,
        odd,
        calls: program.calls,
        runs,
        before,
        after: price.times(runs),
        total: mine::recorded(&program)?,
    })
}

/// The answer for one operation.
pub(crate) struct Worth {
    rows: Vec<Row>,
    unread: Vec<String>,
}

/// Look at every program below these paths.
pub(crate) fn worth(paths: &[PathBuf], of: &Replaced<'_>, prices: &[Price]) -> Result<Worth> {
    let lines = Lines::read(of)?;
    let price = Span::of(prices.iter().map(Cost::new)).context("an operation without a price")?;
    let mut out = Worth { rows: vec![], unread: vec![] };
    for source in sources(paths)? {
        match row(&source, &lines, of, price) {
            Ok(row) => out.rows.push(row),
            Err(why) => out.unread.push(format!("{}: {why:#}", source.name)),
        }
    }
    Ok(out)
}

impl Worth {
    fn sum<T: std::iter::Sum>(&self, f: impl Fn(&Row) -> T) -> T {
        self.rows.iter().map(f).sum()
    }

    fn spans(&self) -> [Span; 2] {
        let sum = |f: fn(&Row) -> Span| self.rows.iter().map(f).fold(Span::default(), Span::plus);
        [sum(|r| r.before), sum(|r| r.after)]
    }

    /// What was found, what ran, and the estimate, as far as there is one.
    pub(crate) fn text(&self) -> (String, String, Option<String>) {
        let uses = self.sum(|r| r.uses);
        let with = self.rows.iter().filter(|r| r.uses > 0).count();
        let mut found = format!(
            "{} of the code in `replaces`, in {}, in {with} of {}",
            count(uses, "use"),
            count(self.sum(|r| r.functions), "function"),
            count(self.rows.len(), "program")
        );
        let kept: usize = self.sum(|r| r.kept);
        if kept > 0 {
            let _ = write!(
                found,
                ". {} not counted: other code needs a result that has no name of an output here",
                if kept == 1 { "1 more is".into() } else { format!("{kept} more are") }
            );
        }
        let odd: usize = self.sum(|r| r.odd.0);
        if let Some(why) = self.rows.iter().find_map(|r| r.odd.1.as_ref()) {
            let _ = write!(
                found,
                ". {} not counted: an operand may not fit its type. In the first one {why}",
                if odd == 1 { "1 more is".into() } else { format!("{odd} more are") }
            );
        }
        for why in self.unread.iter().take(3) {
            let _ = write!(found, ". Not read: {why}");
        }
        let calls: u64 = self.sum(|r| r.calls);
        let runs: u64 = self.sum(|r| r.runs);
        if calls == 0 {
            return (
                found,
                "no recorded calls: visits.json is missing next to the programs".into(),
                None,
            );
        }
        let ran = format!("the first of these lines runs {runs} times in {calls} recorded calls");
        if runs == 0 {
            return (found, ran, None);
        }
        let [before, after] = self.spans();
        let saved = before.saved(after).part(0);
        let total = self.sum(|r| r.total);
        let change = |i: usize| format!("{} -> {}", range(before.part(i)), range(after.part(i)));
        // A loss in every case is no saving.
        let (verb, saved, more) = if saved[1] < 0 {
            ("That would cost", [-saved[1], -saved[0]], " more")
        } else {
            ("That would save", saved, "")
        };
        let share = saved.map(|n| mine::share(n, total));
        let share = if share[0] == share[1] { share[0].clone() } else { share.join(" to ") };
        let estimate = format!(
            "{} gas, {} steps, {} range checks for these lines. {verb} {} gas{more}, {share} of the \
             gas of all recorded lines. By declared prices, without the stores and jumps around them. Nothing \
             checks that these lines compute the meaning",
            change(0),
            change(1),
            change(2),
            range(saved)
        );
        (found, ran, Some(estimate))
    }

    pub(crate) fn json(&self) -> Value {
        let [before, after] = self.spans();
        let programs: Vec<_> = self
            .rows
            .iter()
            .map(|r| {
                json!({"program": r.name, "uses": r.uses, "not_counted": r.kept, "other_types": r.odd.0, "runs": r.runs,
                       "recorded_calls": r.calls, "before": r.before.json(), "after": r.after.json(),
                       "recorded_gas": r.total})
            })
            .collect();
        json!({
            "basis": Basis::Estimated.word(), "uses": self.sum(|r| r.uses), "not_counted": self.sum(|r| r.kept),
            "other_types": self.sum(|r| r.odd.0),
            "runs": self.sum(|r| r.runs), "recorded_calls": self.sum(|r| r.calls),
            "before": before.json(), "after": after.json(), "saves": before.saved(after).json(),
            "recorded_gas": self.sum(|r| r.total), "programs": programs, "unread": self.unread,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &[&str]) -> Result<Lines> {
        let lines: Vec<_> = (11..).zip(text.iter().map(|l| (*l).to_owned())).collect();
        Lines::read(&Replaced {
            operation: "my_op",
            line: 10,
            lines: &lines,
            takes: vec![Taken { name: "a".into(), range: [0.into(), 1.into()] }],
            gives: BTreeSet::new(),
        })
    }

    #[test]
    fn a_line_is_found_after_the_first_and_what_it_uses() {
        let all = lines(&[
            "u128_eq(a, b)",
            "0(d) = u128_overflowing_sub(a, b)",
            "0(q, r) = u128_safe_divmod(d, 7)",
            "u128_is_zero(r)",
        ])
        .unwrap();
        let given: Vec<_> = all.rules.iter().map(|r| r.given.len()).collect();
        assert_eq!(given, [0, 1, 2, 3]);
        let names = Some((Some(0), vec!["q".to_owned(), "r".to_owned()]));
        assert_eq!(all.named, [None, Some((Some(0), vec!["d".to_owned()])), names, None]);
        let all = lines(&["either(s) = u128_overflowing_add(a, b)", "u128_is_zero(s)"]).unwrap();
        assert_eq!(all.named, [Some((None, vec!["s".to_owned()])), None]);
    }

    #[test]
    fn a_wrong_name_has_its_line() {
        let why = |text: &[&str]| lines(text).err().unwrap().to_string();
        assert!(why(&["u128_eq(a, b)", "u128_equal(a, b)"]).contains("line 12"));
        assert!(why(&["u128_eq(a, b)", "5(x) = u128_overflowing_sub(a, b)"]).contains("line 12"));
        assert!(why(&["u128_eq(b, c)"]).contains("takes a"));
        assert!(why(&[]).contains("no lines"));
    }

    #[test]
    fn savings_take_the_worst_and_the_best_case() {
        let cost = |gas| Cost([gas, gas / 100, 0]);
        let old = Span::of([cost(500), cost(900)]).unwrap();
        let new = Span::of([cost(300), cost(600)]).unwrap();
        assert_eq!(old.saved(new).part(0), [-100, 600]);
        assert_eq!(old.plus(new).times(2).part(0), [1600, 3000]);
    }
}
