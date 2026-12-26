//! Look for operations that a rule could save: repeats, operations on constants, outcomes that the
//! types decide, and tests of a value that was just computed.
//!
//! The gas of a candidate is the price of the operations that a rule would remove, at their
//! dearest branch. The replacement may cost something as well, and another line may still need the
//! operation, so it is an upper bound. Two candidates can name the same operation.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow};
use hc_compile::gas::fixed_prices;
use hc_compile::registry::Registry;
use hc_sierra::{GenericArg, Statement};
use num_bigint::BigInt;
use serde_json::{Value, json};

use super::super::body::{Info, setup};
use super::super::pattern::{Scan, Trace, Types, settled};
use super::super::refund::PRICES;
use super::{Basis, Notes, Program, Source, count};
use crate::report::say;

/// What the system charges for a storage read in the pinned compiler's runner, on top of the code.
const READ: i64 = 5_000;
const STORAGE: &str = "storage_read_syscall";

/// What `reuse` keeps.
const REUSED: [&str; 3] = ["pedersen", "hades_permutation", "storage_base_address_from_felt252"];

/// Why an operation may not be needed. The name of the operation goes with it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Again,
    Constants,
    /// One operand is this small constant, at this place.
    With(u8, usize),
    Decided,
    Request,
    /// A match on the result of the operation.
    Test,
}

#[derive(Default)]
struct Candidate {
    uses: usize,
    programs: BTreeSet<usize>,
    runs: u64,
    /// Price times recorded runs.
    gas: i64,
    /// The operations that a rule would remove: the program and the line of each, with the gas.
    lines: BTreeMap<(usize, usize), i64>,
    /// The least and the most that one run could save.
    price: Option<(i64, i64)>,
}

/// What each operation costs at its cheapest and at its dearest branch.
fn prices(program: &Program) -> Result<BTreeMap<u64, [i64; 2]>> {
    let p = hc_sierra::parse_json(&program.bytes)?;
    let registry = Registry::new(&p).map_err(|e| anyhow!("{e}"))?;
    let mut out = BTreeMap::new();
    for d in &p.libfuncs {
        let Some(lf) = registry.libfunc(d.id) else { continue };
        let price = fixed_prices(lf).into_iter().flatten().map(|(cost, tokens)| {
            let of = |t| PRICES.iter().find(|p| p.0 == t).map_or(0, |p| i64::from(p.1));
            cost.value() + tokens.iter().map(|(t, n)| of(*t) * n).sum::<i64>()
        });
        let price: Vec<i64> = price.collect();
        let extra = if d.long.generic == STORAGE { READ } else { 0 };
        let ends = [price.iter().min(), price.iter().max()];
        out.insert(d.id.0, ends.map(|n| n.unwrap_or(&0) + extra));
    }
    Ok(out)
}

/// The gas of all recorded lines, each at its cheapest branch. The calls cost at least this much, so a
/// part of it is not shown smaller than it is.
pub(super) fn recorded(program: &Program) -> Result<i64> {
    let p = hc_sierra::parse_json(&program.bytes)?;
    let prices = prices(program)?;
    let gas = program.visits.iter().filter_map(|(at, runs)| {
        let Statement::Invoke(call) = p.statements.get(*at)? else { return None };
        Some(prices.get(&call.libfunc.0)?[0] * i64::try_from(*runs).ok()?)
    });
    Ok(gas.sum())
}

/// An operand of 0 or 1 can make one of these trivial. It says nothing about a hash.
fn arithmetic(name: &str) -> bool {
    ["u8_", "u16_", "u32_", "u64_", "u128_", "bounded_int_", "felt252_", "bool_", "bitwise"]
        .iter()
        .any(|start| name.starts_with(start))
}

/// The types alone fix the branch.
fn decided(types: &Types, info: &Info) -> bool {
    let range = |a: Option<&GenericArg>| match a {
        Some(GenericArg::Type(t)) => types.ranges.get(&t.0),
        _ => None,
    };
    match (info.name.as_str(), range(info.args.first()), range(info.args.get(1))) {
        ("downcast", Some(from), Some(to)) => to.0 <= from.0 && from.1 <= to.1,
        ("bounded_int_div_rem", Some(of), Some(by)) => of.0 >= BigInt::ZERO && of.1 < by.0,
        _ => false,
    }
}

fn collect(
    at: usize,
    program: &Program,
    all: &mut BTreeMap<(Kind, String), Candidate>,
) -> Result<()> {
    let p = hc_sierra::parse_json(&program.bytes)?;
    let prices = prices(program)?;
    let pass = setup(&program.doc, &p)?;
    let types = &program.types;
    for f in 0..p.functions.len() {
        let Some(body) = pass.body(f) else { continue };
        let mut scan = Scan::default();
        scan.walk(
            &pass,
            types,
            &body,
            |info| settled(&info.name) || info.name == STORAGE,
            |scan, i, info, args, facts| {
                let line = &body.lines[i];
                let price = line.lib.and_then(|l| prices.get(&l)).map_or(0, |p| p[1]);
                let runs = program.visits.get(&line.mark).copied().unwrap_or(0);
                let gas = |price: i64| price * i64::try_from(runs).unwrap_or(i64::MAX);
                let mut add = |kind: Kind, name: &str, price: i64, mark: usize| {
                    let row = all.entry((kind, name.to_owned())).or_default();
                    row.uses += 1;
                    row.programs.insert(at);
                    row.runs += runs;
                    row.gas += gas(price);
                    row.lines.insert((at, mark), gas(price));
                    let (lo, hi) = row.price.unwrap_or((price, price));
                    row.price = Some((lo.min(price), hi.max(price)));
                };
                let values = &args[types.lead(&info.params).min(args.len())..];
                let repeated = || {
                    facts.ran.iter().any(|(mark, _)| {
                        scan.traces.get(mark).is_some_and(|t| {
                            t.args.len() == args.len()
                                && t.args.ends_with(values)
                                && body
                                    .at(*mark)
                                    .and_then(|j| pass.info(&body.lines[j]))
                                    .is_some_and(|other| other.spelling == info.spelling)
                        })
                    })
                };
                if info.name == STORAGE {
                    if repeated() {
                        add(Kind::Request, STORAGE, price, line.mark);
                    }
                    return;
                }
                if info.name.starts_with("enum_match")
                    && let Some(maker) = values.first().and_then(|x| {
                        let made = |t: &Trace| t.outs == [vec![*x]];
                        let mark = scan.traces.iter().find(|(_, t)| made(t))?.0;
                        Some(&body.lines[body.at(*mark)?])
                    })
                    && let Some(info) = pass.info(maker)
                {
                    let price = maker.lib.and_then(|l| prices.get(&l)).map_or(0, |p| p[1]);
                    add(Kind::Test, &info.name, price, maker.mark);
                }
                if !settled(&info.name) || price == 0 {
                    return;
                }
                let constant = |x: &u32| scan.constants.get(x);
                if !values.is_empty() && values.iter().all(|x| constant(x).is_some()) {
                    add(Kind::Constants, &info.name, price, line.mark);
                } else if repeated() {
                    add(Kind::Again, &info.name, price, line.mark);
                } else if decided(types, info) {
                    add(Kind::Decided, &info.name, price, line.mark);
                } else if arithmetic(&info.name)
                    && let Some((j, n)) = values.iter().enumerate().find_map(|(j, x)| {
                        let n = constant(x)?;
                        [0u8, 1].into_iter().find(|k| *n == BigInt::from(*k)).map(|k| (j, k))
                    })
                {
                    add(Kind::With(n, j), &info.name, price, line.mark);
                }
            },
        );
    }
    Ok(())
}

impl Kind {
    fn says(self, name: &str) -> String {
        match self {
            Self::Again => format!("{name} again on the same operands"),
            Self::Constants => format!("{name} on constants"),
            Self::With(n, j) => format!("{name} with {n} as operand {}", j + 1),
            Self::Decided => format!("{name} whose types leave one outcome"),
            Self::Request => format!("{name} again on the same address"),
            Self::Test => format!("a match on the result of {name}"),
        }
    }

    /// A rule to start from, if the text can say it.
    fn rule(self, name: &str) -> Option<String> {
        let title = name.replace('_', "-");
        Some(match self {
            Self::Again => format!(
                "rule again-{title}\ngiven B(*r) = {name}<*T>(*x)\nfind {name}<*T>(*x)\nthen B(*r)"
            ),
            Self::Constants => {
                format!("rule known-{title}\nfind {name}(*x)\nwhen const *x\nthen compute")
            }
            Self::Decided if name == "downcast" => format!(
                "rule fits-{title}\nfind {name}<A, B>(x)\nwhen min(B) <= min(A)\nwhen max(A) <= max(B)\nthen 0(x)"
            ),
            Self::Test if name == "bool_not_impl" => {
                "rule negated-match\ngiven 0(y) = bool_not_impl(x)\nfind enum_match_v2<T>(y)\n\
                 then enum_match_v2<T>(x) {0(u) => 1(u), 1(u) => 0(u)}"
                    .into()
            }
            _ => return None,
        })
    }

    /// The shipped rule that covers it.
    fn covered(self, name: &str, shipped: &[super::Rule]) -> Option<&'static str> {
        let of = |rule: &str| {
            shipped.iter().any(|r| {
                r.name == rule
                    && r.text
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .any(|w| w == name)
            })
        };
        match self {
            Self::Again if of("again") => Some("again"),
            Self::Constants if of("known") => Some("known"),
            Self::Again if REUSED.contains(&name) => Some("reuse"),
            _ => None,
        }
    }

    /// What stands between the candidate and a proof.
    fn state(self, covered: Option<&str>) -> String {
        match (covered, self) {
            (Some(rule), _) => format!("the shipped rule `{rule}` covers it"),
            (_, Self::Request) => {
                "open. It needs another claim: the theorem keeps every request".into()
            }
            _ => "open: no shipped rule names it".into(),
        }
    }
}

/// A candidate with what it is and the shipped rule that covers it.
type Row = ((Kind, String), Candidate, Option<&'static str>);

/// Open candidates first. Then by the sum of two places: recorded gas and number of programs.
fn ranked(all: BTreeMap<(Kind, String), Candidate>, shipped: &[super::Rule]) -> Vec<Row> {
    // How many candidates have more. Equal ones share a place.
    let place = |c: &Candidate| {
        let more = |f: fn(&Candidate) -> i64| all.values().filter(|o| f(o) > f(c)).count();
        more(|c| c.gas) + more(|c| i64::try_from(c.programs.len()).unwrap_or(i64::MAX))
    };
    let places: Vec<_> = all.values().map(place).collect();
    let mut rows: Vec<_> = places
        .into_iter()
        .zip(all)
        .map(|(place, (what, c))| {
            let covered = what.0.covered(&what.1, shipped);
            (place, (what, c, covered))
        })
        .collect();
    rows.sort_by_key(|(place, (_, c, covered))| {
        (covered.is_some(), *place, std::cmp::Reverse(c.gas))
    });
    rows.into_iter().map(|(_, row)| row).collect()
}

/// The gas of the operations that these candidates name, each counted once.
fn union<'a>(rows: impl Iterator<Item = &'a Row>) -> i64 {
    let mut lines: BTreeMap<(usize, usize), i64> = BTreeMap::new();
    for (_, c, _) in rows {
        for (at, gas) in &c.lines {
            let most = lines.entry(*at).or_default();
            *most = (*most).max(*gas);
        }
    }
    lines.values().sum()
}

/// A part of the recorded gas, for a reader.
pub(super) fn share(gas: i64, total: i64) -> String {
    let total = i128::from(total.max(1));
    let parts = (i128::from(gas).abs() * 10_000 + total / 2) / total;
    let sign = if gas < 0 && parts > 0 { "-" } else { "" };
    format!("{sign}{}.{:02}%", parts / 100, parts % 100)
}

pub(super) fn run(sources: &[Source], limit: usize) -> Result<Value> {
    let mut all = BTreeMap::new();
    let mut unread = Vec::new();
    let (mut calls, mut total) = (0, 0);
    for (i, source) in sources.iter().enumerate() {
        let done = source.read().and_then(|p| {
            collect(i, &p, &mut all)?;
            total += recorded(&p)?;
            Ok(p.calls)
        });
        match done {
            Ok(n) => calls += n,
            Err(why) => unread.push(format!("{}: {why:#}", source.name)),
        }
    }
    let rows = ranked(all, &super::pattern::library()?);
    let open = rows.iter().filter(|r| r.2.is_none()).count();
    say(format!(
        "{} candidates in {}, {open} of them open. The open ones come first, ranked by gas on {calls} \
         recorded calls and by number of programs",
        rows.len(),
        count(sources.len() - unread.len(), "program")
    ));
    for why in unread.iter().take(3) {
        say(format!("  not read  {why}"));
    }
    if unread.len() > 3 {
        say(format!("  not read  {} more", unread.len() - 3));
    }
    let most = union(rows.iter().filter(|r| r.2.is_none()));
    if calls > 0 {
        say(format!(
            "All open ones together name operations with at most {most} gas, {} of all recorded lines. \
             These have at least {total} gas by the declared prices. Each operation counts once here.",
            share(most, total)
        ));
    }
    let mut out = Vec::new();
    for (i, ((kind, name), c, covered)) in rows.iter().enumerate() {
        let says = kind.says(name);
        let rule = kind.rule(name);
        let state = kind.state(*covered);
        // Operations that another candidate names too.
        let others = rows.iter().filter(|(what, ..)| *what != (*kind, name.clone()));
        let others: Vec<_> = others.collect();
        let both = c.lines.keys().filter(|at| others.iter().any(|o| o.1.lines.contains_key(at)));
        let both = both.count();
        if i < limit {
            let mut notes = Notes::default();
            notes.add(
                Basis::Reported,
                format!("{} in {}", count(c.uses, "use"), count(c.programs.len(), "program")),
            );
            if calls > 0 {
                notes.add(Basis::Measured, format!("{} runs in the recorded calls", c.runs));
                notes.add(
                    Basis::Estimated,
                    format!(
                        "these operations cost at most {} gas there by the declared prices, {} of all \
                         recorded lines",
                        c.gas,
                        share(c.gas, total)
                    ),
                );
            }
            if both > 0 {
                let what = count(both, "operation");
                notes.add(Basis::Compared, format!("{what} of these are in another candidate too"));
            }
            notes.say("state", state.clone());
            say(format!("\n{}. {says}", i + 1));
            notes.print("   ");
            for line in rule.iter().flat_map(|r| r.lines()) {
                say(format!("     | {line}"));
            }
        }
        out.push(json!({"candidate": says, "uses": c.uses, "programs": c.programs.len(),
            "runs": c.runs, "gas_at_most": c.gas, "price": c.price, "rule": rule,
            "open": covered.is_none(), "in_others": both, "state": state}));
    }
    Ok(json!({"mined": sources.len() - unread.len(), "unread": unread, "recorded_calls": calls,
        "recorded_gas": total, "open_gas_at_most": most, "candidates": out}))
}

#[cfg(test)]
mod tests {
    use super::share;

    #[test]
    fn a_share_is_rounded() {
        assert_eq!(share(788, 1_000_000), "0.08%");
        assert_eq!(share(-788, 1_000_000), "-0.08%");
        assert_eq!(share(-1, 1_000_000), "0.00%");
        assert_eq!(share(5, 0), "500.00%");
    }
}
