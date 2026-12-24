//! Compute a hash or a storage address once.
//!
//! Contracts often read a map entry, check it and write it back, and hash the key each time. This
//! pass numbers values within a function and finds a later computation of a value that every path
//! has already made. It carries the first result there, in a temporary cell if nothing in between
//! moves the stack by an unknown amount and in a local cell otherwise, and removes what only the
//! second computation needed. System calls stay as they are, and no loaded value is reused.
//!
//! Nothing here is trusted, and there is no structural certificate. The improvement checker names
//! the results of these operations (`Improve/Names.lean`) and compares the programs.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result};
use serde_json::{Value, json};

use super::body::{Body, From, Info, Pass, Values, finish, moves, pure, setup};
use super::inline::{Costs, Product, valid};
use super::keep::Keep;

/// Operations worth a carried cell. The results depend on the operands alone.
fn costly(name: &str) -> bool {
    matches!(name, "pedersen" | "hades_permutation" | "storage_base_address_from_felt252")
}

#[derive(Clone, PartialEq, Eq)]
struct Facts {
    vars: BTreeMap<u64, u32>,
    /// The line that computed a value, by the number of its first result.
    made: BTreeMap<u32, usize>,
}

/// The line `later` computes what `first` did.
#[derive(Clone, Copy)]
struct Match {
    first: usize,
    later: usize,
}

/// The body of a function that computes at least two values worth a cell.
fn body(pass: &Pass<'_>, f: usize) -> Option<Body> {
    let body = pass.body(f)?;
    let worth = body.lines.iter().filter(|l| pass.info(l).is_some_and(|d| costly(&d.name)));
    (worth.count() > 1).then_some(body)
}

/// Values and computations before each line. Predecessors come first.
fn matches(pass: &Pass<'_>, body: &Body) -> Vec<Match> {
    let mut values = Values::default();
    let place = body.places();
    let mut before: Vec<Option<Facts>> = vec![None; body.lines.len() + 1];
    before[0] = Some(Facts {
        vars: body.params.iter().map(|&v| (v, values.fresh())).collect(),
        made: BTreeMap::new(),
    });
    let mut found = Vec::new();
    for (i, line) in body.lines.iter().enumerate() {
        let Some(mut facts) = before[i].take() else { continue };
        if line.dead {
            join(&mut before[i + 1], facts, &mut values);
            continue;
        }
        let Some(info) = pass.info(line) else { continue };
        let args: Vec<u32> = line
            .args
            .iter()
            .map(|x| facts.vars.remove(x).unwrap_or_else(|| values.fresh()))
            .collect();
        let n = line.branches.len();
        for (k, (to, outs)) in line.branches.iter().enumerate() {
            let mut next = if k + 1 == n {
                std::mem::replace(
                    &mut facts,
                    Facts { vars: BTreeMap::new(), made: BTreeMap::new() },
                )
            } else {
                facts.clone()
            };
            let results = if n == 1 {
                results(info, &args, outs.len(), &mut values)
            } else {
                outs.iter().map(|_| values.fresh()).collect()
            };
            if costly(&info.name)
                && let Some(&key) = results.get(1)
            {
                if let Some(&first) = next.made.get(&key) {
                    found.push(Match { first, later: line.mark });
                } else {
                    next.made.insert(key, line.mark);
                }
            }
            next.vars.extend(outs.iter().copied().zip(results));
            let to = to.map_or(i + 1, |mark| place[&mark]);
            join(&mut before[to], next, &mut values);
        }
    }
    found
}

/// Use the results of `m.first` at `m.later`.
fn reuse(pass: &mut Pass<'_>, body: &mut Body, m: Match) -> Option<()> {
    let (first, later) = (body.at(m.first)?, body.at(m.later)?);
    let source = body.lines[first].clone();
    let target = body.lines[later].clone();
    let info = pass.info(&source)?.clone();
    let types = info.outs.first()?;
    let (made, wanted) = (source.plain()?.to_vec(), target.plain()?.to_vec());
    let used: Vec<usize> =
        (1..made.len()).filter(|&j| !pass.forget(body, later + 1, wanted[j])).collect();
    // Declared first, so that the numbers of the declarations follow the order of the program.
    for &j in std::iter::once(&0).chain(&used) {
        pass.declare("rename", Some(types[j]), &[types[j]], &[types[j]]);
    }
    let copied: Vec<_> = used.iter().map(|&j| (made[j], types[j])).collect();
    let kept = pass.carry(body, From::After(m.first, 0), m.later, &copied, false)?;
    let later = body.at(m.later)?;
    body.lines[later].dead = true;
    let mut new = vec![pass.rename(target.args[0], wanted[0], info.params[0])];
    for (&j, x) in used.iter().zip(kept) {
        new.push(pass.rename(x, wanted[j], types[j]));
    }
    body.lines.splice(later + 1..=later, new);
    let unused = target.args[1..].iter().copied().zip(info.params[1..].iter().copied());
    pass.sweep(body, unused.map(|(x, t)| (later, x, t)).collect());
    Some(())
}

fn results(info: &Info, args: &[u32], n: usize, values: &mut Values) -> Vec<u32> {
    let name = info.name.as_str();
    match (name, args) {
        (_, [x]) if moves(name) && n == 1 => vec![*x],
        ("store_local", [_, x]) => vec![*x],
        ("dup" | "snapshot_take", [x]) if n == 2 => vec![*x; 2],
        ("struct_construct", _) => {
            let x = values.of("struct".into(), args);
            values.parts.insert(x, args.to_vec());
            vec![x]
        }
        ("struct_deconstruct", [x]) => match values.parts.get(x) {
            Some(parts) if parts.len() == n => parts.clone(),
            _ => (0..n).map(|j| values.of(format!("part {j}"), args)).collect(),
        },
        _ if costly(name) && n > 1 && !args.is_empty() => std::iter::once(values.fresh())
            .chain((1..n).map(|j| values.of(format!("{name} {j}"), &args[1..])))
            .collect(),
        _ if pure(name) && n == 1 => vec![values.of(info.spelling.clone(), args)],
        _ => (0..n).map(|_| values.fresh()).collect(),
    }
}

/// Keep what holds on both paths.
fn join(old: &mut Option<Facts>, new: Facts, values: &mut Values) {
    let Some(old) = old else {
        *old = Some(new);
        return;
    };
    for (var, x) in &mut old.vars {
        if new.vars.get(var) != Some(x) {
            *x = values.fresh();
        }
    }
    old.made.retain(|key, line| new.made.get(key) == Some(line));
}

/// All sites, the last one of each function first. A site can make others unnecessary.
fn rewrite(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let mut pass = setup(input, &p)?;
    let mut bodies = BTreeMap::new();
    let mut sites = Vec::new();
    for f in 0..p.functions.len() {
        let Some(mut body) = body(&pass, f) else { continue };
        let mut declined = BTreeSet::new();
        let mut changed = false;
        loop {
            let found = matches(&pass, &body);
            let Some(m) = found.into_iter().rfind(|m| {
                m.later < p.statements.len() && keep.allows(m.later) && !declined.contains(&m.later)
            }) else {
                break;
            };
            declined.insert(m.later);
            let old = body.lines.clone();
            if reuse(&mut pass, &mut body, m).is_some() {
                sites.push(json!({"call": m.later, "first": m.first}));
                changed = true;
            } else {
                body.lines = old;
            }
        }
        if changed {
            bodies.insert(f, body);
        }
    }
    let cert = json!({"format": "hc-reuse/v1", "sites": sites});
    if bodies.is_empty() {
        return Ok((input.clone(), entries.clone(), cert));
    }
    let (doc, moved) = finish(pass, input, entries, &bodies)?;
    Ok((doc, moved, cert))
}

/// The sites that a search may try. Unlike `apply`, it does not require that all fit together.
pub(super) fn candidates(input: &Value, entries: &Costs) -> Result<Vec<usize>> {
    super::keep::calls(&rewrite(input, entries, &Keep::default())?.2)
}

pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    let product = rewrite(input, entries, keep)?;
    if product.2["sites"].as_array().is_some_and(|sites| !sites.is_empty()) {
        valid(&product).context("a carried value is out of reach")?;
    }
    Ok(product)
}
