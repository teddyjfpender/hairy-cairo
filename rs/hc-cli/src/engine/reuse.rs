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

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::registry::Registry;
use hc_sierra::{BranchTarget, GenericArg, SierraProgram, Statement};
use serde_json::{Value, json};

use super::emit::{Sheet, id, ty};
use super::inline::{Costs, Index, Product, extent, valid};
use super::keep::Keep;

/// Operations worth a carried cell. The results depend on the operands alone.
fn costly(name: &str) -> bool {
    matches!(name, "pedersen" | "hades_permutation" | "storage_base_address_from_felt252")
}

/// Other operations without an effect, with one result for each list of operands.
fn pure(name: &str) -> bool {
    matches!(
        name,
        "bool_to_felt252"
            | "class_hash_const"
            | "const_as_immediate"
            | "contract_address_const"
            | "felt252_add"
            | "felt252_mul"
            | "felt252_sub"
            | "storage_address_from_base_and_offset"
            | "storage_base_address_const"
    )
}

/// The result is the operand.
fn moves(name: &str) -> bool {
    matches!(
        name,
        "class_hash_to_felt252"
            | "contract_address_to_felt252"
            | "rename"
            | "storage_address_from_base"
            | "storage_address_to_felt252"
            | "store_temp"
            | "u8_to_felt252"
            | "u16_to_felt252"
            | "u32_to_felt252"
            | "u64_to_felt252"
            | "u128_to_felt252"
            | "unwrap_non_zero"
            | "upcast"
    )
}

#[derive(Clone)]
struct Info {
    name: String,
    /// The declaration, but for its number.
    spelling: String,
    params: Vec<u64>,
    outs: Vec<u64>,
}

/// A statement. Targets are the marks of other lines. A dead line still marks its place.
#[derive(Clone)]
struct Line {
    mark: usize,
    dead: bool,
    lib: Option<u64>,
    args: Vec<u64>,
    /// No target means the next line.
    branches: Vec<(Option<usize>, Vec<u64>)>,
}

impl Line {
    /// The results of a line that only goes on.
    fn plain(&self) -> Option<&[u64]> {
        match self.branches.as_slice() {
            [(None, outs)] => Some(outs),
            _ => None,
        }
    }
}

/// Values by number. Equal computations get equal numbers.
#[derive(Default)]
struct Values {
    known: BTreeMap<(String, Vec<u32>), u32>,
    parts: BTreeMap<u32, Vec<u32>>,
    next: u32,
}

impl Values {
    fn fresh(&mut self) -> u32 {
        self.next += 1;
        self.next
    }

    fn of(&mut self, what: String, args: &[u32]) -> u32 {
        if let Some(&n) = self.known.get(&(what.clone(), args.to_vec())) {
            return n;
        }
        let n = self.fresh();
        self.known.insert((what, args.to_vec()), n);
        n
    }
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

struct Body {
    lines: Vec<Line>,
    params: Vec<u64>,
}

struct Pass<'a> {
    p: &'a SierraProgram,
    sheet: Sheet,
    info: BTreeMap<u64, Info>,
    largest: u64,
    marks: usize,
}

impl Pass<'_> {
    fn info(&self, line: &Line) -> Option<&Info> {
        self.info.get(&line.lib?)
    }

    fn declare(&mut self, name: &str, t: Option<u64>, params: &[u64], outs: &[u64]) -> u64 {
        let args: Vec<_> = t.map(ty).into_iter().collect();
        let lib = self.sheet.lib(name, &args);
        self.info.entry(lib).or_insert_with(|| Info {
            name: name.into(),
            spelling: format!("{name}{t:?}"),
            params: params.to_vec(),
            outs: outs.to_vec(),
        });
        lib
    }

    fn line(&mut self, lib: u64, args: &[u64], outs: &[u64]) -> Line {
        self.marks += 1;
        Line {
            mark: self.marks,
            dead: false,
            lib: Some(lib),
            args: args.to_vec(),
            branches: vec![(None, outs.to_vec())],
        }
    }

    fn drop(&mut self, x: u64, t: u64) -> Line {
        let lib = self.declare("drop", Some(t), &[t], &[]);
        self.line(lib, &[x], &[])
    }

    fn rename(&mut self, x: u64, y: u64, t: u64) -> Line {
        let lib = self.declare("rename", Some(t), &[t], &[t]);
        self.line(lib, &[x], &[y])
    }

    fn body(&self, f: usize) -> Option<Body> {
        let lines: Vec<_> = extent(self.p, f)
            .map(|pc| {
                let (lib, args, branches) = match &self.p.statements[pc] {
                    Statement::Invoke(inv) => (
                        Some(inv.libfunc.0),
                        &inv.args,
                        inv.branches
                            .iter()
                            .map(|b| {
                                let to = match b.target {
                                    BranchTarget::Fallthrough => None,
                                    BranchTarget::Statement(q) => Some(q),
                                };
                                (to, b.results.iter().map(|v| v.0).collect())
                            })
                            .collect(),
                    ),
                    Statement::Return(args) => (None, args, vec![]),
                };
                let args = args.iter().map(|v| v.0).collect();
                Line { mark: pc, dead: false, lib, args, branches }
            })
            .collect();
        let forward =
            lines.iter().all(|l| l.branches.iter().all(|b| b.0.is_none_or(|to| to > l.mark)));
        let worth = lines.iter().filter(|l| self.info(l).is_some_and(|d| costly(&d.name))).count();
        let params = self.p.functions[f].params.iter().map(|(v, _)| v.0).collect();
        (forward && worth > 1).then_some(Body { lines, params })
    }

    /// Values and computations before each line. Predecessors come first.
    fn matches(&self, body: &Body) -> Vec<Match> {
        let mut values = Values::default();
        let place: BTreeMap<_, _> =
            body.lines.iter().enumerate().map(|(i, l)| (l.mark, i)).collect();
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
            let Some(info) = self.info(line) else { continue };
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
    fn reuse(&mut self, body: &mut Body, m: Match) -> Option<()> {
        let at = |body: &Body, mark: usize| body.lines.iter().position(|l| l.mark == mark);
        let (first, later) = (at(body, m.first)?, at(body, m.later)?);
        let source = body.lines[first].clone();
        let target = body.lines[later].clone();
        let info = self.info(&source)?.clone();
        let (made, wanted) = (source.plain()?.to_vec(), target.plain()?.to_vec());
        let used: Vec<usize> =
            (1..made.len()).filter(|&j| !self.forget(body, later, wanted[j])).collect();
        let region = Region::between(body, first, later)?;
        let local = region.unstable(self, body);

        // The second computation goes first, so that the places before it do not move.
        let mut new = vec![self.rename(target.args[0], wanted[0], info.params[0])];
        let mut carried = Vec::new();
        for &j in &used {
            self.largest += 1;
            carried.push((made[j], self.largest, info.outs[j]));
            new.push(self.rename(self.largest, wanted[j], info.outs[j]));
        }
        let unused: Vec<_> =
            target.args[1..].iter().copied().zip(info.params[1..].iter().copied()).collect();
        body.lines[later].dead = true;
        let mut leaving = Vec::new();
        for &exit in &region.exits {
            leaving
                .push((exit + 1, carried.iter().map(|c| self.drop(c.1, c.2)).collect::<Vec<_>>()));
        }
        let mut copies = Vec::new();
        let mut slots = Vec::new();
        for &(x, kept, t) in &carried {
            if local {
                let open = self.sheet.open(t);
                self.largest += 1;
                let slot = self.largest;
                slots.push((slot, t, open));
                let lib = self.declare("store_local", Some(t), &[open, t], &[t]);
                copies.push(self.line(lib, &[slot, x], &[x]));
            }
            let lib = self.declare("dup", Some(t), &[t], &[t, t]);
            copies.push(self.line(lib, &[x], &[x, kept]));
        }
        let mut edits = vec![(later + 1, new), (first + 1, copies)];
        edits.extend(leaving);
        if local {
            let start = Region::between(body, 0, first)?;
            for &exit in &start.exits {
                let drops = slots.iter().map(|s| self.drop(s.0, s.2)).collect();
                edits.push((exit + 1, drops));
            }
            let mut head: Vec<_> = slots
                .iter()
                .map(|&(slot, t, open)| {
                    let lib = self.declare("alloc_local", Some(t), &[], &[open]);
                    self.line(lib, &[], &[slot])
                })
                .collect();
            let end = body
                .lines
                .iter()
                .position(|l| self.info(l).is_some_and(|d| d.name == "finalize_locals"));
            if end.is_none() {
                let lib = self.declare("finalize_locals", None, &[], &[]);
                head.push(self.line(lib, &[], &[]));
            }
            // Before the row that fixes the locals, or at the start.
            edits.push((end.unwrap_or(0), head));
        }
        edits.sort_by_key(|e| std::cmp::Reverse(e.0));
        for (i, lines) in edits {
            body.lines.splice(i..i, lines);
        }
        let end = at(body, m.later)?;
        let mut todo = Vec::new();
        for (x, t) in unused {
            todo.push((end, x, t));
        }
        self.sweep(body, todo);
        Some(())
    }

    /// Remove the drop of `x` if that is all that happens to it after line `from`.
    fn forget(&self, body: &mut Body, from: usize, x: u64) -> bool {
        for line in body.lines[from + 1..].iter_mut().filter(|l| !l.dead) {
            if line.args.contains(&x) {
                let sole = self.info(line).is_some_and(|d| d.name == "drop");
                line.dead = sole;
                return sole;
            }
            if line.plain().is_none() {
                return false;
            }
        }
        false
    }

    /// Drop `x` of type `t` before line `end`, and remove the computations that only it needed.
    fn sweep(&mut self, body: &mut Body, mut todo: Vec<(usize, u64, u64)>) {
        while let Some((end, x, t)) = todo.pop() {
            let Some(at) = definition(body, end, x) else {
                let line = self.drop(x, t);
                body.lines.insert(end, line);
                for other in &mut todo {
                    other.0 += usize::from(other.0 >= end);
                }
                continue;
            };
            let line = body.lines[at].clone();
            let info = self.info(&line).cloned();
            let outs = line.plain().unwrap_or_default().to_vec();
            let Some(info) = info else { continue };
            let spare = |outs: &[u64]| outs.iter().find(|&&y| y != x).copied();
            let (new, freed) = if info.name == "dup" {
                let kept = spare(&outs).unwrap_or(x);
                (vec![self.rename(line.args[0], kept, info.params[0])], None)
            } else if moves(&info.name) || (pure(&info.name) && outs.len() == 1) {
                (vec![], Some(0))
            } else if info.name == "pedersen" {
                (vec![self.rename(line.args[0], outs[0], info.params[0])], Some(1))
            } else {
                let line = self.drop(x, t);
                body.lines.insert(end, line);
                for other in &mut todo {
                    other.0 += usize::from(other.0 >= end);
                }
                continue;
            };
            body.lines[at].dead = true;
            let grown = new.len();
            let next = at + 1;
            body.lines.splice(next..next, new);
            for other in &mut todo {
                other.0 += if other.0 > at { grown } else { 0 };
            }
            if let Some(from) = freed {
                let rest =
                    line.args[from..].iter().copied().zip(info.params[from..].iter().copied());
                todo.extend(rest.map(|(x, t)| (at, x, t)));
            }
        }
    }
}

/// The line that defines `x`, if only straight lines separate it from line `end`.
fn definition(body: &Body, end: usize, x: u64) -> Option<usize> {
    let targets: BTreeSet<_> =
        body.lines.iter().flat_map(|l| l.branches.iter().filter_map(|b| b.0)).collect();
    // Nothing may enter between the definition and the end.
    let mut entered = targets.contains(&body.lines.get(end)?.mark) && !body.lines[end].dead;
    for i in (0..end).rev() {
        if entered {
            return None;
        }
        let line = &body.lines[i];
        entered = targets.contains(&line.mark);
        if line.dead {
            continue;
        }
        if line.plain()?.contains(&x) {
            return Some(i);
        }
    }
    None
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

/// The lines on a path between two lines, and where paths leave.
struct Region {
    inside: Vec<usize>,
    /// Lines that start a path to elsewhere.
    exits: Vec<usize>,
    joins: bool,
}

impl Region {
    fn between(body: &Body, first: usize, last: usize) -> Option<Self> {
        let place: BTreeMap<_, _> =
            body.lines.iter().enumerate().map(|(i, l)| (l.mark, i)).collect();
        let next = |i: usize| -> Vec<usize> {
            let line = &body.lines[i];
            if line.dead {
                return vec![i + 1];
            }
            line.branches.iter().map(|b| b.0.map_or(i + 1, |m| place[&m])).collect()
        };
        let mut reaches = vec![false; last + 1];
        reaches[last] = true;
        for i in (first..last).rev() {
            reaches[i] = next(i).iter().any(|&j| j <= last && reaches[j]);
        }
        let mut entered = vec![0; last + 1];
        entered[first] = 1;
        let mut region = Self { inside: vec![], exits: vec![], joins: false };
        for i in first..last {
            if entered[i] == 0 || !reaches[i] {
                continue;
            }
            region.joins |= entered[i] > 1;
            region.inside.push(i);
            for j in next(i) {
                if j <= last && reaches[j] {
                    entered[j] += 1;
                } else {
                    region.exits.push(j);
                }
            }
        }
        region.joins |= entered[last] > 1;
        // A path that leaves has to start with its own line.
        let marks = region.exits.iter().collect::<BTreeSet<_>>();
        (reaches[first] && marks.len() == region.exits.len()).then_some(region)
    }

    /// Whether a temporary cell can get out of reach.
    fn unstable(&self, pass: &Pass<'_>, body: &Body) -> bool {
        self.joins
            || self.inside.iter().filter(|&&i| !body.lines[i].dead).any(|&i| {
                pass.info(&body.lines[i])
                    .is_none_or(|d| d.name == "function_call" || d.name.ends_with("_ap_tracking"))
            })
    }
}

fn setup<'a>(input: &Value, p: &'a SierraProgram) -> Result<Pass<'a>> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let registry = Registry::new(p).map_err(|e| anyhow!("{e}"))?;
    let spelled = |args: &[GenericArg]| format!("{args:?}");
    let info = p
        .libfuncs
        .iter()
        .filter_map(|d| {
            let sig = &registry.libfunc(d.id)?.sig;
            let first = sig.branches.first()?;
            Some((
                d.id.0,
                Info {
                    name: d.long.generic.clone(),
                    spelling: format!("{}{}", d.long.generic, spelled(&d.long.args)),
                    params: sig.params.iter().map(|t| t.0).collect(),
                    outs: first.vars.iter().map(|v| v.ty.0).collect(),
                },
            ))
        })
        .collect();
    let largest = Index::new(p)?.largest;
    Ok(Pass { p, sheet: Sheet::new(input)?, info, largest, marks: p.statements.len() })
}

/// All sites, the last one of each function first. A site can make others unnecessary.
fn rewrite(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let mut pass = setup(input, &p)?;
    let mut bodies = BTreeMap::new();
    let mut sites = Vec::new();
    for f in 0..p.functions.len() {
        let Some(mut body) = pass.body(f) else { continue };
        let mut declined = BTreeSet::new();
        let mut changed = false;
        loop {
            let found = pass.matches(&body);
            let Some(m) = found.into_iter().rfind(|m| {
                m.later < p.statements.len() && keep.allows(m.later) && !declined.contains(&m.later)
            }) else {
                break;
            };
            declined.insert(m.later);
            let old = body.lines.clone();
            if pass.reuse(&mut body, m).is_some() {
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
    let old = input["statements"].as_array().context("missing statements")?;
    let mut rows: Vec<Value> = Vec::with_capacity(old.len());
    let mut image: BTreeMap<usize, usize> = BTreeMap::new();
    let mut starts = Vec::new();
    for f in 0..p.functions.len() {
        starts.push(rows.len());
        let Some(body) = bodies.get(&f) else {
            for pc in extent(&p, f) {
                image.insert(pc, rows.len());
                rows.push(old[pc].clone());
            }
            continue;
        };
        for line in &body.lines {
            image.insert(line.mark, rows.len());
            if !line.dead {
                rows.push(emit(line));
            }
        }
    }
    for row in &mut rows {
        let Some(use_) = row.get_mut("Invocation") else { continue };
        let Some(branches) = use_["branches"].as_array_mut() else { continue };
        for b in branches {
            if let Some(q) = b["target"]["Statement"].as_u64() {
                let place = image.get(&usize::try_from(q)?).context("missing destination")?;
                b["target"] = json!({"Statement": place});
            }
        }
    }
    let mut doc = input.clone();
    pass.sheet.finish(&mut doc)?;
    doc["statements"] = Value::Array(rows);
    let mut moved = BTreeMap::new();
    for (i, f) in p.functions.iter().enumerate() {
        doc["funcs"][i]["entry_point"] = json!(starts[i]);
        if let Some(&price) = entries.get(&f.entry) {
            moved.insert(starts[i], price);
        }
    }
    ensure!(moved.len() == entries.len(), "an entry price without a function");
    Ok((doc, moved, cert))
}

fn emit(line: &Line) -> Value {
    let list = |vars: &[u64]| vars.iter().copied().map(id).collect::<Vec<_>>();
    let Some(lib) = line.lib else { return json!({"Return": list(&line.args)}) };
    let branches: Vec<_> = line
        .branches
        .iter()
        .map(|(to, outs)| {
            let target = to.map_or_else(|| json!("Fallthrough"), |m| json!({"Statement": m}));
            json!({"target": target, "results": list(outs)})
        })
        .collect();
    json!({"Invocation": {"libfunc_id": id(lib), "args": list(&line.args), "branches": branches}})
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
