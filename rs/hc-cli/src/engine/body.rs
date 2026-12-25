//! The body of a Sierra function as an editable list of lines.
//!
//! `reuse` and the pattern rules (`pattern`) share it. A line keeps its mark when others are added
//! or removed, values are numbered so that equal computations are found, and a value can be carried
//! from one line to a later one. Nothing here is trusted: the improvement checker compares the
//! programs.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::registry::Registry;
use hc_sierra::{BranchTarget, GenericArg, SierraProgram, Statement};
use serde_json::{Value, json};

use super::emit::{Sheet, id, ty};
use super::inline::{Costs, Index, extent};

#[derive(Clone)]
pub(super) struct Info {
    pub(super) name: String,
    /// The declaration, but for its number.
    pub(super) spelling: String,
    pub(super) args: Vec<GenericArg>,
    pub(super) params: Vec<u64>,
    /// The results of each branch.
    pub(super) outs: Vec<Vec<u64>>,
}

/// A statement. Targets are the marks of other lines. A dead line still marks its place.
#[derive(Clone)]
pub(super) struct Line {
    pub(super) mark: usize,
    pub(super) dead: bool,
    pub(super) lib: Option<u64>,
    pub(super) args: Vec<u64>,
    /// No target means the next line.
    pub(super) branches: Vec<(Option<usize>, Vec<u64>)>,
}

impl Line {
    /// The results of a line that only goes on.
    pub(super) fn plain(&self) -> Option<&[u64]> {
        match self.branches.as_slice() {
            [(None, outs)] => Some(outs),
            _ => None,
        }
    }
}

/// Values by number. Equal computations get equal numbers.
#[derive(Default)]
pub(super) struct Values {
    known: BTreeMap<(String, Vec<u32>), u32>,
    pub(super) parts: BTreeMap<u32, Vec<u32>>,
    /// Give each computation a number of its own.
    pub(super) apart: bool,
    next: u32,
}

impl Values {
    pub(super) fn fresh(&mut self) -> u32 {
        self.next += 1;
        self.next
    }

    pub(super) fn of(&mut self, what: String, args: &[u32]) -> u32 {
        if self.apart {
            return self.fresh();
        }
        if let Some(&n) = self.known.get(&(what.clone(), args.to_vec())) {
            return n;
        }
        let n = self.fresh();
        self.known.insert((what, args.to_vec()), n);
        n
    }
}

/// The lines of a function, from its entry.
pub(super) struct Body {
    pub(super) lines: Vec<Line>,
    pub(super) params: Vec<u64>,
}

impl Body {
    pub(super) fn at(&self, mark: usize) -> Option<usize> {
        self.lines.iter().position(|l| l.mark == mark)
    }

    /// The place of each line by its mark.
    pub(super) fn places(&self) -> BTreeMap<usize, usize> {
        self.lines.iter().enumerate().map(|(i, l)| (l.mark, i)).collect()
    }

    /// Mark the lines that no path reaches as dead.
    pub(super) fn prune(&mut self) {
        let place = self.places();
        let mut reached = vec![false; self.lines.len()];
        for i in 0..self.lines.len() {
            if i > 0 && !reached[i] {
                continue;
            }
            reached[i] = true;
            let next: Vec<_> = successors(self, &place, i);
            for j in next {
                if let Some(r) = reached.get_mut(j) {
                    *r = true;
                }
            }
        }
        for (line, reached) in self.lines.iter_mut().zip(reached) {
            line.dead |= !reached;
        }
    }
}

fn successors(body: &Body, place: &BTreeMap<usize, usize>, i: usize) -> Vec<usize> {
    let line = &body.lines[i];
    if line.dead {
        return vec![i + 1];
    }
    line.branches.iter().map(|b| b.0.map_or(i + 1, |m| place[&m])).collect()
}

/// A value to carry: the line that has it, whether it is there before or after that line, and on
/// which branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum From {
    /// An operand of the line.
    Before(usize),
    /// A result of the line on this branch.
    After(usize, usize),
}

pub(super) struct Pass<'a> {
    pub(super) p: &'a SierraProgram,
    pub(super) sheet: Sheet,
    pub(super) info: BTreeMap<u64, Info>,
    pub(super) largest: u64,
    marks: usize,
}

impl Pass<'_> {
    pub(super) fn info(&self, line: &Line) -> Option<&Info> {
        self.info.get(&line.lib?)
    }

    pub(super) fn declare(
        &mut self,
        name: &str,
        t: Option<u64>,
        params: &[u64],
        outs: &[u64],
    ) -> u64 {
        let args: Vec<_> = t.map(ty).into_iter().collect();
        let lib = self.sheet.lib(name, &args);
        self.info.entry(lib).or_insert_with(|| Info {
            name: name.into(),
            spelling: format!("{name}{t:?}"),
            args: t.map(|t| GenericArg::Type(hc_sierra::TypeId(t))).into_iter().collect(),
            params: params.to_vec(),
            outs: vec![outs.to_vec()],
        });
        lib
    }

    pub(super) fn line(&mut self, lib: u64, args: &[u64], outs: &[u64]) -> Line {
        self.marks += 1;
        Line {
            mark: self.marks,
            dead: false,
            lib: Some(lib),
            args: args.to_vec(),
            branches: vec![(None, outs.to_vec())],
        }
    }

    pub(super) fn drop(&mut self, x: u64, t: u64) -> Line {
        let lib = self.declare("drop", Some(t), &[t], &[]);
        self.line(lib, &[x], &[])
    }

    pub(super) fn rename(&mut self, x: u64, y: u64, t: u64) -> Line {
        let lib = self.declare("rename", Some(t), &[t], &[t]);
        self.line(lib, &[x], &[y])
    }

    /// A number for a new variable.
    pub(super) fn variable(&mut self) -> u64 {
        self.largest += 1;
        self.largest
    }

    /// The lines of a function without loops. Sierra loops are recursive functions, so that is
    /// nearly all of them.
    pub(super) fn body(&self, f: usize) -> Option<Body> {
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
        let params = self.p.functions[f].params.iter().map(|(v, _)| v.0).collect();
        forward.then_some(Body { lines, params })
    }

    /// Keep copies of `wanted` from one place until line `later`, and return their variables. Only
    /// a path to `later` keeps them. They go through a temporary cell, or through a local one if
    /// the stack moves by an unknown amount in between or `local` says so.
    pub(super) fn carry(
        &mut self,
        body: &mut Body,
        from: From,
        later: usize,
        wanted: &[(u64, u64)],
        local: bool,
    ) -> Option<Vec<u64>> {
        let (From::Before(mark) | From::After(mark, _)) = from;
        let (line, later) = (body.at(mark)?, body.at(later)?);
        let start = match from {
            From::Before(_) => line,
            From::After(_, branch) => match body.lines[line].branches.get(branch)?.0 {
                None => line + 1,
                Some(mark) => body.at(mark)?,
            },
        };
        let region = Region::between(body, start, later)?;
        let local = local || region.unstable(self, body);
        // A branch begins with `branch_align`.
        let aligned = matches!(from, From::After(..))
            && self.info(&body.lines[start]).is_some_and(|d| d.name == "branch_align");
        let first = start + usize::from(aligned);
        if first > later {
            return None;
        }
        let carried: Vec<_> = wanted.iter().map(|&(x, t)| (x, self.variable(), t)).collect();
        let mut edits = Vec::new();
        for &exit in &region.exits {
            let drops = carried.iter().map(|c| self.drop(c.1, c.2)).collect::<Vec<_>>();
            edits.push((exit + 1, drops));
        }
        let mut copies = Vec::new();
        let mut slots = Vec::new();
        for &(x, kept, t) in &carried {
            if local {
                let open = self.sheet.open(t);
                let slot = self.variable();
                slots.push((slot, t, open));
                let lib = self.declare("store_local", Some(t), &[open, t], &[t]);
                copies.push(self.line(lib, &[slot, x], &[x]));
            }
            let lib = self.declare("dup", Some(t), &[t], &[t, t]);
            copies.push(self.line(lib, &[x], &[x, kept]));
        }
        if let (From::Before(old), Some(new)) = (from, copies.first().map(|l| l.mark)) {
            // Other lines that go to this one have to run the copies too.
            let edges = body.lines.iter_mut().flat_map(|l| &mut l.branches);
            for edge in edges.filter(|b| b.0 == Some(old)) {
                edge.0 = Some(new);
            }
        }
        edits.push((first, copies));
        if local {
            for &exit in &Region::between(body, 0, start)?.exits {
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
        Some(carried.iter().map(|c| c.1).collect())
    }

    /// Remove the drop of `x` if that is all that happens to it from line `from` on.
    pub(super) fn forget(&self, body: &mut Body, from: usize, x: u64) -> bool {
        for line in body.lines[from..].iter_mut().filter(|l| !l.dead) {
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

    /// Drop `x` of type `t` at line `end`. A dead line marks where other paths enter, and they have
    /// to run the drop too.
    fn discard(
        &mut self,
        body: &mut Body,
        todo: &mut [(usize, u64, u64)],
        (end, x, t): (usize, u64, u64),
    ) {
        let line = self.drop(x, t);
        let at = end + usize::from(body.lines.get(end).is_some_and(|l| l.dead));
        body.lines.insert(at, line);
        for other in todo {
            other.0 += usize::from(other.0 >= at);
        }
    }

    /// Drop `x` of type `t` before line `end`, and remove the computations that only it needed.
    pub(super) fn sweep(&mut self, body: &mut Body, mut todo: Vec<(usize, u64, u64)>) {
        while let Some((end, x, t)) = todo.pop() {
            let Some(at) = definition(body, end, x) else {
                self.discard(body, &mut todo, (end, x, t));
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
                self.discard(body, &mut todo, (end, x, t));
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

/// The result is the operand.
pub(super) fn moves(name: &str) -> bool {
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

/// Other operations without an effect, with one result for each list of operands.
pub(super) fn pure(name: &str) -> bool {
    matches!(
        name,
        "bool_and_impl"
            | "bool_not_impl"
            | "bool_or_impl"
            | "bool_to_felt252"
            | "bool_xor_impl"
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

/// The lines on a path between two lines, and where paths leave.
pub(super) struct Region {
    inside: Vec<usize>,
    /// Lines that start a path to elsewhere.
    exits: Vec<usize>,
    joins: bool,
}

impl Region {
    pub(super) fn between(body: &Body, first: usize, last: usize) -> Option<Self> {
        let place = body.places();
        let next = |i: usize| successors(body, &place, i);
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

pub(super) fn setup<'a>(input: &Value, p: &'a SierraProgram) -> Result<Pass<'a>> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let registry = Registry::new(p).map_err(|e| anyhow!("{e}"))?;
    let spelled = |args: &[GenericArg]| format!("{args:?}");
    let info = p
        .libfuncs
        .iter()
        .filter_map(|d| {
            let sig = &registry.libfunc(d.id)?.sig;
            Some((
                d.id.0,
                Info {
                    name: d.long.generic.clone(),
                    spelling: format!("{}{}", d.long.generic, spelled(&d.long.args)),
                    args: d.long.args.clone(),
                    params: sig.params.iter().map(|t| t.0).collect(),
                    outs: sig
                        .branches
                        .iter()
                        .map(|b| b.vars.iter().map(|v| v.ty.0).collect())
                        .collect(),
                },
            ))
        })
        .collect();
    let largest = Index::new(p)?.largest;
    Ok(Pass { p, sheet: Sheet::new(input)?, info, largest, marks: p.statements.len() })
}

/// The program with these functions replaced.
pub(super) fn finish(
    pass: Pass<'_>,
    input: &Value,
    entries: &Costs,
    bodies: &BTreeMap<usize, Body>,
) -> Result<(Value, Costs)> {
    let p = pass.p;
    let old = input["statements"].as_array().context("missing statements")?;
    let mut rows: Vec<Value> = Vec::with_capacity(old.len());
    let mut image: BTreeMap<usize, usize> = BTreeMap::new();
    let mut starts = Vec::new();
    for f in 0..p.functions.len() {
        starts.push(rows.len());
        let Some(body) = bodies.get(&f) else {
            for pc in extent(p, f) {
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
    Ok((doc, moved))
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
