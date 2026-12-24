//! Fewer stack moves where paths join.
//!
//! Sierra needs a value in the same cell on each way into a join, so stock Cairo pushes all of them
//! again on each way, and all but one jump. This pass gives each way its own copy of the short code
//! after the join, up to the next join or the return. The copy takes the values from where they
//! are, so most of the pushes go away, and the jump with them. The code gets longer: a site stays
//! only if its estimated saving is worth its new rows.
//!
//! The compiler decides which pushes a copy still needs. The pass removes all of them, and puts
//! back those behind each complaint.
//!
//! Nothing here is trusted, and there is no structural certificate. The improvement checker pairs
//! each copy with the original rows.

use std::collections::{BTreeMap, BTreeSet};
use std::iter::once;

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_compile::CompileError;
use hc_compile::registry::Registry;
use hc_sierra::{
    BranchInfo, BranchTarget, GenericArg, Invocation, LibfuncDeclaration, LibfuncId, LongId,
    SierraProgram, Statement, TypeId, VarId,
};
use serde_json::{Value, json};

use super::emit::{Sheet, id, ty};
use super::front::Loops;
use super::inline::{Costs, Index, Product, extent};
use super::keep::Keep;
use super::refund;

/// The longest code after a join that is copied, in rows.
const REACH: usize = 64;
/// The most new rows for one join.
const GROWTH: usize = 96;
/// The least estimated saving for each new row. One push saves 100 gas.
const YIELD: f64 = 8.0;
/// A bound on the answers of the compiler. Each removes at least one candidate.
const TRIALS: usize = 4000;

/// A program, the prices of its entry points, and the function and line that each row is from.
type Assembled = (SierraProgram, Costs, Vec<(usize, usize)>);

/// Operations that pass the reference of an operand on.
fn aliases(name: &str) -> bool {
    matches!(
        name,
        "dup"
            | "enum_init"
            | "rename"
            | "snapshot_take"
            | "struct_construct"
            | "struct_deconstruct"
            | "struct_snapshot_deconstruct"
            | "unwrap_non_zero"
            | "upcast"
    ) || name.ends_with("_to_felt252")
}

#[derive(Clone)]
struct Line {
    mark: usize,
    /// The old row.
    row: usize,
    dead: bool,
    /// Nothing for a return.
    lib: Option<LibfuncId>,
    args: Vec<VarId>,
    /// No target means the next line.
    branches: Vec<(Option<usize>, Vec<VarId>)>,
    /// The copy that this line belongs to.
    owner: Option<Way>,
}

/// A way into a join: the join and the last line before it.
type Way = (usize, usize);

/// What was decided so far.
#[derive(Default)]
struct Plan {
    /// Joins that stay.
    declined: BTreeSet<usize>,
    /// Pushes that a copy needs.
    needed: BTreeMap<Way, BTreeSet<usize>>,
    /// The mark of each copied line, so that a line keeps its mark when others change.
    marks: BTreeMap<(Way, usize), usize>,
    next: usize,
}

impl Plan {
    fn mark(&mut self, way: Way, line: usize) -> usize {
        *self.marks.entry((way, line)).or_insert_with(|| {
            self.next += 1;
            self.next
        })
    }
}

/// The pushes before a join on one way: all of them, and the ones that are gone.
#[derive(Default, Clone)]
struct Pushes {
    all: Vec<usize>,
    gone: BTreeSet<usize>,
    /// Cells that are no longer written, and the jump.
    steps: usize,
}

struct Body {
    lines: Vec<Line>,
    ways: BTreeMap<Way, Pushes>,
    /// New rows for each join.
    grown: BTreeMap<usize, usize>,
}

struct Pass<'a> {
    p: &'a SierraProgram,
    index: Index<'a>,
    registry: Registry,
    jump: LibfuncId,
    /// Declarations that change the name of a value, by type. Those from `fresh` on are new.
    renames: BTreeMap<TypeId, LibfuncId>,
    fresh: u64,
    share: Vec<f64>,
    joins: BTreeSet<usize>,
}

fn next(lines: &[Line], at: usize) -> usize {
    (at + 1..lines.len()).find(|&i| !lines[i].dead).unwrap_or(lines.len())
}

fn places(lines: &[Line]) -> BTreeMap<usize, usize> {
    // A dead line still marks its place.
    let mut out = BTreeMap::new();
    let mut at = lines.len();
    for (i, l) in lines.iter().enumerate().rev() {
        at = if l.dead { at } else { i };
        out.insert(l.mark, at);
    }
    out
}

impl<'a> Pass<'a> {
    fn new(
        p: &'a SierraProgram,
        entries: &Costs,
        loops: &Loops,
        keep: &Keep,
    ) -> Result<Option<Self>> {
        let index = Index::new(p)?;
        let find = |name: &str| p.libfuncs.iter().find(|d| d.long.generic == name);
        let Some(jump) = find("jump").map(|d| d.id) else { return Ok(None) };
        let mut incoming = vec![0_u32; p.statements.len() + 1];
        for (row, stmt) in p.statements.iter().enumerate() {
            let Statement::Invoke(inv) = stmt else { continue };
            for b in &inv.branches {
                incoming[hc_sierra::next_statement(row, b.target)] += 1;
            }
        }
        let joins = (0..p.statements.len()).filter(|&r| incoming[r] > 1 && keep.allows(r));
        let mut renames = BTreeMap::new();
        let mut fresh = p.libfuncs.iter().map(|d| d.id.0).max().unwrap_or(0) + 1;
        let first = fresh;
        for name in ["rename", "store_temp"] {
            for d in p.libfuncs.iter().filter(|d| d.long.generic == name) {
                let [GenericArg::Type(t)] = d.long.args.as_slice() else { bail!("bad {name}") };
                renames.entry(*t).or_insert_with(|| {
                    if name == "rename" {
                        return d.id;
                    }
                    fresh += 1;
                    LibfuncId(fresh - 1)
                });
            }
        }
        Ok(Some(Self {
            p,
            registry: Registry::new(p).map_err(|e| anyhow!("{e}"))?,
            jump,
            renames,
            fresh: first,
            share: refund::frequencies(p, entries, loops)?,
            joins: joins.collect(),
            index,
        }))
    }

    fn name(&self, lib: LibfuncId) -> &str {
        self.index.declarations.get(&lib).map_or("rename", |d| d.generic.as_str())
    }

    fn pushed(&self, line: &Line) -> Option<TypeId> {
        let d = self.index.declarations.get(&line.lib?)?;
        match d.args.as_slice() {
            [GenericArg::Type(t)] if d.generic == "store_temp" => Some(*t),
            _ => None,
        }
    }

    fn lines(&self, f: usize) -> Vec<Line> {
        extent(self.p, f)
            .map(|row| {
                let (lib, args, branches) = match &self.p.statements[row] {
                    Statement::Return(args) => (None, args.clone(), vec![]),
                    Statement::Invoke(inv) => {
                        let to = |b: &BranchInfo| match b.target {
                            BranchTarget::Fallthrough => None,
                            BranchTarget::Statement(q) => Some(q),
                        };
                        let out = inv.branches.iter().map(|b| (to(b), b.results.clone()));
                        (Some(inv.libfunc), inv.args.clone(), out.collect())
                    }
                };
                Line { mark: row, row, dead: false, lib, args, branches, owner: None }
            })
            .collect()
    }

    /// The function with all sites that the plan allows.
    fn body(&self, f: usize, plan: &mut Plan) -> Body {
        let lines = self.lines(f);
        let mut body = Body { lines, ways: BTreeMap::new(), grown: BTreeMap::new() };
        for &join in self.joins.range(extent(self.p, f)) {
            if !plan.declined.contains(&join) && self.split(&mut body, join, plan).is_none() {
                plan.declined.insert(join);
            }
        }
        body
    }

    /// The lines from a join up to the next ones.
    fn after(lines: &[Line], start: usize) -> Option<BTreeSet<usize>> {
        let place = places(lines);
        let mut entered = vec![0_u32; lines.len()];
        let follow = |i: usize| {
            let place = &place;
            lines[i]
                .branches
                .iter()
                .map(move |b| b.0.map_or_else(|| next(lines, i), |mark| place[&mark]))
        };
        for i in (0..lines.len()).filter(|&i| !lines[i].dead) {
            for j in follow(i) {
                *entered.get_mut(j)? += 1;
            }
        }
        let mut out = BTreeSet::new();
        let mut todo = vec![start];
        while let Some(i) = todo.pop() {
            if (i != start && entered[i] > 1) || !out.insert(i) {
                continue;
            }
            if out.len() > REACH {
                return None;
            }
            todo.extend(follow(i));
        }
        Some(out)
    }

    /// Give each way into `join` its own copy of the code after it.
    fn split(&self, body: &mut Body, join: usize, plan: &mut Plan) -> Option<()> {
        let lines = &body.lines;
        let place = places(lines);
        let start = place[&join];
        let region = Self::after(lines, start)?;
        let mut jumps = Vec::new();
        let mut above = None;
        for (i, line) in lines.iter().enumerate().filter(|(_, l)| !l.dead) {
            let to = |b: &(Option<usize>, _)| b.0.map_or_else(|| next(lines, i), |m| place[&m]);
            if !line.branches.iter().any(|b| to(b) == start) {
                continue;
            }
            let [(target, _)] = line.branches.as_slice() else { return None };
            if i >= start {
                return None;
            }
            match target {
                None => above = Some(i),
                Some(_) if line.lib == Some(self.jump) => jumps.push(i),
                Some(_) => return None,
            }
        }
        let ways = jumps.len() + usize::from(above.is_some());
        let grown = (ways.checked_sub(1)?) * region.len();
        if ways < 2 || grown > GROWTH {
            return None;
        }
        body.grown.insert(join, grown);
        // Without a line above, the code after the join is only reached by jumps.
        for i in jumps.iter().copied().chain(above) {
            let way = (join, body.lines[i].mark);
            let pushes = self.unpush(body, i, way, plan);
            body.ways.insert(way, pushes);
        }
        let mut copies = Vec::new();
        for &i in &jumps {
            copies.push((i, self.copy(&body.lines, &region, (join, body.lines[i].mark), plan)));
        }
        for &i in &region {
            match above {
                Some(from) => body.lines[i].owner = Some((join, body.lines[from].mark)),
                None => body.lines[i].dead = true,
            }
        }
        for (i, copy) in copies.into_iter().rev() {
            body.lines[i].dead = true;
            let jump = body.lines[i].clone();
            body.lines.splice(i..=i, once(jump).chain(copy));
        }
        Some(())
    }

    fn copy(
        &self,
        lines: &[Line],
        region: &BTreeSet<usize>,
        way: Way,
        plan: &mut Plan,
    ) -> Vec<Line> {
        let place = places(lines);
        let mut out = Vec::new();
        for &i in region {
            let mut line = lines[i].clone();
            line.mark = plan.mark(way, line.mark);
            line.owner = Some(way);
            let mut leaves = None;
            for (target, _) in &mut line.branches {
                match target {
                    Some(mark) if region.contains(&place[mark]) => {
                        *mark = plan.mark(way, lines[place[mark]].mark);
                    }
                    Some(_) => {}
                    None => {
                        let to = next(lines, i);
                        if !region.contains(&to) {
                            leaves = Some(lines[to].mark);
                        }
                    }
                }
            }
            let row = line.row;
            out.push(line);
            if let Some(to) = leaves {
                // Marks of lines are unique, and no line has this one.
                let mark = plan.mark(way, usize::MAX - row);
                let branches = vec![(Some(to), vec![])];
                let (lib, args) = (Some(self.jump), vec![]);
                out.push(Line { mark, row, dead: false, lib, args, branches, owner: Some(way) });
            }
        }
        out
    }

    /// Remove the pushes before the last line `at` of a way.
    fn unpush(&self, body: &mut Body, at: usize, way: Way, plan: &Plan) -> Pushes {
        let targets: BTreeSet<_> = body
            .lines
            .iter()
            .filter(|l| !l.dead)
            .flat_map(|l| l.branches.iter().filter_map(|b| b.0))
            .collect();
        let jumps = body.lines[at].lib == Some(self.jump);
        let mut out = Pushes { steps: usize::from(jumps), ..Pushes::default() };
        let needed = plan.needed.get(&way);
        for i in (0..=at).rev() {
            // Code above a join is shared with other ways.
            if i < at && targets.contains(&body.lines[i + 1].mark) {
                break;
            }
            let line = &body.lines[i];
            if line.dead || (jumps && i == at) {
                continue;
            }
            let Some(lib) = line.lib else { break };
            if let Some(t) = self.pushed(line) {
                let mark = line.mark;
                out.all.push(mark);
                if needed.is_none_or(|n| !n.contains(&mark)) {
                    out.steps += self.registry.type_size(t).unwrap_or(0);
                    out.gone.insert(mark);
                    let line = &mut body.lines[i];
                    if line.args == line.branches[0].1 {
                        line.dead = true;
                    } else {
                        line.lib = self.renames.get(&t).copied();
                    }
                }
            } else if !matches!(self.name(lib), "dup" | "drop" | "rename") {
                break;
            }
        }
        out
    }

    /// The program with these functions, the prices of its entry points, and where each row is from.
    fn assemble(&self, bodies: &BTreeMap<usize, Body>, entries: &Costs) -> Result<Assembled> {
        let mut p = self.p.clone();
        p.statements.clear();
        let mut added: Vec<_> = self.renames.iter().filter(|r| r.1.0 >= self.fresh).collect();
        added.sort_by_key(|r| r.1);
        p.libfuncs.extend(added.into_iter().map(|(t, id)| LibfuncDeclaration {
            id: *id,
            long: LongId { generic: "rename".into(), args: vec![GenericArg::Type(*t)] },
        }));
        let mut prices = Costs::new();
        let mut from = Vec::new();
        for f in 0..self.p.functions.len() {
            let start = p.statements.len();
            p.functions[f].entry = start;
            if let Some(&price) = entries.get(&self.p.functions[f].entry) {
                prices.insert(start, price);
            }
            let Some(body) = bodies.get(&f) else {
                let old = extent(self.p, f);
                for row in old.clone() {
                    let mut stmt = self.p.statements[row].clone();
                    if let Statement::Invoke(inv) = &mut stmt {
                        for b in &mut inv.branches {
                            if let BranchTarget::Statement(q) = &mut b.target {
                                *q = *q - old.start + start;
                            }
                        }
                    }
                    p.statements.push(stmt);
                    from.push((f, usize::MAX));
                }
                continue;
            };
            let mut image = BTreeMap::new();
            let mut count = start;
            for l in &body.lines {
                image.insert(l.mark, count);
                count += usize::from(!l.dead);
            }
            for (i, l) in body.lines.iter().enumerate().filter(|(_, l)| !l.dead) {
                let Some(libfunc) = l.lib else {
                    p.statements.push(Statement::Return(l.args.clone()));
                    from.push((f, i));
                    continue;
                };
                let branches = l
                    .branches
                    .iter()
                    .map(|(to, results)| {
                        let target = match to {
                            None => BranchTarget::Fallthrough,
                            Some(mark) => BranchTarget::Statement(
                                *image.get(mark).context("missing destination")?,
                            ),
                        };
                        Ok(BranchInfo { target, results: results.clone() })
                    })
                    .collect::<Result<_>>()?;
                p.statements.push(Statement::Invoke(Invocation {
                    libfunc,
                    args: l.args.clone(),
                    branches,
                }));
                from.push((f, i));
            }
        }
        ensure!(prices.len() == entries.len(), "an entry price without a function");
        Ok((p, prices, from))
    }

    /// Put back what the compiler asks for at line `at`, or give up the join.
    fn repair(&self, body: &Body, at: usize, plan: &mut Plan) -> Result<()> {
        let line = &body.lines[at];
        let Some(way) = line.owner else {
            // The complaint is about a line after the copies.
            let last = body.grown.keys().copied().rfind(|&j| j <= line.row);
            let join = last.or_else(|| body.grown.keys().next().copied());
            plan.declined.insert(join.context("the original program does not compile")?);
            return Ok(());
        };
        let pushes = &body.ways[&way];
        let mut origin: BTreeMap<VarId, BTreeSet<usize>> = BTreeMap::new();
        for l in body.lines.iter().filter(|l| pushes.gone.contains(&l.mark)) {
            for x in &l.branches[0].1 {
                origin.entry(*x).or_default().insert(l.mark);
            }
        }
        for l in body.lines[..at].iter().filter(|l| !l.dead && l.owner == Some(way)) {
            let Some(lib) = l.lib else { continue };
            let from: BTreeSet<usize> =
                l.args.iter().filter_map(|x| origin.remove(x)).flatten().collect();
            if aliases(self.name(lib)) && !from.is_empty() {
                for x in l.branches.iter().flat_map(|b| &b.1) {
                    origin.insert(*x, from.clone());
                }
            }
        }
        let mut wanted: BTreeSet<usize> =
            line.args.iter().filter_map(|x| origin.get(x)).flatten().copied().collect();
        if wanted.is_empty() {
            wanted.clone_from(&pushes.gone);
        }
        if wanted.is_empty() {
            plan.declined.insert(way.0);
        } else {
            plan.needed.entry(way).or_default().extend(wanted);
        }
        Ok(())
    }

    /// Estimated saving of a join for each of its new rows.
    fn worth(&self, body: &Body, join: usize) -> f64 {
        let ways: Vec<_> = body.ways.iter().filter(|(way, _)| way.0 == join).collect();
        let gain = |p: &Pushes| f64::from(u32::try_from(p.steps).unwrap_or(0)) * 100.0;
        let total: f64 = ways.iter().map(|(_, p)| gain(p)).sum();
        // The ways share the runs of the join.
        #[expect(clippy::cast_precision_loss, reason = "small counts")]
        let (ways, grown) = (ways.len() as f64, body.grown[&join] as f64);
        self.share[join] * total / ways / grown
    }

    fn run(&self, input: &Value, entries: &Costs) -> Result<Product> {
        let mut plan = Plan { next: self.p.statements.len(), ..Plan::default() };
        let busy: Vec<usize> = (0..self.p.functions.len())
            .filter(|&f| self.joins.range(extent(self.p, f)).next().is_some())
            .collect();
        let mut bodies: BTreeMap<_, _> =
            busy.iter().map(|&f| (f, self.body(f, &mut plan))).collect();
        for _ in 0..TRIALS {
            let (p, prices, from) = self.assemble(&bodies, entries)?;
            let redo: BTreeSet<usize> = match hc_compile::compile_with_entry_costs(&p, &prices) {
                Err(CompileError::Statement(row, _)) => {
                    let (f, at) = from[row];
                    self.repair(bodies.get(&f).context("an unchanged function")?, at, &mut plan)?;
                    [f].into()
                }
                Err(e) => return Err(e.into()),
                Ok(_) => {
                    let mut poor = BTreeSet::new();
                    for (&f, body) in &bodies {
                        for &join in body.grown.keys() {
                            if self.worth(body, join) < YIELD {
                                plan.declined.insert(join);
                                poor.insert(f);
                            }
                        }
                    }
                    if poor.is_empty() {
                        return self.publish(input, &bodies, &p, &prices);
                    }
                    poor
                }
            };
            for f in redo {
                bodies.insert(f, self.body(f, &mut plan));
            }
        }
        bail!("the compiler refuses the copies")
    }

    fn publish(
        &self,
        input: &Value,
        bodies: &BTreeMap<usize, Body>,
        p: &SierraProgram,
        prices: &Costs,
    ) -> Result<Product> {
        let mut sites = Vec::new();
        for body in bodies.values() {
            for (join, rows) in &body.grown {
                let steps: Vec<_> =
                    body.ways.iter().filter(|w| w.0.0 == *join).map(|w| w.1.steps).collect();
                sites.push(json!({"first": join, "rows": rows, "steps": steps}));
            }
        }
        let cert = json!({"format": "hc-joins/v1", "sites": sites});
        let mut doc = input.clone();
        if cert["sites"].as_array().is_some_and(Vec::is_empty) {
            return Ok((doc, prices.clone(), cert));
        }
        let mut sheet = Sheet::new(input)?;
        let mut libs = BTreeMap::new();
        for stmt in &p.statements {
            if let Statement::Invoke(inv) = stmt
                && inv.libfunc.0 >= self.fresh
                && !libs.contains_key(&inv.libfunc)
            {
                let (t, _) =
                    self.renames.iter().find(|r| *r.1 == inv.libfunc).context("unknown name")?;
                libs.insert(inv.libfunc, sheet.lib("rename", &[ty(t.0)]));
            }
        }
        let list = |vars: &[VarId]| vars.iter().map(|v| id(v.0)).collect::<Vec<_>>();
        let rows = p.statements.iter().map(|stmt| match stmt {
            Statement::Return(args) => json!({"Return": list(args)}),
            Statement::Invoke(inv) => {
                let lib = libs.get(&inv.libfunc).copied().unwrap_or(inv.libfunc.0);
                let branches: Vec<_> = inv
                    .branches
                    .iter()
                    .map(|b| {
                        let target = match b.target {
                            BranchTarget::Fallthrough => json!("Fallthrough"),
                            BranchTarget::Statement(q) => json!({"Statement": q}),
                        };
                        json!({"target": target, "results": list(&b.results)})
                    })
                    .collect();
                json!({"Invocation":
                    {"libfunc_id": id(lib), "args": list(&inv.args), "branches": branches}})
            }
        });
        doc["statements"] = rows.collect();
        sheet.finish(&mut doc)?;
        for (i, f) in p.functions.iter().enumerate() {
            doc["funcs"][i]["entry_point"] = json!(f.entry);
        }
        Ok((doc, prices.clone(), cert))
    }
}

/// All sites that pay, or the ones in `keep`.
pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ranked(input, entries, &Loops::new(), keep)
}

/// The same, with limits for recursive functions to estimate what pays.
pub(super) fn ranked(
    input: &Value,
    entries: &Costs,
    loops: &Loops,
    keep: &Keep,
) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let none = || (input.clone(), entries.clone(), json!({"format": "hc-joins/v1", "sites": []}));
    let Some(pass) = Pass::new(&p, entries, loops, keep)? else { return Ok(none()) };
    pass.run(input, entries)
}
