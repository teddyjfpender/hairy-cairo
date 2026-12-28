//! Single-use, multi-return helper inlining for repriced Sierra.
//!
//! Keep all original declarations, functions and their order. Clone only
//! forward control flow with checked joins. A return now materializes the
//! caller's result variables and continues just past the cloned body.
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use anyhow::{Context, Result, ensure};
use hc_sierra::{BranchTarget, Function, GenericArg, SierraProgram, Statement, TypeId, VarId};
use serde_json::{Value, json};

use super::inline::{Costs, Index, Names, Product, extent, fallthrough, movable, rename, valid};
use super::keep::Keep;

const MAX_ROWS: usize = 320;
const MAX_SITES: usize = 32;
const MAX_GROWTH: usize = 4096;
type Vars = BTreeSet<VarId>;

/// Use the earliest declared instance. Never introduce a new libfunc or
/// change the numerical ID or debug name of the original declaration.
struct Constructors<'a> {
    jump: &'a Value,
    enable: Option<&'a Value>,
    disable: Option<&'a Value>,
    stores: BTreeMap<TypeId, &'a Value>,
}

impl<'a> Constructors<'a> {
    fn find(input: &'a Value, p: &SierraProgram) -> Option<Self> {
        let mut jump = None;
        let (mut enable, mut disable) = (None, None);
        let mut stores = BTreeMap::new();
        for (i, decl) in p.libfuncs.iter().enumerate() {
            let id = &input["libfunc_declarations"][i]["id"];
            match (decl.long.generic.as_str(), decl.long.args.as_slice()) {
                ("enable_ap_tracking", []) => {
                    enable.get_or_insert(id);
                }
                ("disable_ap_tracking", []) => {
                    disable.get_or_insert(id);
                }
                ("jump", []) => {
                    jump.get_or_insert(id);
                }
                ("store_temp", [GenericArg::Type(t)]) => {
                    stores.entry(*t).or_insert(id);
                }
                _ => {}
            }
        }
        Some(Self { jump: jump?, stores, enable, disable })
    }
}

/// Forward edges let us check liveness in one pass. Each branch consumes
/// its inputs exactly once and every path into a join must agree.
fn locals(p: &SierraProgram, index: &Index<'_>, callee: usize) -> Option<Vars> {
    let f = &p.functions[callee];
    let range = extent(p, callee);
    if range.len() > MAX_ROWS || !matches!(p.statements[range.end - 1], Statement::Return(_)) {
        return None;
    }
    let mut vars: Vars = f.params.iter().map(|&(v, _)| v).collect();
    if vars.len() != f.params.len() {
        return None;
    }
    let mut at = vec![None; range.len()];
    at[0] = Some(vars.clone());
    let mut exits = 0;
    for pc in range.clone() {
        let mut live = at[pc - range.start].take()?;
        match &p.statements[pc] {
            Statement::Return(values) => {
                if values.len() != f.ret_types.len()
                    || !values.iter().all(|v| live.remove(v))
                    || !live.is_empty()
                {
                    return None;
                }
                exits += 1;
            }
            Statement::Invoke(inv) => {
                let name = index.declarations[&inv.libfunc].generic.as_str();
                if (name != "branch_align" && !movable(name))
                    || inv.branches.is_empty()
                    || !inv.args.iter().all(|v| live.remove(v))
                {
                    return None;
                }
                for b in &inv.branches {
                    let dest = match b.target {
                        BranchTarget::Fallthrough => pc + 1,
                        BranchTarget::Statement(q) => q,
                    };
                    if dest <= pc || dest >= range.end {
                        return None;
                    }
                    let mut next = live.clone();
                    if !b.results.iter().all(|&v| next.insert(v)) {
                        return None;
                    }
                    vars.extend(&b.results);
                    if *at[dest - range.start].get_or_insert_with(|| next.clone()) != next {
                        return None;
                    }
                }
            }
        }
    }
    (exits >= 2).then_some(vars)
}

/// A complete terminal store sequence can bind the caller's result IDs
/// directly. A branch into the middle, or a dependency on an earlier
/// binding, would make that substitution path-dependent.
fn reusable(
    p: &SierraProgram,
    index: &Index<'_>,
    f: &Function,
    pc: usize,
    values: &[VarId],
) -> bool {
    if pc - f.entry < values.len() || index.incoming.contains(&pc) {
        return false;
    }
    let begin = pc - values.len();
    for (i, value) in values.iter().enumerate() {
        let Statement::Invoke(store) = &p.statements[begin + i] else { return false };
        let [source] = store.args.as_slice() else { return false };
        let decl = index.declarations[&store.libfunc];
        if index.incoming.contains(&(begin + i))
            || decl.generic != "store_temp"
            || decl.args != [GenericArg::Type(f.ret_types[i])]
            || fallthrough(store).is_none_or(|b| b.results != [*value])
            || values[..i].contains(source)
        {
            return false;
        }
    }
    true
}

struct Layout {
    body: Range<usize>,
    offsets: Vec<usize>,
    rows: usize,
    // Positions of reusable stores and their output component indices.
    bind: BTreeMap<usize, usize>,
    // Returns without a complete suffix require explicit output stores.
    materialize: BTreeSet<usize>,
}

impl Layout {
    fn plan(
        p: &SierraProgram,
        index: &Index<'_>,
        constructors: &Constructors<'_>,
        callee: usize,
    ) -> Option<Self> {
        let body = extent(p, callee);
        let f = &p.functions[callee];
        let mut offsets = Vec::with_capacity(body.len());
        let mut rows = 0;
        let mut bind = BTreeMap::new();
        let mut materialize = BTreeSet::new();
        for pc in body.clone() {
            offsets.push(rows);
            if let Statement::Return(values) = &p.statements[pc] {
                if reusable(p, index, f, pc, values) {
                    for i in 0..values.len() {
                        bind.insert(pc - values.len() + i, i);
                    }
                } else {
                    if !f.ret_types.iter().all(|ty| constructors.stores.contains_key(ty)) {
                        return None;
                    }
                    materialize.insert(pc);
                    rows += values.len();
                }
                rows += usize::from(pc + 1 < body.end);
            } else {
                rows += 1;
            }
            if rows > MAX_ROWS {
                return None;
            }
        }
        Some(Self { body, offsets, rows, bind, materialize })
    }
}

/// A dup can feed an argument store. Do not remove an earlier store whose
/// destination is touched by that dup, even if the ID looks unchanged.
fn removable(
    p: &SierraProgram,
    index: &Index<'_>,
    caller: usize,
    call: usize,
    f: &Function,
    args: &[VarId],
) -> Vec<usize> {
    let mut cuts = Vec::new();
    let mut blocked = Vars::new();
    for i in (p.functions[caller].entry + 1..call).rev() {
        let Statement::Invoke(inv) = &p.statements[i] else { break };
        let Some(b) = fallthrough(inv) else { break };
        let [arg] = inv.args.as_slice() else { break };
        let decl = index.declarations[&inv.libfunc];
        let [GenericArg::Type(ty)] = decl.args.as_slice() else { break };
        if index.incoming.contains(&i) {
            break;
        }
        match decl.generic.as_str() {
            "dup" if b.results.len() == 2 => {
                blocked.insert(*arg);
                blocked.extend(&b.results);
            }
            "store_temp" if b.results == [*arg] && blocked.insert(*arg) => {
                let Some(pos) = args.iter().position(|v| v == arg) else { break };
                if f.param_types[pos] != *ty {
                    break;
                }
                cuts.push(i);
            }
            _ => break,
        }
    }
    cuts.reverse();
    cuts
}

struct Site {
    caller: usize,
    call: usize,
    callee: usize,
    layout: Layout,
    vars: Vars,
    stores: Vec<usize>,
    recursive_caller: bool,
    tracking: bool,
}

fn select(
    p: &SierraProgram,
    index: &Index<'_>,
    constructors: &Constructors<'_>,
    costs: &Costs,
    keep: &Keep,
) -> Vec<Site> {
    let mut choices = Vec::new();
    for caller in 0..p.functions.len() {
        let recursive_caller = extent(p, caller).any(|i| {
            matches!(&p.statements[i], Statement::Invoke(inv)
                if index.targets.get(&inv.libfunc) == Some(&caller))
        });
        for call in extent(p, caller) {
            let Statement::Invoke(inv) = &p.statements[call] else { continue };
            let Some(branch) = fallthrough(inv) else { continue };
            let Some(&callee) = index.targets.get(&inv.libfunc) else { continue };
            let f = &p.functions[callee];
            if index.uses[callee] != 1
                || index.incoming.contains(&call)
                || !keep.allows(call)
                || costs.contains_key(&f.entry)
                || inv.args.len() != f.params.len()
                || branch.results.len() != f.ret_types.len()
                || inv.args.iter().chain(&branch.results).collect::<BTreeSet<_>>().len()
                    != inv.args.len() + branch.results.len()
            {
                continue;
            }
            let Some(vars) = locals(p, index, callee) else { continue };
            if index.reaches(callee, caller) {
                continue;
            }
            let Some(layout) = Layout::plan(p, index, constructors, callee) else { continue };
            let stores = removable(p, index, caller, call, f, &inv.args);
            // An untracked caller can have an AP-relative live variable across
            // what used to be one call. Track the clone up to its exit join.
            // This is a heuristic only. The compiler checks every predecessor.
            let tracking = constructors.enable.is_some()
                && constructors.disable.is_some()
                && (p.functions[caller].entry..call)
                    .rev()
                    .find_map(|i| {
                        let Statement::Invoke(before) = &p.statements[i] else { return None };
                        match index.declarations[&before.libfunc].generic.as_str() {
                            "enable_ap_tracking" => Some(false),
                            "disable_ap_tracking" | "revoke_ap_tracking" => Some(true),
                            _ => None,
                        }
                    })
                    .unwrap_or(false);
            choices.push(Site {
                caller,
                call,
                callee,
                layout,
                vars,
                stores,
                recursive_caller,
                tracking,
            });
        }
    }

    // Prioritize repeated execution and available stack savings. Charge
    // growth before optional store removal so the fallback fits as well.
    choices.sort_by_key(|s| {
        (Reverse(s.recursive_caller), Reverse(s.stores.len()), s.layout.rows, s.call)
    });
    let mut callers = BTreeSet::new();
    let mut targets = BTreeSet::new();
    let mut budget = MAX_GROWTH.min(p.statements.len());
    let mut sites = Vec::new();
    for site in choices {
        let growth = site.layout.rows - 1 + 2 * usize::from(site.tracking);
        if growth <= budget
            && !targets.contains(&site.caller)
            && !callers.contains(&site.callee)
            && callers.insert(site.caller)
        {
            targets.insert(site.callee);
            budget -= growth;
            sites.push(site);
            if sites.len() == MAX_SITES {
                break;
            }
        }
    }
    sites
}

impl Site {
    /// All non-parameter IDs are fresh, even a temporary that a terminal
    /// store would have bound before output forwarding.
    fn names(&self, p: &SierraProgram, largest: &mut u64) -> Result<Names> {
        let Statement::Invoke(inv) = &p.statements[self.call] else {
            anyhow::bail!("missing caller");
        };
        let mut names: Names = p.functions[self.callee]
            .params
            .iter()
            .map(|&(var, _)| var)
            .zip(inv.args.iter().copied())
            .collect();
        for &v in &self.vars {
            if let std::collections::btree_map::Entry::Vacant(slot) = names.entry(v) {
                *largest = largest.checked_add(1).context("variable ID overflow")?;
                slot.insert(VarId(*largest));
            }
        }
        Ok(names)
    }

    fn emit(
        &self,
        p: &SierraProgram,
        old: &[Value],
        constructors: &Constructors<'_>,
        largest: &mut u64,
        rows: &mut Vec<Value>,
    ) -> Result<()> {
        let names = self.names(p, largest)?;
        let results = &old[self.call]["Invocation"]["branches"][0]["results"];
        let marker = |id: &Value| {
            json!({"Invocation":{
                "libfunc_id":id,"args":[], "branches":[{"target":"Fallthrough","results":[]}]
            }})
        };
        if self.tracking {
            rows.push(marker(constructors.enable.context("missing tracking start")?));
        }
        let base = rows.len();
        let next = base + self.layout.rows;
        for pc in self.layout.body.clone() {
            match &p.statements[pc] {
                Statement::Invoke(inv) => {
                    let mut copy = old[pc].clone();
                    let row = &mut copy["Invocation"];
                    rename(&mut row["args"], &names)?;
                    for (i, b) in inv.branches.iter().enumerate() {
                        let branch = &mut row["branches"][i];
                        rename(&mut branch["results"], &names)?;
                        if let Some(&j) = self.layout.bind.get(&pc) {
                            branch["results"][0]["id"].clone_from(&results[j]["id"]);
                        }
                        if let BranchTarget::Statement(dest) = b.target {
                            let offset = self.layout.offsets[dest - self.layout.body.start];
                            branch["target"]["Statement"] = json!(base + offset);
                        }
                    }
                    rows.push(copy);
                }
                Statement::Return(_) => {
                    if self.layout.materialize.contains(&pc) {
                        let mut args = old[pc]["Return"].clone();
                        rename(&mut args, &names)?;
                        for (i, ty) in p.functions[self.callee].ret_types.iter().enumerate() {
                            rows.push(json!({"Invocation":{
                                "libfunc_id": constructors.stores[ty],
                                "args": [args[i]],
                                "branches": [{"target":"Fallthrough","results":[results[i]]}]
                            }}));
                        }
                    }
                    if pc + 1 < self.layout.body.end {
                        rows.push(json!({"Invocation":{
                            "libfunc_id": constructors.jump,
                            "args": [],
                            "branches": [{"target":{"Statement":next},"results":[]}]
                        }}));
                    }
                }
            }
        }
        ensure!(rows.len() == next, "inconsistent cloned control flow size");
        if self.tracking {
            rows.push(marker(constructors.disable.context("missing tracking end")?));
        }
        Ok(())
    }
}

fn rewrite(
    (input, p): (&Value, &SierraProgram),
    costs: &Costs,
    constructors: &Constructors<'_>,
    sites: &[Site],
    mut largest: u64,
    strip: bool,
) -> Result<Product> {
    // Selection order reflects profitability. Fresh IDs and certificate
    // rows always follow original statement order instead.
    let ordered: BTreeMap<_, _> = sites.iter().map(|site| (site.call, site)).collect();
    let mut witness = Vec::with_capacity(sites.len());
    let mut omitted = BTreeSet::new();
    let mut growth = 0;
    for (&call, site) in &ordered {
        let stores = if strip { site.stores.as_slice() } else { &[] };
        omitted.extend(stores.iter().copied());
        growth += site.layout.rows - 1 + 2 * usize::from(site.tracking);
        witness.push(json!({
            "call": call, "callee": p.functions[site.callee].id.0, "removed_stores": stores, "track": site.tracking
        }));
    }
    ensure!(growth <= MAX_GROWTH.min(p.statements.len()), "excessive clone growth");
    let old = input["statements"].as_array().context("expected statements")?;
    let size = old.len() + growth - omitted.len();
    let mut rows = Vec::with_capacity(size);
    let mut image = vec![None; old.len()];
    for (pc, original) in old.iter().enumerate() {
        if omitted.contains(&pc) {
            continue;
        }
        image[pc] = Some(rows.len());
        if let Some(site) = ordered.get(&pc) {
            site.emit(p, old, constructors, &mut largest, &mut rows)?;
        } else {
            rows.push(original.clone());
        }
    }
    ensure!(rows.len() == size, "inconsistent program growth");

    let locate = |pc: usize| image.get(pc).copied().flatten().context("missing destination");
    for (pc, statement) in p.statements.iter().enumerate() {
        if let Statement::Invoke(inv) = statement {
            for (j, b) in inv.branches.iter().enumerate() {
                if let BranchTarget::Statement(q) = b.target {
                    rows[locate(pc)?]["Invocation"]["branches"][j]["target"]["Statement"] =
                        json!(locate(q)?);
                }
            }
        }
    }
    let mut doc = input.clone();
    doc["statements"] = Value::Array(rows);
    for (i, f) in p.functions.iter().enumerate() {
        doc["funcs"][i]["entry_point"] = json!(locate(f.entry)?);
    }
    let moved =
        costs.iter().map(|(&pc, &price)| Ok((locate(pc)?, price))).collect::<Result<Costs>>()?;
    Ok((doc, moved, json!({"format":"hc-branches/v1","sites":witness})))
}

/// Recompile candidates with relocated entry costs. A failed batch can
/// still admit its top priority site. Bound trials to four full validations.
pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let index = Index::new(&p)?;
    if let Some(constructors) = Constructors::find(input, &p) {
        let selected = select(&p, &index, &constructors, entries, keep);
        let explain = std::env::var_os("HC_TRACE_CANDIDATES").is_some();
        if explain {
            super::detail(format_args!(
                "branch candidates {:?}",
                selected.iter().map(|s| (s.call, s.callee)).collect::<Vec<_>>()
            ));
        }
        let mut sites = selected.as_slice();
        while !sites.is_empty() {
            for strip in [true, false] {
                if strip && sites.iter().all(|site| site.stores.is_empty()) {
                    continue;
                }
                let candidate =
                    rewrite((input, &p), entries, &constructors, sites, index.largest, strip)?;
                match valid(&candidate) {
                    Ok(()) => return Ok(candidate),
                    Err(err) if explain => super::detail(format_args!(
                        "branch proposal declined ({} sites, strip={strip}): {err}",
                        sites.len()
                    )),
                    Err(_) => {}
                }
            }
            if sites.len() == 1 {
                break;
            }
            sites = &sites[..1];
        }
    }
    Ok((input.clone(), entries.clone(), json!({"format":"hc-branches/v1","sites":[]})))
}
