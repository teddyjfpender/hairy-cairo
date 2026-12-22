//! Single-use Sierra inlining for the explicitly repriced path.
//!
//! Function IDs, signatures and declarations stay intact, including the
//! original callee. In particular, an entry-cost file need not enumerate
//! every externally addressable function. The verifier can replay a site
//! from the original call PC, target function ID and omitted argument stores.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use anyhow::{Context, Result, ensure};
use hc_sierra::{
    BranchInfo, BranchTarget, Function, GenericArg, Invocation, LibfuncId, LongId, SierraProgram,
    Statement, VarId,
};
use serde_json::{Value, json};

use super::improve::Keep;

pub(super) type Costs = BTreeMap<usize, i64>;
pub(super) type Product = (Value, Costs, Value);
pub(super) type Names = BTreeMap<VarId, VarId>;

pub(super) fn extent(p: &SierraProgram, f: usize) -> Range<usize> {
    let end = p.functions.get(f + 1).map_or(p.statements.len(), |next| next.entry);
    p.functions[f].entry..end
}

pub(super) fn fallthrough(call: &Invocation) -> Option<&BranchInfo> {
    match call.branches.as_slice() {
        [branch] if branch.target == BranchTarget::Fallthrough => Some(branch),
        _ => None,
    }
}

fn indirect(id: &LongId) -> bool {
    id.args.iter().any(|arg| matches!(arg, GenericArg::UserFunc(_) | GenericArg::Libfunc(_)))
}

pub(super) fn movable(name: &str) -> bool {
    !name.contains("gas")
        && !name.contains("syscall")
        && !matches!(
            name,
            "alloc_local"
                | "store_local"
                | "finalize_locals"
                | "local_into_box"
                | "enable_ap_tracking"
                | "disable_ap_tracking"
                | "revoke_ap_tracking"
                | "branch_align"
                | "get_builtin_costs"
                | "cheatcode"
                | "print"
                | "debug_print"
        )
}

/// Internal graph vertices are declaration positions, never Sierra function IDs.
pub(super) struct Index<'a> {
    pub(super) declarations: BTreeMap<LibfuncId, &'a LongId>,
    pub(super) targets: BTreeMap<LibfuncId, usize>,
    edges: Vec<Vec<usize>>,
    pub(super) uses: Vec<usize>,
    pub(super) incoming: BTreeSet<usize>,
    pub(super) largest: u64,
}

impl<'a> Index<'a> {
    pub(super) fn new(p: &'a SierraProgram) -> Result<Self> {
        let count = p.functions.len();
        ensure!(
            p.functions.first().is_some_and(|f| f.entry == 0)
                && p.functions.windows(2).all(|fs| fs[0].entry < fs[1].entry)
                && p.functions.last().is_some_and(|f| f.entry < p.statements.len()),
            "expected sorted, nonempty Sierra functions"
        );
        let ids: BTreeMap<_, _> = p.functions.iter().enumerate().map(|(i, f)| (f.id, i)).collect();
        ensure!(ids.len() == count, "duplicate Sierra function");
        ensure!(!p.types.iter().any(|t| indirect(&t.long)), "indirect type reference");
        let mut index = Self {
            declarations: BTreeMap::new(),
            targets: BTreeMap::new(),
            edges: vec![Vec::new(); count],
            uses: vec![0; count],
            incoming: BTreeSet::new(),
            largest: 0,
        };
        for d in &p.libfuncs {
            let name = d.long.generic.as_str();
            ensure!(
                !name.contains("gas")
                    || matches!(name, "withdraw_gas" | "withdraw_gas_all" | "redeposit_gas"),
                "explicit gas observation or unsupported gas operation {name}"
            );
            ensure!(index.declarations.insert(d.id, &d.long).is_none(), "duplicate Sierra libfunc");
            if name == "function_call" {
                let [GenericArg::UserFunc(f)] = d.long.args.as_slice() else {
                    anyhow::bail!("expected function_call<UserFunc>");
                };
                index.targets.insert(d.id, *ids.get(f).context("missing callee")?);
            } else {
                ensure!(!indirect(&d.long), "indirect libfunc reference");
            }
        }
        for (i, f) in p.functions.iter().enumerate() {
            ensure!(
                f.params.iter().map(|(_, ty)| ty).eq(&f.param_types),
                "parameter signature mismatch"
            );
            for (v, _) in &f.params {
                index.largest = index.largest.max(v.0);
            }
            index.scan(p, i)?;
        }
        Ok(index)
    }

    fn scan(&mut self, p: &SierraProgram, caller: usize) -> Result<()> {
        let range = extent(p, caller);
        for pc in range.clone() {
            let args = match &p.statements[pc] {
                Statement::Return(values) => values,
                Statement::Invoke(inv) => {
                    ensure!(self.declarations.contains_key(&inv.libfunc), "unknown libfunc");
                    if let Some(&callee) = self.targets.get(&inv.libfunc) {
                        self.edges[caller].push(callee);
                        self.uses[callee] += 1;
                    }
                    for b in &inv.branches {
                        match b.target {
                            BranchTarget::Fallthrough => {
                                ensure!(pc + 1 < range.end, "cross-function fallthrough");
                            }
                            BranchTarget::Statement(q) => {
                                ensure!(range.contains(&q), "cross-function branch");
                                self.incoming.insert(q);
                            }
                        }
                        for v in &b.results {
                            self.largest = self.largest.max(v.0);
                        }
                    }
                    &inv.args
                }
            };
            for v in args {
                self.largest = self.largest.max(v.0);
            }
        }
        Ok(())
    }

    // A selected callee has just one incoming call. Any cycle including
    // that callee must reach the caller before traversing that edge again.
    pub(super) fn reaches(&self, from: usize, to: usize) -> bool {
        let mut seen = BTreeSet::new();
        let mut todo = vec![from];
        while let Some(f) = todo.pop() {
            if f == to {
                return true;
            }
            if seen.insert(f) {
                todo.extend(&self.edges[f]);
            }
        }
        false
    }

    /// Check linear use along the entire cloned path. Reusing a variable
    /// number is legal only after the previous value has been consumed.
    fn locals(
        &self,
        body: &[Statement],
        f: &Function,
        returned: &[VarId],
    ) -> Option<BTreeSet<VarId>> {
        let mut live: BTreeSet<_> = f.params.iter().map(|&(id, _)| id).collect();
        let mut vars = live.clone();
        for row in body {
            let Statement::Invoke(inv) = row else { return None };
            let branch = fallthrough(inv)?;
            if !movable(&self.declarations[&inv.libfunc].generic)
                || !inv.args.iter().all(|id| live.remove(id))
                || !branch.results.iter().all(|&id| live.insert(id))
            {
                return None;
            }
            vars.extend(&branch.results);
        }
        (returned.iter().all(|id| live.remove(id)) && live.is_empty()).then_some(vars)
    }

    /// Only erase a contiguous suffix of same-ID argument materializations.
    /// The compiler rechecks stack and reference requirements after substitution.
    fn stores(
        &self,
        p: &SierraProgram,
        caller: usize,
        pc: usize,
        inv: &Invocation,
        f: &Function,
    ) -> usize {
        let mut seen = BTreeSet::new();
        let mut first = pc;
        while first > p.functions[caller].entry + 1 {
            let i = first - 1;
            let Statement::Invoke(store) = &p.statements[i] else { break };
            let [arg] = store.args.as_slice() else { break };
            let Some(pos) = inv.args.iter().position(|v| v == arg) else { break };
            let decl = self.declarations[&store.libfunc];
            if decl.generic != "store_temp"
                || decl.args != [GenericArg::Type(f.param_types[pos])]
                || fallthrough(store).is_none_or(|b| b.results != store.args)
                || self.incoming.contains(&i)
                || !seen.insert(*arg)
            {
                break;
            }
            first = i;
        }
        first
    }
}

struct Site {
    callee: usize,
    body: Range<usize>,
    names: Names,
    first_store: usize,
}

/// Caller and callee binders must match bijectively. Assign the remaining
/// locals in numeric order above every original ID, even in other functions.
fn substitute(
    f: &Function,
    returned: &[VarId],
    inv: &Invocation,
    locals: BTreeSet<VarId>,
    largest: &mut u64,
) -> Option<Names> {
    let results = &fallthrough(inv)?.results;
    if f.params.len() != inv.args.len()
        || f.ret_types.len() != returned.len()
        || results.len() != returned.len()
    {
        return None;
    }
    let formals = f.params.iter().map(|&(id, _)| id).chain(returned.iter().copied());
    let actuals = inv.args.iter().chain(results).copied();
    let mut names: Names = formals.zip(actuals).collect();
    let arity = inv.args.len() + results.len();
    if names.len() != arity || names.values().copied().collect::<BTreeSet<_>>().len() != arity {
        return None;
    }
    let mut next = *largest;
    for old in locals {
        if let std::collections::btree_map::Entry::Vacant(slot) = names.entry(old) {
            next = next.checked_add(1)?;
            slot.insert(VarId(next));
        }
    }
    *largest = next;
    Some(names)
}

fn select(
    p: &SierraProgram,
    index: &Index<'_>,
    costs: &Costs,
    keep: &Keep,
) -> BTreeMap<usize, Site> {
    let mut callers = BTreeSet::new();
    let mut targets = BTreeSet::new();
    let mut sites = BTreeMap::new();
    let mut largest = index.largest;
    for caller in 0..p.functions.len() {
        if targets.contains(&caller) {
            continue;
        }
        for pc in extent(p, caller) {
            let Statement::Invoke(inv) = &p.statements[pc] else { continue };
            let Some(&callee) = index.targets.get(&inv.libfunc) else { continue };
            let f = &p.functions[callee];
            if index.uses[callee] != 1
                || callers.contains(&callee)
                || costs.contains_key(&f.entry)
                || index.incoming.contains(&pc)
                || !keep.allows(pc)
            {
                continue;
            }
            let mut body = extent(p, callee);
            body.end -= 1;
            let Statement::Return(returned) = &p.statements[body.end] else { continue };
            if body.is_empty() || index.reaches(callee, caller) {
                continue;
            }
            let Some(vars) = index.locals(&p.statements[body.clone()], f, returned) else {
                continue;
            };
            let Some(names) = substitute(f, returned, inv, vars, &mut largest) else {
                continue;
            };
            let first_store = index.stores(p, caller, pc, inv, f);
            sites.insert(pc, Site { callee, body, names, first_store });
            callers.insert(caller);
            targets.insert(callee);
        }
    }
    sites
}

pub(super) fn rename(list: &mut Value, names: &Names) -> Result<()> {
    for var in list.as_array_mut().context("expected variable list")? {
        let old = VarId(var["id"].as_u64().context("expected numeric variable")?);
        var["id"] = json!(names.get(&old).context("missing local substitution")?.0);
    }
    Ok(())
}

fn rewrite(
    input: &Value,
    p: &SierraProgram,
    costs: &Costs,
    sites: &BTreeMap<usize, Site>,
    strip: bool,
) -> Result<Product> {
    let mut omitted = BTreeSet::new();
    let mut witness = Vec::with_capacity(sites.len());
    for (&pc, site) in sites {
        let first = if strip { site.first_store } else { pc };
        let stores = (first..pc).collect::<Vec<_>>();
        omitted.extend(stores.iter().copied());
        witness.push(json!({
            "call": pc,
            "callee": p.functions[site.callee].id.0,
            "removed_stores": stores,
        }));
    }

    let old = input["statements"].as_array().context("expected statements")?;
    let mut image = vec![None; old.len()];
    let mut rows = Vec::with_capacity(old.len());
    for (pc, original) in old.iter().enumerate() {
        if omitted.contains(&pc) {
            continue;
        }
        image[pc] = Some(rows.len());
        if let Some(site) = sites.get(&pc) {
            for i in site.body.clone() {
                let mut cloned = old[i].clone();
                let call = &mut cloned["Invocation"];
                rename(&mut call["args"], &site.names)?;
                rename(&mut call["branches"][0]["results"], &site.names)?;
                rows.push(cloned);
            }
        } else {
            rows.push(original.clone());
        }
    }

    // Only unchanged source rows can contain explicit branches. A function
    // starting with an inlined call starts at its first cloned instruction.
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
    Ok((doc, moved, json!({"format":"hc-inline/v1","sites":witness})))
}

pub(super) fn valid(product: &Product) -> Result<()> {
    let candidate = hc_sierra::parse_json(&serde_json::to_vec(&product.0)?)?;
    hc_compile::compile_with_entry_costs(&candidate, &product.1)?;
    Ok(())
}

/// The caller validates the original program and explicitly permits repricing.
/// Recheck each candidate as ordinary metered Sierra before returning it. Some
/// calls require stack materialization even when their variables do not change.
pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let original = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let index = Index::new(&original)?;
    let sites = select(&original, &index, entries, keep);
    if sites.iter().any(|(&pc, site)| site.first_store < pc) {
        let candidate = rewrite(input, &original, entries, &sites, true)?;
        if valid(&candidate).is_ok() {
            return Ok(candidate);
        }
    }
    if !sites.is_empty() {
        let candidate = rewrite(input, &original, entries, &sites, false)?;
        if valid(&candidate).is_ok() {
            return Ok(candidate);
        }
    }
    Ok((input.clone(), entries.clone(), json!({"format":"hc-inline/v1","sites":[]})))
}
