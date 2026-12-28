//! A paid tail recursion with a large invariant argument can reuse its FP
//! cells. The first iteration materializes the changing parameters. Each
//! following iteration reuses the original argument stores, rebinding them
//! to the formal parameters. The backedge re-enters the gas withdrawal.
//! No branch in the original loop body, including a panic, is bypassed.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::registry::Registry;
use hc_sierra::{BranchTarget, GenericArg, LibfuncId, SierraProgram, Statement, VarId};
use serde_json::{Value, json};

use super::inline::{Costs, Index, Product, extent, fallthrough, valid};

struct Site {
    entry: usize,
    call: usize,
    formals: Vec<VarId>,
    fixed: BTreeSet<usize>,
}

fn analyze(
    program: &SierraProgram,
    function_index: usize,
    index: &Index<'_>,
    registry: &Registry,
) -> Option<Site> {
    let function = &program.functions[function_index];
    let body = extent(program, function_index);
    let entry = body.start;
    let at = |pc: usize| {
        let Statement::Invoke(inv) = program.statements.get(pc)? else { return None };
        Some(inv)
    };
    let op = |pc: usize| index.declarations.get(&at(pc)?.libfunc).copied();
    let first = at(entry)?;
    if op(entry)?.generic != "disable_ap_tracking"
        || !first.args.is_empty()
        || !fallthrough(first)?.results.is_empty()
        || op(entry + 1)?.generic != "withdraw_gas"
    {
        return None;
    }
    let mut calls = body.clone().filter(|&pc| {
        at(pc).and_then(|inv| index.targets.get(&inv.libfunc)) == Some(&function_index)
    });
    let call = calls.next()?;
    if calls.next().is_some() || call + 1 >= body.end {
        return None;
    }
    let inv = at(call)?;
    let Statement::Return(ret) = &program.statements[call + 1] else {
        return None;
    };
    let arity = function.params.len();
    if inv.args.len() != arity
        || fallthrough(inv)?.results != *ret
        || ret.len() != function.ret_types.len()
        || call < entry + 2 + arity
        || (call - arity..=call + 1).any(|pc| index.incoming.contains(&pc))
    {
        return None;
    }
    let formals: Vec<_> = function.params.iter().map(|a| a.0).collect();
    let set: BTreeSet<_> = formals.iter().copied().collect();
    if set.len() != arity || inv.args.iter().copied().collect::<BTreeSet<_>>().len() != arity {
        return None;
    }
    let mut fixed = BTreeSet::new();
    let (mut moved, mut saved) = (0usize, 0usize);
    for (j, (&(x, ty), &a)) in function.params.iter().zip(&inv.args).enumerate() {
        let pc = call - arity + j;
        let store = at(pc)?;
        let size = registry.type_size(ty)?;
        if op(pc)?.generic != "store_temp"
            || op(pc)?.args != [GenericArg::Type(ty)]
            || store.args != [a]
            || fallthrough(store)?.results != [a]
        {
            return None;
        }
        if x == a {
            saved = saved.checked_add(size)?;
            fixed.insert(j);
        } else {
            if set.contains(&a) {
                return None;
            }
            moved = moved.checked_add(size)?;
        }
    }
    // Bound prologue cost by the savings on one taken backedge. A path
    // with zero recursive calls can still be more expensive.
    if saved == 0 || moved > saved {
        return None;
    }
    let invariant: BTreeSet<_> = fixed.iter().map(|j| formals[*j]).collect();
    for pc in body {
        let Some(row) = at(pc) else {
            continue;
        };
        let d = op(pc)?;
        for edge in &row.branches {
            if matches!(edge.target, BranchTarget::Statement(t) if t<=pc) {
                return None;
            }
            for v in &edge.results {
                if invariant.contains(v)
                    && !(pc >= call - arity && pc < call)
                    && !(d.generic == "dup"
                        && row.args == [*v]
                        && edge.results.len() == 2
                        && edge.results[0] != edge.results[1]
                        && fallthrough(row).is_some())
                {
                    return None;
                }
            }
        }
    }
    Some(Site { entry, call, formals, fixed })
}

fn rewrite(
    input: &Value,
    entries: &Costs,
    p: &SierraProgram,
    sites: &[&Site],
    jump: LibfuncId,
) -> Result<Product> {
    let raw = input["statements"].as_array().context("missing rows")?;
    let mut edits = BTreeMap::new();
    let mut records = Vec::new();
    for site in sites {
        let (entry, call) = (site.entry, site.call);
        let mut header = vec![raw[entry].clone()];
        for (j, x) in site.formals.iter().enumerate() {
            let pc = call - site.formals.len() + j;
            if site.fixed.contains(&j) {
                edits.insert(pc, Vec::new());
            } else {
                let mut back = raw[pc].clone();
                back["Invocation"]["branches"][0]["results"][0]["id"] = json!(x.0);
                let mut init = back.clone();
                init["Invocation"]["args"][0]["id"] = json!(x.0);
                header.push(init);
                edits.insert(pc, vec![back]);
            }
        }
        edits.insert(entry, header);
        edits.insert(
            call,
            vec![json!({"Invocation":{"libfunc_id":{"id":jump.0,"debug_name":null},
            "args":[],"branches":[{"target":{"Statement":entry+1},"results":[]}]}})],
        );
        edits.insert(call + 1, Vec::new());
        records.push(json!({"entry":entry,"call":call,"fixed":site.fixed}));
    }
    let mut image = vec![None; raw.len()];
    let mut out = Vec::with_capacity(raw.len());
    for (pc, s) in raw.iter().enumerate() {
        if let Some(rows) = edits.remove(&pc) {
            if rows.is_empty() {
                continue;
            }
            image[pc] = Some(out.len());
            out.extend(rows);
        } else {
            image[pc] = Some(out.len());
            out.push(s.clone());
        }
    }
    let locate =
        |i: usize| image.get(i).copied().flatten().context("unmapped backedge destination");
    for row in &mut out {
        if let Some(edges) = row.get_mut("Invocation").and_then(|i| i["branches"].as_array_mut()) {
            for edge in edges {
                if let Some(t) = edge["target"].get_mut("Statement") {
                    *t =
                        json!(locate(usize::try_from(t.as_u64().context("expected statement")?)?)?);
                }
            }
        }
    }
    let mut doc = input.clone();
    doc["statements"] = Value::Array(out);
    for (i, f) in p.functions.iter().enumerate() {
        doc["funcs"][i]["entry_point"] = json!(locate(f.entry)?);
    }
    let costs =
        entries.iter().map(|(&pc, &cost)| Ok((locate(pc)?, cost))).collect::<Result<_>>()?;
    Ok((doc, costs, json!({"format":"hc-tail/v1","jump":jump.0,"sites":records})))
}

pub(crate) fn apply(input: &Value, entries: &Costs) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let registry = Registry::new(&p).map_err(|e| anyhow!("{e}"))?;
    let index = Index::new(&p)?;
    if let Some(jump) =
        p.libfuncs.iter().find(|d| d.long.generic == "jump" && d.long.args.is_empty())
    {
        let sites: Vec<_> = p
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| !entries.contains_key(&f.entry))
            .filter_map(|(i, _)| analyze(&p, i, &index, &registry))
            .collect();
        // Moving parameters from FP to AP can expose references that cross
        // a call with unknown AP change. Split a rejected group in source
        // order and revalidate the entire selected prefix at every step.
        // Limit full lowerings independently of the number of functions.
        let mut pending = vec![sites.as_slice()];
        let mut selected = Vec::new();
        let mut best = None;
        for _ in 0..8 {
            let Some(group) = pending.pop() else { break };
            if group.is_empty() {
                break;
            }
            let previous = selected.len();
            selected.extend(group);
            let product = rewrite(input, entries, &p, &selected, jump.id)?;
            match valid(&product) {
                Ok(()) => best = Some(product),
                Err(err) => {
                    if std::env::var_os("HC_TRACE_CANDIDATES").is_some() {
                        super::detail(format_args!(
                            "tail conversion declined ({} sites): {err}",
                            selected.len()
                        ));
                    }
                    selected.truncate(previous);
                    if group.len() > 1 {
                        let (first, last) = group.split_at(group.len() / 2);
                        pending.push(last);
                        pending.push(first);
                    }
                }
            }
        }
        if let Some(product) = best {
            return Ok(product);
        }
    }
    Ok((input.clone(), entries.clone(), json!({"format":"hc-tail/v1","sites":[]})))
}
