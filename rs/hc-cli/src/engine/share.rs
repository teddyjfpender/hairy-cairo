//! Share a typed divisor's existing AP cell within one straight-line region.
//! A dup followed by a store of the copy becomes one store before the dup.
//! Later, only identity stores feeding a division are elided. Division,
//! its guarantees, the original dup operations and every check remain.
use std::collections::BTreeSet;

use anyhow::{Result, ensure};
use hc_sierra::{GenericArg, Invocation, SierraProgram, Statement, TypeId, VarId};
use serde_json::{Value, json};

use super::inline::{Costs, Index, Product, fallthrough, valid};
use super::keep::Keep;

struct Scan<'a> {
    p: &'a SierraProgram,
    index: Index<'a>,
}

impl Scan<'_> {
    fn linear(&self, pc: usize) -> Option<(&Invocation, &[VarId])> {
        let Statement::Invoke(inv) = self.p.statements.get(pc)? else { return None };
        Some((inv, &fallthrough(inv)?.results))
    }

    fn typed(&self, inv: &Invocation, name: &str) -> Option<TypeId> {
        let op = self.index.declarations.get(&inv.libfunc)?;
        let [GenericArg::Type(ty)] = op.args.as_slice() else { return None };
        (op.generic == name).then_some(*ty)
    }

    fn copies(&self, pc: usize) -> Option<(TypeId, VarId, VarId)> {
        let (inv, out) = self.linear(pc)?;
        let ([a], [x, y]) = (inv.args.as_slice(), out) else { return None };
        let ty = self.typed(inv, "dup")?;
        (x == a && x != y).then_some((ty, *x, *y))
    }

    fn store(&self, pc: usize) -> Option<(TypeId, VarId)> {
        let (inv, out) = self.linear(pc)?;
        let ([a], [x]) = (inv.args.as_slice(), out) else { return None };
        let ty = self.typed(inv, "store_temp")?;
        (a == x).then_some((ty, *x))
    }

    fn divisor(&self, pc: usize, v: VarId) -> bool {
        let Some((inv, _)) = self.linear(pc) else { return false };
        let name = self.index.declarations[&inv.libfunc].generic.as_str();
        matches!(name, "bounded_int_div_rem" | "u128_safe_divmod")
            && matches!(inv.args.as_slice(), [rc, x, d] if *d == v && *rc != v && *x != v)
    }

    fn region(&self, first: usize) -> Option<(usize, Vec<usize>)> {
        let (ty, x, y) = self.copies(first)?;
        let mut pivot = first + 1;
        loop {
            if pivot > first + 8 || self.index.incoming.contains(&pivot) {
                return None;
            }
            let (other, v) = self.store(pivot)?;
            if v == y && ty == other {
                break;
            }
            if v == x || v == y {
                return None;
            }
            pivot += 1;
        }
        if !self.divisor(pivot + 1, y) {
            return None;
        }
        let mut aliases = BTreeSet::from([x]);
        let mut cuts = Vec::new();
        for pc in pivot + 1..(pivot + 513).min(self.p.statements.len()) {
            if aliases.is_empty() || self.index.incoming.contains(&pc) {
                break;
            }
            let Some((inv, out)) = self.linear(pc) else { break };
            let copy = self.copies(pc).filter(|(t, v, _)| ty == *t && aliases.contains(v));
            if let Some((t, v)) = self.store(pc)
                && t == ty
                && aliases.contains(&v)
                && self.divisor(pc + 1, v)
            {
                cuts.push(pc);
            }
            for v in inv.args.iter().chain(out) {
                aliases.remove(v);
            }
            if let Some((_, a, b)) = copy {
                aliases.extend([a, b]);
            }
        }
        (!cuts.is_empty()).then_some((pivot, cuts))
    }
}

pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let scan = Scan { p: &p, index: Index::new(&p)? };
    let mut edited = input.clone();
    let mut sites = Vec::new();
    let mut omit = BTreeSet::new();
    let mut next = 0;
    for first in 0..p.statements.len() {
        if first < next || !keep.allows(first) {
            continue;
        }
        let Some((pivot, cuts)) = scan.region(first) else { continue };
        let raw = &input["statements"];
        let rows = &mut edited["statements"];
        let mut store = raw[pivot].clone();
        let var = &raw[first]["Invocation"]["args"][0]["id"];
        store["Invocation"]["args"][0]["id"] = var.clone();
        store["Invocation"]["branches"][0]["results"][0]["id"] = var.clone();
        rows[first] = store;
        rows[pivot] = raw[first].clone();
        next = cuts[cuts.len() - 1] + 2;
        omit.extend(cuts.iter().copied());
        sites.push(json!({"first":first,"pivot":pivot,"cuts":cuts}));
    }
    if !sites.is_empty() {
        let order = (0..p.statements.len()).filter(|pc| !omit.contains(pc)).collect::<Vec<_>>();
        let bytes = serde_json::to_vec(&edited)?;
        let (doc, prices) = super::contract::relocate(&bytes, &p, &order, entries)?;
        let product = (doc, prices, json!({"format":"hc-share/v1","sites":sites}));
        match valid(&product) {
            Ok(()) => return Ok(product),
            Err(err) if std::env::var_os("HC_TRACE_CANDIDATES").is_some() => {
                super::detail(format_args!(
                    "divisor sharing declined ({} cuts): {err}",
                    omit.len()
                ));
            }
            Err(_) => {}
        }
    }
    Ok((input.clone(), entries.clone(), json!({"format":"hc-share/v1","sites":[]})))
}
