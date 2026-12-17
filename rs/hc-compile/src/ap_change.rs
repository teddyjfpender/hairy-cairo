//! Static `ap` changes: each libfunc branch's declared change, and the program-wide metadata
//! upstream's linear solver derives from them (which `branch_align`s pad and by how much, and each
//! function's total `ap` change).
//!
//! Behaviour follows `cairo-lang-sierra-ap-change-2.19.6/src/core_libfunc_ap_change.rs` and
//! `compute.rs`, with `reverse_topological_ordering` from
//! `cairo-lang-sierra-2.19.6/src/algorithm/topological_order.rs` (cited, not copied). The
//! traversal order matters: it decides which of several merging paths is visited first.

use std::collections::BTreeMap;

use hc_sierra::{FunctionId, SierraProgram, Statement, next_statement};
use num_traits::Zero;

use crate::registry::{Kind, Libfunc, Registry, UintWidth};

/// Upstream `cairo_lang_sierra_ap_change::ApChange` for the supported libfuncs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LibApChange {
    /// Unknown.
    Unknown,
    /// Known.
    Known(usize),
    /// Taken from the solved metadata (`branch_align`).
    FromMetadata,
    /// The callee's change plus two.
    FunctionCall(FunctionId),
    /// `enable_ap_tracking`.
    EnableApTracking,
    /// `disable_ap_tracking`.
    DisableApTracking,
}

/// One entry per branch (upstream `core_libfunc_ap_change`).
pub fn libfunc_ap_changes(reg: &Registry, lf: &Libfunc) -> Result<Vec<LibApChange>, String> {
    use LibApChange::Known;
    let known = |xs: &[usize]| xs.iter().map(|&x| Known(x)).collect::<Vec<_>>();
    Ok(match &lf.kind {
        Kind::FeltBinOp(op) | Kind::FeltBinOpConst(op, _) => {
            vec![Known(usize::from(*op == crate::registry::FeltOp::Div))]
        }
        Kind::FeltIsZero | Kind::UintIsZero => known(&[0, 0]),
        Kind::StoreTemp(t) => {
            vec![Known(reg.type_size(*t).ok_or("store_temp of an unsized type")?)]
        }
        Kind::FeltConst(_)
        | Kind::Rename
        | Kind::Drop
        | Kind::Dup
        | Kind::Jump
        | Kind::ConstAsImmediate(_)
        | Kind::StructConstruct
        | Kind::StructDeconstruct(_)
        | Kind::EnumInit(..)
        | Kind::UintConst(_)
        | Kind::UintToFelt
        | Kind::UintWideMul
        | Kind::Upcast
        | Kind::SnapshotTake
        | Kind::UnwrapNonZero
        | Kind::ArrayAppend => vec![Known(0)],
        Kind::BranchAlign => vec![LibApChange::FromMetadata],
        Kind::EnableApTracking => vec![LibApChange::EnableApTracking],
        Kind::DisableApTracking => vec![LibApChange::DisableApTracking],
        Kind::RevokeApTracking => vec![LibApChange::Unknown],
        Kind::FunctionCall(f) => vec![LibApChange::FunctionCall(*f)],
        Kind::EnumMatch(_) => vec![Known(0); lf.sig.branches.len()],
        Kind::UintOverflowingAdd(UintWidth::U128) | Kind::UintOverflowingSub(_) => known(&[2, 3]),
        Kind::UintOverflowingAdd(_) => known(&[3, 3]),
        Kind::UintEq => known(&[1, 1]),
        Kind::UintDivmod(UintWidth::U128) => vec![Known(7)],
        Kind::UintDivmod(_) => vec![Known(5)],
        Kind::U128GuaranteeMul => vec![Known(2)],
        Kind::U128MulGuaranteeVerify => vec![Known(15)],
        Kind::Downcast(to, above, below) => {
            let extra_below = usize::from(!to.lower.is_zero());
            let extra_above = usize::from(!to.upper.is_zero());
            match (above, below) {
                (false, false) => known(&[0, 0]),
                (true, false) => known(&[2, 1 + extra_above]),
                (false, true) => known(&[1 + extra_below, 2]),
                (true, true) => known(&[2 + extra_below, 3]),
            }
        }
        Kind::ArrayNew => vec![Known(1)],
    })
}

/// The solved metadata the compiler consumes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Metadata {
    /// Extra `ap` a `branch_align` at that statement must add.
    pub variable_values: BTreeMap<usize, i64>,
    /// Functions with a statically known total `ap` change.
    pub function_ap_change: BTreeMap<FunctionId, i64>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Visit {
    NotStarted,
    InProgress,
    Done,
}

/// Upstream `reverse_topological_ordering` over every statement as a root, cycles allowed:
/// children are completed before their parents.
fn reverse_topological(n: usize, children: impl Fn(usize) -> Vec<usize>) -> Vec<usize> {
    let mut status = vec![Visit::NotStarted; n];
    let mut order = Vec::with_capacity(n);
    for root in 0..n {
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            if i >= n {
                continue;
            }
            match status[i] {
                Visit::NotStarted => {
                    status[i] = Visit::InProgress;
                    stack.push(i);
                    let kids: Vec<usize> = children(i)
                        .into_iter()
                        .filter(|&c| c < n && status[c] == Visit::NotStarted)
                        .collect();
                    // The last child ends on top of the stack and is visited first.
                    stack.extend(kids);
                }
                Visit::InProgress => {
                    status[i] = Visit::Done;
                    order.push(i);
                }
                Visit::Done => {}
            }
        }
    }
    order
}

fn branch_change(c: LibApChange, func_change: impl Fn(FunctionId) -> Option<i64>) -> Option<i64> {
    match c {
        LibApChange::Unknown | LibApChange::DisableApTracking => None,
        LibApChange::Known(x) => i64::try_from(x).ok(),
        LibApChange::FromMetadata | LibApChange::EnableApTracking => Some(0),
        LibApChange::FunctionCall(f) => func_change(f).map(|x| x + 2),
    }
}

/// Upstream `calc_ap_changes` (the linear solver, the default for runnable programs). Kept as one
/// function so its four passes read in upstream's order.
#[allow(clippy::too_many_lines)]
pub fn compute_metadata(prog: &SierraProgram, reg: &Registry) -> Result<Metadata, String> {
    let n = prog.statements.len();
    let mut branches: Vec<Vec<(LibApChange, usize)>> = Vec::with_capacity(n);
    for (i, st) in prog.statements.iter().enumerate() {
        branches.push(match st {
            Statement::Return(_) => Vec::new(),
            Statement::Invoke(inv) => {
                let lf = reg.libfunc(inv.libfunc).ok_or("unknown libfunc")?;
                let changes = libfunc_ap_changes(reg, lf)?;
                if changes.len() != inv.branches.len() {
                    return Err(format!("branch count mismatch at statement {i}"));
                }
                changes
                    .into_iter()
                    .zip(&inv.branches)
                    .map(|(c, b)| (c, next_statement(i, b.target)))
                    .collect()
            }
        });
    }
    let entry_of: BTreeMap<FunctionId, usize> =
        prog.functions.iter().map(|f| (f.id, f.entry)).collect();
    let is_return = |i: usize| matches!(prog.statements.get(i), Some(Statement::Return(_)));

    // Known ap change to return, per statement.
    let known_order = reverse_topological(n, |i| {
        let mut out = Vec::new();
        for (c, t) in &branches[i] {
            out.push(*t);
            if let LibApChange::FunctionCall(f) = c {
                out.extend(entry_of.get(f));
            }
        }
        out
    });
    let mut known_to_return: BTreeMap<usize, i64> = BTreeMap::new();
    for &i in &known_order {
        let mut best = Some(0_i64);
        for (c, t) in &branches[i] {
            let value = known_to_return.get(t).and_then(|target| {
                let change = branch_change(*c, |f| {
                    entry_of.get(&f).and_then(|e| known_to_return.get(e)).copied()
                })?;
                Some(target + change)
            });
            best = match (best, value) {
                (Some(b), Some(v)) => Some(b.max(v)),
                _ => None,
            };
        }
        if let Some(v) = best {
            known_to_return.insert(i, v);
        }
    }
    let function_ap_change: BTreeMap<FunctionId, i64> = prog
        .functions
        .iter()
        .filter_map(|f| known_to_return.get(&f.entry).map(|v| (f.id, *v)))
        .collect();
    let func_change = |f: FunctionId| function_ap_change.get(&f).copied();

    let tracked_order = reverse_topological(n, |i| {
        branches[i]
            .iter()
            .filter(|(c, _)| match c {
                LibApChange::Unknown => false,
                LibApChange::FunctionCall(f) => func_change(*f).is_some(),
                _ => true,
            })
            .map(|(_, t)| *t)
            .collect()
    });

    // Tracking info (base function, ap change from base), forwards.
    let mut tracking: BTreeMap<usize, (Option<FunctionId>, i64)> =
        prog.functions.iter().map(|f| (f.entry, (Some(f.id), 0))).collect();
    for &i in tracked_order.iter().rev() {
        for (c, t) in &branches[i] {
            if *c == LibApChange::EnableApTracking {
                tracking.insert(*t, (None, 0));
                continue;
            }
            if let (Some(&(base, ch)), Some(d)) = (tracking.get(&i), branch_change(*c, func_change))
            {
                tracking
                    .entry(*t)
                    .and_modify(|(_, old)| *old = (*old).max(ch + d))
                    .or_insert((base, ch + d));
            }
        }
    }

    // Effective ap change from base, backwards, recording branch_align fixes.
    let mut effective: BTreeMap<usize, i64> = BTreeMap::new();
    let mut values: BTreeMap<usize, i64> = BTreeMap::new();
    for &i in &tracked_order {
        let Some(&(base, base_change)) = tracking.get(&i) else { continue };
        if is_return(i) {
            if let Some(fc) = base.and_then(func_change) {
                effective.insert(i, fc);
            }
            continue;
        }
        let mut source: Option<i64> = None;
        let mut paths: Vec<(usize, i64)> = Vec::new();
        for (c, t) in &branches[i] {
            if *c == LibApChange::EnableApTracking {
                continue;
            }
            match branch_change(*c, func_change) {
                None => source = Some(base_change),
                Some(d) => {
                    if let Some(te) = effective.get(t) {
                        let calc = te - d;
                        source = Some(source.map_or(calc, |s| s.min(calc)));
                        paths.push((*t, calc));
                    }
                }
            }
        }
        if let Some(s) = source {
            effective.insert(i, s);
            for (t, p) in paths {
                if p != s {
                    values.insert(t, p - s);
                }
            }
        }
    }
    Ok(Metadata { variable_values: values, function_ap_change })
}

#[cfg(test)]
mod tests {
    use super::reverse_topological;

    #[test]
    fn children_complete_before_parents() {
        // 0 -> {1, 2}, 1 -> 3; and a self-loop 4 -> 4. The last child (2) is visited first.
        let edges = |i: usize| match i {
            0 => vec![1, 2],
            1 => vec![3],
            4 => vec![4],
            _ => vec![],
        };
        assert_eq!(reverse_topological(5, edges), vec![2, 3, 1, 0, 4]);
    }
}
