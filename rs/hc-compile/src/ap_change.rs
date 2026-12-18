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
use num_bigint::BigInt;
use num_traits::{One, Zero};

use crate::decl_cache::DeclCache;
use crate::edges::Edges;
use crate::gas::{GasGraph, GasInfo, Token, cost_computation_steps};
use crate::registry::{
    DivRemAlgorithm, Kind, Libfunc, Registry, UintWidth, div_rem_algorithm, u128_bound,
};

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
    /// `alloc_local`: cells allocated (no change until the locals are finalised).
    AtLocalsFinalization(usize),
    /// `finalize_locals`: the locals allocated so far.
    FinalizeLocals,
}

/// One entry per branch (upstream `core_libfunc_ap_change`), given the invocation's pre-cost
/// token usages (which only the gas libfuncs consult). One arm per upstream libfunc family.
#[allow(clippy::too_many_lines, clippy::match_same_arms)]
pub fn libfunc_ap_changes(
    reg: &Registry,
    usage: impl Fn(Token) -> i64,
    lf: &Libfunc,
) -> Result<Vec<LibApChange>, String> {
    use crate::registry::CircuitOp as C;
    use LibApChange::Known;
    let known = |xs: &[usize]| xs.iter().map(|&x| Known(x)).collect::<Vec<_>>();
    let size = |t| reg.type_size(t).ok_or_else(|| "unsized element type".to_owned());
    let steps = |table: bool| usize::try_from(cost_computation_steps(table, &usage)).unwrap_or(0);
    Ok(match &lf.kind {
        Kind::Circuit(c) => match c {
            C::Modulus | C::Compare(2..) => known(&[1, 1]),
            C::Init(..) | C::Compare(_) | C::Verify => known(&[0]),
            C::Input => known(&[2, 2]),
            C::Descriptor(..) => known(&[6]),
            C::Eval(..) => known(&[4, 4]),
            C::Output(_) => known(&[5]),
            C::Failure => known(&[12]),
            C::CompareAll(n) => known(&[*n]),
        },
        Kind::FeltBinOp(op) | Kind::FeltBinOpConst(op, _) => {
            vec![Known(usize::from(*op == crate::registry::FeltOp::Div))]
        }
        Kind::FeltIsZero | Kind::UintIsZero | Kind::MatchNullable => known(&[0, 0]),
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
        | Kind::ArrayAppend(_)
        | Kind::StoreLocal(_)
        | Kind::BoundedIntOp(_)
        | Kind::Bitwise
        | Kind::Pedersen
        | Kind::HadesPermutation
        | Kind::Unbox
        | Kind::Null
        | Kind::NullableFromBox => vec![Known(0)],
        Kind::BranchAlign => vec![LibApChange::FromMetadata],
        Kind::EnableApTracking => vec![LibApChange::EnableApTracking],
        Kind::DisableApTracking => vec![LibApChange::DisableApTracking],
        Kind::RevokeApTracking => vec![LibApChange::Unknown],
        Kind::FunctionCall(f) | Kind::CouponCall(f) => vec![LibApChange::FunctionCall(*f)],
        Kind::EnumMatchV2 { deltas, .. } => known(deltas),
        Kind::EnumMatch(_) => vec![Known(0); lf.sig.branches.len()],
        Kind::UintOverflowingAdd(UintWidth::U128) | Kind::UintOverflowingSub(_) => known(&[2, 3]),
        Kind::UintOverflowingAdd(_) => known(&[3, 3]),
        Kind::UintEq => known(&[1, 1]),
        Kind::UintDivmod(UintWidth::U128) => vec![Known(7)],
        Kind::UintDivmod(_) => vec![Known(5)],
        Kind::U128GuaranteeMul => vec![Known(2)],
        Kind::U128MulGuaranteeVerify => vec![Known(if reg.compact_products { 10 } else { 15 })],
        Kind::FeltDowncast(to) => {
            let success =
                1 + usize::from(!to.lower.is_zero()) + usize::from(to.upper != u128_bound());
            known(&[success, 6 + usize::from(!to.upper.is_zero())])
        }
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
        Kind::ArrayNew | Kind::BoolNot => vec![Known(1)],
        Kind::WithdrawGas => {
            let c = steps(false);
            if c == 0 { known(&[2, 2]) } else { known(&[c + 2, c + 3]) }
        }
        Kind::WithdrawGasAll => {
            let c = steps(true);
            known(&[c + 2, c + 3])
        }
        Kind::RedepositGas => vec![Known(steps(false))],
        Kind::GetBuiltinCosts | Kind::ConstAsBox(..) => vec![Known(3)],
        Kind::AllocLocal(t) => vec![LibApChange::AtLocalsFinalization(
            reg.type_size(*t).ok_or("alloc_local of an unsized type")?,
        )],
        Kind::FinalizeLocals => vec![LibApChange::FinalizeLocals],
        Kind::BoundedIntTrim(v) => {
            let k = usize::from(!v.is_zero());
            known(&[k, k])
        }
        Kind::BoundedIntDivRem(lhs, rhs) => match div_rem_algorithm(lhs, rhs) {
            Some(DivRemAlgorithm::KnownSmallRhs) => {
                vec![Known(if reg.compact_divisions && rhs.positive_singleton() { 4 } else { 5 })]
            }
            Some(DivRemAlgorithm::KnownSmallQuotient(_)) => vec![Known(6)],
            Some(DivRemAlgorithm::KnownSmallLhs(_)) => vec![Known(7)],
            None => return Err("bounded_int_div_rem without an algorithm".into()),
        },
        Kind::BoundedIntConstrain(b) => {
            known(&[1 + usize::from(*b != u128_bound()), 1 + usize::from(!b.is_zero())])
        }
        Kind::EnumFromBoundedInt(n) => vec![Known(usize::from(*n > 2))],
        Kind::SintOverflowing(_, lo, hi) => {
            let h = BigInt::one() << 127_u32;
            if *lo == -h.clone() && *hi == h - 1 { known(&[3, 4, 4]) } else { known(&[4, 4, 4]) }
        }
        Kind::SintDiff(_) => known(&[2, 3]),
        Kind::U256Divmod => vec![Known(19)],
        Kind::U512DivmodU256 => vec![Known(43)],
        Kind::U128sFromFelt => known(&[1, 6]),
        Kind::ArrayPopFront(_) | Kind::ArrayPopBack(_) => known(&[1, 1]),
        Kind::ArrayGet(t) => {
            if size(*t)? == 1 {
                known(&[4, 3])
            } else {
                known(&[5, 4])
            }
        }
        Kind::ArrayLen(t) => vec![Known(usize::from(size(*t)? != 1))],
        Kind::ArraySlice(t) => {
            if size(*t)? == 1 {
                known(&[4, 5])
            } else {
                known(&[6, 6])
            }
        }
        Kind::StorageBase => known(&[7]),
        Kind::SintTryFromFelt(range) => {
            known(&[if range.size() == u128_bound() { 2 } else { 3 }, 7])
        }
        Kind::SplitU32 => known(&[9]),
        Kind::VerifyU32 => known(&[1]),
        Kind::IntoBox(_) => known(&[1]),
        Kind::LocalIntoBox | Kind::Cheatcode(_) => known(&[2]),
        Kind::SpanFromTuple(_) => known(&[0]),
        Kind::TupleFromSpan(_) => known(&[2, 2]),
        Kind::U256Inv => known(&[46, 14]),
        Kind::BoolAnd | Kind::StructBoxed(_) => vec![Known(0)],
        Kind::BoolOr => vec![Known(2)],
        Kind::BoolXor => vec![Known(1)],
        Kind::ArrayPopConsume(_) => known(&[1, 1]),
        Kind::UnspentGas => vec![Known(steps(false))],
        Kind::ReserveGas => known(&[2, 3]),
        Kind::UtilizeGas | Kind::DebugPrint | Kind::Trace(_) => known(&[0]),
        Kind::UnsafePanic => vec![],
        Kind::EnumBoxed(fields) => vec![Known(usize::from(fields.len() > 1)); fields.len()],
        Kind::RangeNew => known(&[2, 3]),
        Kind::RangePop => known(&[1, 1]),
        Kind::EcZero | Kind::EcNeg => known(&[0]),
        Kind::EcIsZero => known(&[0, 0]),
        Kind::EcFromX => known(&[11, 7]),
        Kind::EcAdd => known(&[9]),
        Kind::Blake(_) | Kind::QmBinary(_) => known(&[1]),
        Kind::QmPack => known(&[6]),
        Kind::QmUnpack => known(&[13]),
        Kind::CouponBuy(_) | Kind::CouponRefund(_) => vec![Known(0)],
        Kind::DummyCall(_, unknown) => vec![if *unknown { LibApChange::Unknown } else { Known(2) }],
        Kind::WideTryFromFelt(_) => known(&[5, 6]),
        Kind::UintSqrt => vec![Known(6)],
        Kind::U256Sqrt => vec![Known(25)],
        Kind::U256IsZero => known(&[0, 0]),
        Kind::UintTryFromFelt(_) => known(&[2, 7]),
        Kind::EcTryNew => known(&[6, 6]),
        Kind::EcUnwrap | Kind::EcStateAddMul => vec![Known(0)],
        Kind::Syscall(..) => known(&[2, 2]),
        Kind::ArrayMultiPop(..) => known(&[3, 3]),
        Kind::U128ByteReverse => vec![Known(16)],
        Kind::EcStateInit => vec![Known(7)],
        Kind::EcStateFinalize => known(&[11, 3]),
        Kind::DictNew => vec![Known(6)],
        Kind::DictSquash => vec![LibApChange::Unknown],
        Kind::DictEntryGet | Kind::DictEntryFinalize => vec![Known(0)],
    })
}

// AP effects are fixed for a concrete libfunc except where computing
// the gas price consults the pre-cost tokens at the invocation site.
enum DeclaredAp<'a> {
    Fixed(Vec<LibApChange>),
    Priced(&'a Libfunc),
}

impl<'a> DeclaredAp<'a> {
    fn new(reg: &'a Registry, id: hc_sierra::LibfuncId) -> Result<Self, String> {
        let lf = reg.libfunc(id).ok_or("unknown libfunc")?;
        match lf.kind {
            Kind::WithdrawGas | Kind::WithdrawGasAll | Kind::RedepositGas | Kind::UnspentGas => {
                Ok(Self::Priced(lf))
            }
            _ => libfunc_ap_changes(reg, |_| 0, lf).map(Self::Fixed),
        }
    }
}

/// The solved metadata the compiler consumes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Metadata {
    /// Extra `ap` a `branch_align` at that statement must add.
    pub variable_values: BTreeMap<usize, i64>,
    /// Functions with a statically known total `ap` change.
    pub function_ap_change: BTreeMap<FunctionId, i64>,
    /// The combined pre-cost and post-cost gas information.
    pub gas: GasInfo,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Visit {
    NotStarted,
    InProgress,
    Done,
}

/// Upstream `reverse_topological_ordering` over every statement as a root, cycles allowed:
/// children are completed before their parents.
pub(crate) fn reverse_topological(
    n: usize,
    children: impl FnMut(usize, &mut Vec<usize>),
) -> Vec<usize> {
    traversal(n, children).0
}

/// The initial wallet solve requires an acyclic dependency graph. Other
/// passes use the same order but allow cycles, including paid loop edges.
pub(crate) fn traversal(
    n: usize,
    mut children: impl FnMut(usize, &mut Vec<usize>),
) -> (Vec<usize>, Option<usize>) {
    let mut cycle = None;
    let mut status = vec![Visit::NotStarted; n];
    let mut order = Vec::with_capacity(n);
    let mut stack = Vec::new();
    let mut successors = Vec::new();
    for root in 0..n {
        if status[root] != Visit::NotStarted {
            continue;
        }
        stack.push(root);
        while let Some(i) = stack.pop() {
            if i >= n {
                continue;
            }
            match status[i] {
                Visit::NotStarted => {
                    status[i] = Visit::InProgress;
                    stack.push(i);
                    // The last child ends on top of the stack and is visited first.
                    successors.clear();
                    children(i, &mut successors);
                    for &child in &successors {
                        match status.get(child) {
                            Some(Visit::NotStarted) => stack.push(child),
                            Some(Visit::InProgress) if cycle.is_none() => cycle = Some(child),
                            _ => {}
                        }
                    }
                }
                Visit::InProgress => {
                    status[i] = Visit::Done;
                    order.push(i);
                }
                Visit::Done => {}
            }
        }
    }
    (order, cycle)
}

/// Upstream `branch_ap_change`, given the locals allocated before the statement.
fn branch_change(
    locals_here: i64,
    c: LibApChange,
    func_change: impl Fn(FunctionId) -> Option<i64>,
) -> Option<i64> {
    match c {
        LibApChange::Unknown | LibApChange::DisableApTracking => None,
        LibApChange::Known(x) => i64::try_from(x).ok(),
        LibApChange::FromMetadata
        | LibApChange::EnableApTracking
        | LibApChange::AtLocalsFinalization(_) => Some(0),
        LibApChange::FinalizeLocals => Some(locals_here),
        LibApChange::FunctionCall(f) => func_change(f).map(|x| x + 2),
    }
}

/// Upstream `calc_metadata` with the default configuration (linear gas and ap-change solvers):
/// pre-costs, then ap changes (which the pre-costs feed), then post-costs (which the ap changes
/// feed).
pub fn compute_metadata(prog: &SierraProgram, reg: &Registry) -> Result<Metadata, String> {
    metadata_with_costs(prog, reg, &BTreeMap::new())
}

pub(crate) fn metadata_with_costs(
    prog: &SierraProgram,
    reg: &Registry,
    costs: &BTreeMap<usize, i64>,
) -> Result<Metadata, String> {
    let graph = GasGraph::new(prog, reg)?;
    let pre = graph.pre(prog)?;
    let (values, functions) = compute_ap_changes(prog, reg, &pre)?;
    let ap_var = |i: usize| values.get(&i).copied().unwrap_or(0);
    let post = graph.post(prog, &ap_var, &pre, costs)?;
    Ok(Metadata { variable_values: values, function_ap_change: functions, gas: pre.combine(&post) })
}

/// Recompute only the AP layout. Every observable gas amount, including the
/// original charge for branch alignment, stays bound to the reference table.
pub(crate) fn relayout(
    prog: &SierraProgram,
    reg: &Registry,
    md: &mut Metadata,
) -> Result<(), String> {
    let pre = GasGraph::new(prog, reg)?.pre(prog)?;
    (md.variable_values, md.function_ap_change) = compute_ap_changes(prog, reg, &pre)?;
    Ok(())
}

/// Unmetered metadata as in `calc_metadata_ap_change_only` (metadata.rs).
/// In this explicit mode upstream disables the wallet and token usages
/// default to zero, including explicit unspent gas queries.
pub fn ap_metadata(prog: &SierraProgram, reg: &Registry) -> Result<Metadata, String> {
    let gas = GasInfo::default();
    let (values, functions) = compute_ap_changes(prog, reg, &gas)?;
    Ok(Metadata { variable_values: values, function_ap_change: functions, gas })
}

/// The `branch_align` fixes and the functions' total `ap` changes.
type ApSolution = (BTreeMap<usize, i64>, BTreeMap<FunctionId, i64>);

/// Upstream `calc_ap_changes` (the linear solver, the default for runnable programs), given the
/// pre-cost token usages. Kept as one function so its passes read in upstream's order.
#[allow(clippy::too_many_lines)]
fn compute_ap_changes(
    prog: &SierraProgram,
    reg: &Registry,
    pre: &GasInfo,
) -> Result<ApSolution, String> {
    let n = prog.statements.len();
    let mut branches = Edges::new(n);
    let mut declared = DeclCache::new(prog.libfuncs.len());
    for (i, st) in prog.statements.iter().enumerate() {
        match st {
            Statement::Return(_) => branches.push([]),
            Statement::Invoke(inv) => {
                let rule =
                    declared.get_or_try_init(inv.libfunc, || DeclaredAp::new(reg, inv.libfunc))?;
                let priced;
                let changes = match rule {
                    DeclaredAp::Fixed(changes) => changes,
                    DeclaredAp::Priced(lf) => {
                        priced = libfunc_ap_changes(reg, |t| pre.value(i, t), lf)?;
                        &priced
                    }
                };
                if changes.len() != inv.branches.len() {
                    return Err(format!("branch count mismatch at statement {i}"));
                }
                branches.push(
                    changes
                        .iter()
                        .copied()
                        .zip(&inv.branches)
                        .map(|(c, b)| (c, next_statement(i, b.target))),
                );
            }
        }
    }
    // Statement IDs are dense but variable, function and type IDs need not
    // be. Validate every jump before using its index in the working tables.
    if prog.functions.iter().any(|f| f.entry >= n)
        || branches.all().iter().any(|(_, target)| *target >= n)
    {
        return Err("AP analysis: entry or branch target outside program".into());
    }
    let entry_of: BTreeMap<FunctionId, usize> =
        prog.functions.iter().map(|f| (f.id, f.entry)).collect();
    let is_return = |i: usize| matches!(prog.statements.get(i), Some(Statement::Return(_)));

    // Known ap change to return, per statement.
    let known_order = reverse_topological(n, |i, out| {
        for (c, t) in &branches[i] {
            out.push(*t);
            if let LibApChange::FunctionCall(f) = c {
                out.extend(entry_of.get(f));
            }
        }
    });
    // Locals allocated before each statement, forwards.
    let mut locals = vec![0_i64; n];
    for &i in known_order.iter().rev() {
        let here = locals[i];
        for (c, t) in &branches[i] {
            match c {
                LibApChange::AtLocalsFinalization(x) => {
                    locals[*t] = here + i64::try_from(*x).unwrap_or(i64::MAX);
                }
                LibApChange::Unknown | LibApChange::FinalizeLocals => {}
                _ => {
                    locals[*t] = here;
                }
            }
        }
    }
    let locals_at = |i: usize| locals[i];
    let mut known_to_return = vec![None; n];
    for &i in &known_order {
        let mut best = Some(0_i64);
        for (c, t) in &branches[i] {
            let value = known_to_return[*t].and_then(|target| {
                let change = branch_change(locals_at(i), *c, |f| {
                    entry_of.get(&f).and_then(|e| known_to_return[*e])
                })?;
                Some(target + change)
            });
            best = match (best, value) {
                (Some(b), Some(v)) => Some(b.max(v)),
                _ => None,
            };
        }
        known_to_return[i] = best;
    }
    let function_ap_change: BTreeMap<FunctionId, i64> =
        prog.functions.iter().filter_map(|f| known_to_return[f.entry].map(|v| (f.id, v))).collect();
    let func_change = |f: FunctionId| function_ap_change.get(&f).copied();

    let tracked_order = reverse_topological(n, |i, out| {
        out.extend(
            branches[i]
                .iter()
                .filter(|(c, _)| match c {
                    LibApChange::Unknown => false,
                    LibApChange::FunctionCall(f) => func_change(*f).is_some(),
                    _ => true,
                })
                .map(|(_, t)| *t),
        );
    });

    // Tracking info (base function, ap change from base), forwards.
    let mut tracking = vec![None; n];
    for f in &prog.functions {
        tracking[f.entry] = Some((Some(f.id), 0_i64));
    }
    for &i in tracked_order.iter().rev() {
        for (c, t) in &branches[i] {
            if *c == LibApChange::EnableApTracking {
                tracking[*t] = Some((None, 0));
                continue;
            }
            if let (Some((base, ch)), Some(d)) =
                (tracking[i], branch_change(locals_at(i), *c, func_change))
            {
                let (_, old) = tracking[*t].get_or_insert((base, ch + d));
                *old = (*old).max(ch + d);
            }
        }
    }

    // Effective ap change from base, backwards, recording branch_align fixes.
    let mut effective = vec![None; n];
    let mut values: BTreeMap<usize, i64> = BTreeMap::new();
    let mut paths = Vec::new();
    for &i in &tracked_order {
        let Some((base, base_change)) = tracking[i] else { continue };
        if is_return(i) {
            if let Some(fc) = base.and_then(func_change) {
                effective[i] = Some(fc);
            }
            continue;
        }
        let mut source: Option<i64> = None;
        paths.clear();
        for (c, t) in &branches[i] {
            if *c == LibApChange::EnableApTracking {
                continue;
            }
            match branch_change(locals_at(i), *c, func_change) {
                None => source = Some(base_change),
                Some(d) => {
                    if let Some(te) = effective[*t] {
                        let calc = te - d;
                        source = Some(source.map_or(calc, |s| s.min(calc)));
                        paths.push((*t, calc));
                    }
                }
            }
        }
        if let Some(s) = source {
            effective[i] = Some(s);
            for &(t, p) in &paths {
                if p != s {
                    values.insert(t, p - s);
                }
            }
        }
    }
    Ok((values, function_ap_change))
}

#[cfg(test)]
mod tests {
    use super::reverse_topological;

    #[test]
    fn children_complete_before_parents() {
        // 0 -> {1, 2}, 1 -> 3; and a self-loop 4 -> 4. The last child (2) is visited first.
        let edges = |i: usize, out: &mut Vec<usize>| match i {
            0 => out.extend([1, 2]),
            1 => out.push(3),
            4 => out.push(4),
            _ => {}
        };
        assert_eq!(reverse_topological(5, edges), vec![2, 3, 1, 0, 4]);
        assert_eq!(super::traversal(5, edges).1, Some(4));
        assert_eq!(super::traversal(4, edges).1, None);
        assert_eq!(super::traversal(3, |i, out| out.push((i + 1) % 3)).1, Some(0));
        // A pending sibling is not an ancestor.
        assert_eq!(
            super::traversal(3, |i, out| out.extend_from_slice([&[1, 2][..], &[], &[1]][i])).1,
            None
        );
    }
}
