//! Forward must-facts for calls with signature `(RangeCheck, u256, u256) -> ...`.
//!
//! Input is the original, well-typed, lowerable Sierra program. A checker must replay the
//! declarations, function boundaries, typed live sets and **all** predecessor edges on that
//! same input. A true flag is only a proposal. It proves nothing about the callee's body,
//! admissibility of a replacement, gas, or discharge of multiplication guarantees.
//!
//! Each live binding carries two bounds (low/high for u256, low for u128) and an optional
//! equality witness. The witness is the PC of a `dup` in this function. Forward edges ensure
//! that each witness denotes a single value on any path. Copies preserve it, disagreement
//! at a join erases it, and two missing witnesses never imply equality. Linear consumption
//! removes old bindings before installing results, even when the variable numbers coincide.
//! Unmodelled results get no facts. There is no inference across calls or backward edges.
//! For independent replay, check both bounds per variable per edge against the typed
//! invocation and its incoming map. At joins, exact matches survive, 0 joined with 1 is
//! the bound `Bit` (inclusive 0..1), and other incompatible bounds become unknown.

use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::ops::Range;

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::registry::{CoreType, Libfunc, Registry};
use hc_sierra::{
    BranchTarget, Function, GenericArg, SierraProgram, Statement, TypeId, VarId, next_statement,
};
use serde_json::Value;

type Sites = BTreeMap<usize, (bool, bool, bool)>;
type Live = BTreeMap<VarId, Fact>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Bound {
    Zero,
    One,
    Two,
    Bit,
    Unknown,
}

impl Bound {
    fn literal(n: u128) -> Self {
        match n {
            0 => Self::Zero,
            1 => Self::One,
            2 => Self::Two,
            _ => Self::Unknown,
        }
    }

    fn bit(self) -> bool {
        matches!(self, Self::Zero | Self::One | Self::Bit)
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else if self.bit() && other.bit() {
            Self::Bit
        } else {
            Self::Unknown
        }
    }
}

#[derive(Clone, Copy)]
struct Fact {
    ty: TypeId,
    low: Bound,
    high: Bound,
    witness: Option<usize>,
}

impl Fact {
    fn unknown(ty: TypeId) -> Self {
        Self { ty, low: Bound::Unknown, high: Bound::Unknown, witness: None }
    }

    fn same(self, other: Self) -> bool {
        self.ty == other.ty && self.witness.is_some() && self.witness == other.witness
    }
}

fn merge(pending: &mut BTreeMap<usize, Live>, pc: usize, incoming: Live) -> Result<()> {
    match pending.entry(pc) {
        Entry::Vacant(e) => {
            e.insert(incoming);
        }
        Entry::Occupied(mut e) => {
            let live = e.get_mut();
            ensure!(live.len() == incoming.len(), "inconsistent live set at {pc}");
            for (var, other) in incoming {
                let old = live.get_mut(&var).context("missing Sierra join variable")?;
                ensure!(old.ty == other.ty, "inconsistent type at {pc}");
                old.low = old.low.join(other.low);
                old.high = old.high.join(other.high);
                if old.witness != other.witness {
                    old.witness = None;
                }
            }
        }
    }
    Ok(())
}

fn consume(live: &mut Live, ids: &[VarId], expected: &[TypeId]) -> Result<Vec<Fact>> {
    ensure!(ids.len() == expected.len(), "incorrect Sierra argument count");
    ids.iter()
        .zip(expected)
        .map(|(id, ty)| {
            let v = live.remove(id).context("unknown or consumed Sierra argument")?;
            ensure!(v.ty == *ty, "incorrect Sierra argument type");
            Ok(v)
        })
        .collect()
}

struct Analysis<'a> {
    registry: &'a Registry,
    rc: TypeId,
    limb: TypeId,
    wide: TypeId,
}

impl<'a> Analysis<'a> {
    fn new(p: &SierraProgram, registry: &'a Registry) -> Option<Self> {
        let primitive = |name: &str| {
            p.types.iter().find(|t| t.long.generic == name && t.long.args.is_empty()).map(|t| t.id)
        };
        let rc = primitive("RangeCheck")?;
        let limb = primitive("u128")?;
        // Low 250 bits of keccak("core::integer::u256"), little-endian u32 digits, as
        // in registry::u256_user_type. A two-field user struct is not sufficient evidence.
        let wide = p.types.iter().find(|t| {
            let [GenericArg::UserType(name), GenericArg::Type(lo), GenericArg::Type(hi)] =
                t.long.args.as_slice()
            else {
                return false;
            };
            t.long.generic == "Struct"
                && *lo == limb
                && *hi == limb
                && name.iter_u32_digits().eq([
                    1_436_093_362,
                    3_199_161_217,
                    137_809_529,
                    1_090_733_744,
                    1_992_983_881,
                    3_635_953_396,
                    3_091_818_690,
                    39_726_244,
                ])
        })?;
        Some(Self { registry, rc, limb, wide: wide.id })
    }

    fn candidate(&self, lf: &Libfunc) -> bool {
        lf.generic == "function_call" && lf.sig.params == [self.rc, self.wide, self.wide]
    }

    fn limb_literal(&self, id: TypeId) -> Option<Bound> {
        let CoreType::Const(ty, args) = &self.registry.ty(id)?.core else { return None };
        let [GenericArg::Value(n)] = args.as_slice() else { return None };
        (*ty == self.limb).then_some(Bound::literal(u128::try_from(n).ok()?))
    }

    // Inspect only the exact typed literal tree, including a single NonZero wrapper.
    // This deliberately bounds the recursion even on malformed Const declarations.
    fn literal(&self, id: TypeId, target: TypeId) -> Option<(Bound, Bound)> {
        if target == self.limb {
            return Some((self.limb_literal(id)?, Bound::Unknown));
        }
        let id = if target == self.wide {
            id
        } else {
            let CoreType::NonZero(inner) = &self.registry.ty(target)?.core else { return None };
            let CoreType::Const(ty, args) = &self.registry.ty(id)?.core else { return None };
            let [GenericArg::Type(c)] = args.as_slice() else { return None };
            if *ty != target || *inner != self.wide {
                return None;
            }
            *c
        };
        let CoreType::Const(ty, args) = &self.registry.ty(id)?.core else { return None };
        let [GenericArg::Type(lo), GenericArg::Type(hi)] = args.as_slice() else { return None };
        let (low, high) = (self.limb_literal(*lo)?, self.limb_literal(*hi)?);
        if *ty != self.wide || (target != self.wide && low == Bound::Zero && high == Bound::Zero) {
            return None;
        }
        Some((low, high))
    }

    fn transfer(
        &self,
        (pc, edge): (usize, usize),
        lf: &Libfunc,
        args: &[Fact],
        live: &mut Live,
        results: &mut [Fact],
    ) {
        match (lf.generic.as_str(), args, results) {
            ("store_temp" | "rename", [v], [out]) | ("store_local", [_, v], [out])
                if v.ty == out.ty =>
            {
                *out = *v;
            }
            ("dup", [v], [a, b]) => {
                *a = *v;
                a.witness = Some(v.witness.unwrap_or(pc));
                *b = *a;
            }
            ("const_as_immediate", [], [out]) => {
                if let [GenericArg::Type(id)] = lf.args[..]
                    && let Some(literal) = self.literal(id, out.ty)
                {
                    (out.low, out.high) = literal;
                }
            }
            ("u128_const", [], [out]) => {
                if let [GenericArg::Value(n)] = lf.args.as_slice() {
                    out.low = u128::try_from(n).map_or(Bound::Unknown, Bound::literal);
                }
            }
            ("struct_construct", [lo, hi], [out]) if out.ty == self.wide => {
                out.low = lo.low;
                out.high = hi.low;
            }
            ("struct_deconstruct", [v], [lo, hi]) if v.ty == self.wide => {
                lo.low = v.low;
                hi.low = v.high;
            }
            // The first (fallthrough) arm means zero. No inference on the other arm.
            ("u128_is_zero" | "bounded_int_is_zero" | "u256_is_zero", [tested], [])
                if edge == 0 && (tested.ty == self.limb || tested.ty == self.wide) =>
            {
                for v in live.values_mut().filter(|v| v.same(*tested)) {
                    v.low = Bound::Zero;
                    if v.ty == self.wide {
                        v.high = Bound::Zero;
                    }
                }
            }
            // For B = 2^128, high <= 1 and low < B give n < 2*B. With exact divisor
            // NonZero<u256>(2, 0), floor(n/2) < B. Only result 1 is the quotient.
            // The original division and its guarantee verification must remain intact.
            ("u256_safe_divmod", [_, n, d], [_, quotient, _, _])
                if n.high.bit() && d.low == Bound::Two && d.high == Bound::Zero =>
            {
                quotient.high = Bound::Zero;
            }
            _ => {}
        }
    }

    // Scan even skipped functions so no cross-function predecessor can escape the join.
    fn eligible(&self, p: &SierraProgram, body: &Range<usize>) -> Result<bool> {
        let mut interesting = false;
        let mut forward = true;
        for pc in body.start..body.end {
            let Statement::Invoke(inv) = &p.statements[pc] else { continue };
            let lf = self.registry.libfunc(inv.libfunc).context("unknown Sierra libfunc")?;
            let sig = &lf.sig;
            ensure!(
                inv.args.len() == sig.params.len()
                    && inv.branches.len() == sig.branches.len()
                    && sig.fallthrough.is_none_or(|k| inv
                        .branches
                        .get(k)
                        .is_some_and(|b| { b.target == BranchTarget::Fallthrough })),
                "invalid Sierra invocation at {pc}"
            );
            for (b, branch) in inv.branches.iter().zip(&sig.branches) {
                let next = next_statement(pc, b.target);
                ensure!(b.results.len() == branch.vars.len(), "invalid result count at {pc}");
                ensure!(body.contains(&next), "branch leaves Sierra function at {pc}");
                forward &= next > pc;
            }
            interesting |= self.candidate(lf);
        }
        Ok(interesting && forward)
    }

    fn function(
        &self,
        p: &SierraProgram,
        f: &Function,
        body: Range<usize>,
        sites: &mut Sites,
    ) -> Result<()> {
        if !self.eligible(p, &body)? {
            return Ok(());
        }
        let initial: Live = f.params.iter().map(|&(v, ty)| (v, Fact::unknown(ty))).collect();
        ensure!(initial.len() == f.params.len(), "duplicate Sierra parameter");
        let mut pending = BTreeMap::from([(f.entry, initial)]);
        for pc in body {
            let Some(mut live) = pending.remove(&pc) else { continue };
            let inv = match &p.statements[pc] {
                Statement::Invoke(inv) => inv,
                Statement::Return(ids) => {
                    consume(&mut live, ids, &f.ret_types)?;
                    ensure!(live.is_empty(), "live variables at Sierra return {pc}");
                    continue;
                }
            };
            let lf = self.registry.libfunc(inv.libfunc).context("unknown Sierra libfunc")?;
            let args = consume(&mut live, &inv.args, &lf.sig.params)?;
            if self.candidate(lf)
                && let [_, x, y] = args.as_slice()
            {
                sites.insert(pc, (x.high == Bound::Zero, y.high == Bound::Zero, x.same(*y)));
            }
            for (edge, (b, sig)) in inv.branches.iter().zip(&lf.sig.branches).enumerate() {
                let mut env = if edge + 1 == inv.branches.len() {
                    std::mem::take(&mut live)
                } else {
                    live.clone()
                };
                let mut results: Vec<_> = sig.vars.iter().map(|v| Fact::unknown(v.ty)).collect();
                self.transfer((pc, edge), lf, &args, &mut env, &mut results);
                for (&var, fact) in b.results.iter().zip(results) {
                    ensure!(env.insert(var, fact).is_none(), "live variable overwritten at {pc}");
                }
                merge(&mut pending, next_statement(pc, b.target), env)?;
            }
        }
        Ok(())
    }
}

/// Original statement index -> `(x.high = 0, y.high = 0, x = y)`.
/// Missing sites are unproved. The caller must independently check the target function.
pub(crate) fn analyze(doc: &Value) -> Result<Sites> {
    let p = hc_sierra::parse_json(&serde_json::to_vec(doc)?)?;
    let registry = Registry::new(&p).map_err(|e| anyhow!("{e}"))?;
    ensure!(
        registry.types.len() == p.types.len()
            && registry.libfuncs.len() == p.libfuncs.len()
            && p.functions.iter().map(|f| f.id).collect::<BTreeSet<_>>().len() == p.functions.len(),
        "duplicate Sierra declaration ID"
    );
    ensure!(
        p.functions.first().is_some_and(|f| f.entry == 0)
            && p.functions.windows(2).all(|fs| fs[0].entry < fs[1].entry)
            && p.functions.last().is_some_and(|f| f.entry < p.statements.len()),
        "expected sorted, nonempty Sierra functions"
    );
    let mut sites = Sites::new();
    let Some(analysis) = Analysis::new(&p, &registry) else { return Ok(sites) };
    for (i, f) in p.functions.iter().enumerate() {
        ensure!(
            f.params.iter().map(|(_, ty)| ty).eq(&f.param_types)
                && f.param_types.iter().chain(&f.ret_types).all(|ty| registry.ty(*ty).is_some()),
            "invalid Sierra function signature"
        );
        let end = p.functions.get(i + 1).map_or(p.statements.len(), |next| next.entry);
        analysis.function(&p, f, f.entry..end, &mut sites)?;
    }
    Ok(sites)
}
