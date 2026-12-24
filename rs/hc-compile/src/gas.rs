//! Gas metadata: the per-statement amounts `withdraw_gas`, `redeposit_gas` and the
//! `branch_align`s after branching libfuncs take or burn, and each function's cost, as upstream's
//! linear solver computes them.
//!
//! Behaviour follows `cairo-lang-sierra-gas-2.22.0/src/compute_costs.rs` (the wallet
//! propagation, excess handling and variable extraction), `objects.rs` (`ConstCost`, `PreCost`,
//! `WithdrawGasBranchInfo`), `core_libfunc_cost_base.rs` (the per-libfunc branch costs) and
//! `lib.rs` (`compute_precost_info`, `compute_postcost_info`), with
//! `BuiltinCostsType::cost_computation_steps` from
//! `cairo-lang-sierra-2.22.0/src/extensions/modules/gas.rs` (cited, not copied). It is a port of
//! the Haskell reference (`hs/hc-compile` `HairyCairo.Compile.Gas`). Orderings follow upstream
//! exactly: they decide which merge sees which wallet first.
//!
//! Check the solved charges by propagating the entry wallets along every
//! branch. This enforces the upstream nonnegative balance and merge rules
//! independently for the builtin tokens and the Const cost.

use std::collections::BTreeMap;
use std::rc::Rc;

use hc_sierra::{FunctionId, SierraProgram, Statement, next_statement};

use crate::ap_change::reverse_topological;
use crate::decl_cache::DeclCache;
use crate::edges::Edges;
use crate::registry::{Libfunc, Registry};

/// Upstream `CostTokenType`: [`Token::Const`] (the post-cost) and the pre-cost builtin tokens.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Token {
    /// Pedersen.
    Pedersen,
    /// Poseidon.
    Poseidon,
    /// Bitwise.
    Bitwise,
    /// EC op.
    EcOp,
    /// `AddMod`.
    AddMod,
    /// `MulMod`.
    MulMod,
    /// Blake.
    Blake,
    /// The constant (step, hole and range-check) cost.
    Const,
}

/// Upstream `CostTokenType::iter_precost`, in its order.
pub const PRECOST_TOKENS: [Token; 7] = [
    Token::Pedersen,
    Token::Poseidon,
    Token::Bitwise,
    Token::EcOp,
    Token::AddMod,
    Token::MulMod,
    Token::Blake,
];

/// Upstream `offset_in_builtin_costs` (`None` for the const token).
pub fn token_offset(t: Token) -> Option<i16> {
    Some(match t {
        Token::Pedersen => 0,
        Token::Bitwise => 1,
        Token::EcOp => 2,
        Token::Poseidon => 3,
        Token::AddMod => 4,
        Token::MulMod => 5,
        Token::Blake => 6,
        Token::Const => return None,
    })
}

/// Upstream `ConstCost`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ConstCost {
    /// Instructions.
    pub steps: i64,
    /// Memory cells that no instruction touches.
    pub holes: i64,
    /// 128-bit range checks.
    pub range_checks: i64,
    /// 96-bit range checks.
    pub range_checks96: i64,
}

impl ConstCost {
    /// Upstream `ConstCost::cost`.
    pub fn value(self) -> i64 {
        self.steps * 100 + self.holes * 10 + self.range_checks * 70 + self.range_checks96 * 56
    }
}

fn steps(n: i64) -> ConstCost {
    ConstCost { steps: n, ..ConstCost::default() }
}

/// Upstream `BranchCost`, with a separate variant for negative function costs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BranchCost {
    Regular(ConstCost, Pre),
    /// Constant part, and the callee's entry statement.
    Function(ConstCost, usize),
    Refund(usize),
    BranchAlign,
    /// Success, with a builtin cost table.
    Withdraw(bool, bool),
    Redeposit,
    Unspent,
}

impl BranchCost {
    /// A fixed price.
    pub(crate) fn regular(c: ConstCost, tokens: Vec<(Token, i64)>) -> Self {
        let mut pre = Pre::zero();
        for (token, n) in tokens {
            pre = pre.add(&Pre::from([(token, n)]));
        }
        Self::Regular(c, pre)
    }
}

/// Upstream `BuiltinCostsType::cost_computation_steps`.
pub fn cost_computation_steps(table_available: bool, usage: impl Fn(Token) -> i64) -> i64 {
    let calc: i64 = PRECOST_TOKENS
        .iter()
        .map(|&t| match usage(t) {
            0 => 0,
            1 => 2,
            _ => 3,
        })
        .sum();
    if calc > 0 && !table_available { calc + 4 } else { calc }
}

/// Upstream `WithdrawGasBranchInfo::const_cost`.
fn withdraw_const_cost(success: bool, with_table: bool, usage: impl Fn(Token) -> i64) -> ConstCost {
    let computation = cost_computation_steps(with_table, usage);
    let extra = if success {
        0
    } else if with_table || computation > 0 {
        2
    } else {
        1
    };
    ConstCost { steps: 3 + computation + extra, holes: 0, range_checks: 1, range_checks96: 0 }
}

/// Each branch's price with its resources apart, and its other builtins. `None` where only the
/// gas solver knows it.
pub fn fixed_prices(lf: &Libfunc) -> Vec<Option<(ConstCost, BTreeMap<Token, i64>)>> {
    let price = |cost: &BranchCost| match cost {
        BranchCost::Regular(fixed, tokens) => {
            let tokens = PRECOST_TOKENS.into_iter().zip(tokens.0);
            Some((*fixed, tokens.filter(|(_, n)| *n != 0).collect()))
        }
        _ => None,
    };
    lf.price.iter().map(price).collect()
}

/// Each branch's price by token before the gas solver runs. `None` where only the solver
/// knows it.
pub fn local_prices(lf: &Libfunc) -> Vec<Option<BTreeMap<Token, i64>>> {
    let price = |cost: &BranchCost| match cost {
        BranchCost::Regular(fixed, tokens) => {
            let tokens = PRECOST_TOKENS.into_iter().zip(tokens.0);
            let all = tokens.chain([(Token::Const, fixed.value())]);
            Some(all.filter(|(_, n)| *n != 0).collect())
        }
        BranchCost::Function(fixed, _) if fixed.value() != 0 => {
            Some(BTreeMap::from([(Token::Const, fixed.value())]))
        }
        _ => None,
    };
    lf.price.iter().map(price).collect()
}

/// The two cost domains upstream instantiates `compute_costs` with.
trait CostValue: Clone + PartialEq + std::fmt::Debug {
    fn add(&self, o: &Self) -> Self;
    fn sub(&self, o: &Self) -> Self;
    fn min(&self, o: &Self) -> Self;
    fn max(&self, o: &Self) -> Self;
    fn rectify(&self) -> Self;
    fn zero() -> Self;
}

/// Upstream `i32` (the post-cost, in the `Const` token).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Post(i64);

impl CostValue for Post {
    fn add(&self, o: &Self) -> Self {
        Self(self.0 + o.0)
    }
    fn sub(&self, o: &Self) -> Self {
        Self(self.0 - o.0)
    }
    fn min(&self, o: &Self) -> Self {
        Self(self.0.min(o.0))
    }
    fn max(&self, o: &Self) -> Self {
        Self(self.0.max(o.0))
    }
    fn rectify(&self) -> Self {
        Self(self.0.max(0))
    }
    fn zero() -> Self {
        Self(0)
    }
}

/// Seven builtin tokens. Zero represents an absent key in the upstream
/// sparse map. These are token discriminants, not builtin table offsets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Pre([i64; PRECOST_TOKENS.len()]);

impl<const N: usize> From<[(Token, i64); N]> for Pre {
    fn from(items: [(Token, i64); N]) -> Self {
        let mut result = Self::zero();
        for (token, value) in items {
            result.0[token as usize] = value;
        }
        result
    }
}

impl Pre {
    fn zip(self, rhs: Self, op: impl Fn(i64, i64) -> i64) -> Self {
        Self(std::array::from_fn(|i| op(self.0[i], rhs.0[i])))
    }
}

impl CostValue for Pre {
    fn add(&self, o: &Self) -> Self {
        self.zip(*o, |x, y| x + y)
    }
    fn sub(&self, o: &Self) -> Self {
        self.zip(*o, |x, y| x - y)
    }
    fn min(&self, o: &Self) -> Self {
        self.zip(*o, |x, y| if x == 0 || y == 0 { 0 } else { x.min(y) })
    }
    fn max(&self, o: &Self) -> Self {
        self.zip(*o, |x, y| match (x, y) {
            (0, n) | (n, 0) => n,
            _ => x.max(y),
        })
    }
    fn rectify(&self) -> Self {
        Self(self.0.map(|v| v.max(0)))
    }
    fn zero() -> Self {
        Self([0; PRECOST_TOKENS.len()])
    }
}

/// What differs between the pre-cost and the post-cost runs (upstream
/// `SpecificCostContextTrait`).
trait Context {
    type C: CostValue;
    fn full_cost(&self, c: &Self::C) -> Vec<(Token, i64)>;
    /// Statement, withdraw info (success, table), wallet value, future wallet value.
    fn withdrawal(&self, idx: usize, table: bool, wallet: &Self::C, future: &Self::C) -> Self::C;
    /// Wallet lookup, statement, branch target, branch cost.
    fn requirement(
        &self,
        wallet_at: &dyn Fn(usize) -> Self::C,
        idx: usize,
        target: usize,
        bc: &BranchCost,
    ) -> Self::C {
        let cost = self.base_charge(wallet_at, idx, bc);
        if matches!(bc, BranchCost::Withdraw(true, _)) {
            cost
        } else {
            cost.add(&wallet_at(target))
        }
    }
    fn base_charge(
        &self,
        wallet_at: &dyn Fn(usize) -> Self::C,
        idx: usize,
        bc: &BranchCost,
    ) -> Self::C;
    fn variable(&self, vars: &BTreeMap<(usize, Token), i64>, idx: usize) -> Self::C;
    fn to_map(&self, c: &Self::C) -> BTreeMap<Token, i64>;
}

struct PreContext;

impl Context for PreContext {
    type C = Pre;
    fn full_cost(&self, c: &Pre) -> Vec<(Token, i64)> {
        PRECOST_TOKENS.into_iter().zip(c.0).collect()
    }
    fn withdrawal(&self, _: usize, _: bool, wallet: &Pre, future: &Pre) -> Pre {
        future.sub(wallet)
    }
    fn base_charge(&self, wallet_at: &dyn Fn(usize) -> Pre, _: usize, bc: &BranchCost) -> Pre {
        match bc {
            BranchCost::Regular(_, pre) => *pre,
            BranchCost::Function(_, entry) => wallet_at(*entry),
            BranchCost::Refund(entry) => Pre::zero().sub(&wallet_at(*entry)),
            _ => Pre::zero(),
        }
    }
    fn variable(&self, vars: &BTreeMap<(usize, Token), i64>, idx: usize) -> Pre {
        let mut amount = Pre::zero();
        for (&(_, token), &value) in vars.range((idx, Token::Pedersen)..(idx, Token::Const)) {
            amount.0[token as usize] = value;
        }
        amount
    }
    fn to_map(&self, c: &Pre) -> BTreeMap<Token, i64> {
        PRECOST_TOKENS.into_iter().zip(c.0).filter(|(_, v)| *v != 0).collect()
    }
}

struct PostContext<'a> {
    /// `branch_align` extra `ap`, by statement.
    ap_var: &'a dyn Fn(usize) -> i64,
    pre: &'a BTreeMap<(usize, Token), i64>,
}

impl PostContext<'_> {
    fn usage(&self, idx: usize) -> impl Fn(Token) -> i64 + '_ {
        move |t| self.pre.get(&(idx, t)).copied().unwrap_or(0)
    }

    fn withdraw_cost(&self, idx: usize, success: bool, table: bool) -> Post {
        Post(withdraw_const_cost(success, table, self.usage(idx)).value())
    }
}

impl Context for PostContext<'_> {
    type C = Post;
    fn full_cost(&self, c: &Post) -> Vec<(Token, i64)> {
        vec![(Token::Const, c.0)]
    }
    fn withdrawal(&self, idx: usize, table: bool, wallet: &Post, future: &Post) -> Post {
        future.add(&self.withdraw_cost(idx, true, table)).sub(wallet)
    }
    fn base_charge(&self, wallet_at: &dyn Fn(usize) -> Post, idx: usize, bc: &BranchCost) -> Post {
        match bc {
            BranchCost::Regular(c, _) => Post(c.value()),
            BranchCost::BranchAlign => {
                let ap = (self.ap_var)(idx);
                Post(if ap == 0 { 0 } else { ConstCost { holes: ap, ..steps(1) }.value() })
            }
            BranchCost::Function(c, entry) => wallet_at(*entry).add(&Post(c.value())),
            BranchCost::Refund(entry) => Post::zero().sub(&wallet_at(*entry)),
            BranchCost::Withdraw(success, table) => self.withdraw_cost(idx, *success, *table),
            BranchCost::Redeposit | BranchCost::Unspent => {
                Post(steps(cost_computation_steps(false, self.usage(idx))).value())
            }
        }
    }
    fn variable(&self, vars: &BTreeMap<(usize, Token), i64>, idx: usize) -> Post {
        Post(vars.get(&(idx, Token::Const)).copied().unwrap_or(0))
    }
    fn to_map(&self, c: &Post) -> BTreeMap<Token, i64> {
        if c.0 == 0 { BTreeMap::new() } else { BTreeMap::from([(Token::Const, c.0)]) }
    }
}

/// Upstream `GasInfo`: per-statement variables and per-function costs.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GasInfo {
    /// `(statement, token)` amounts.
    pub variables: BTreeMap<(usize, Token), i64>,
    /// Each function's cost.
    pub function_costs: BTreeMap<FunctionId, BTreeMap<Token, i64>>,
}

impl GasInfo {
    /// A statement's variable, as the compiler reads it (absent means zero).
    pub fn value(&self, idx: usize, t: Token) -> i64 {
        self.variables.get(&(idx, t)).copied().unwrap_or(0)
    }

    /// Upstream `GasInfo::combine`.
    #[must_use]
    pub fn combine(&self, other: &Self) -> Self {
        let mut variables = self.variables.clone();
        for (k, v) in &other.variables {
            *variables.entry(*k).or_insert(0) += v;
        }
        let mut function_costs = self.function_costs.clone();
        for (f, m) in &other.function_costs {
            let e = function_costs.entry(*f).or_default();
            for (t, v) in m {
                *e.entry(*t).or_insert(0) += v;
            }
        }
        Self { variables, function_costs }
    }
}

/// Upstream `compute_precost_info`.
pub fn compute_precost(prog: &SierraProgram, reg: &Registry) -> Result<GasInfo, String> {
    GasGraph::new(prog, reg)?.pre(prog)
}

/// Upstream `compute_postcost_info` for the `i32` (`Const`) cost.
pub fn compute_postcost(
    prog: &SierraProgram,
    reg: &Registry,
    ap_var: &dyn Fn(usize) -> i64,
    pre: &GasInfo,
) -> Result<GasInfo, String> {
    GasGraph::new(prog, reg)?.post(prog, ap_var, pre, &BTreeMap::new())
}

/// The branch costs, targets and traversal orders do not depend on the
/// current wallet. Compute once for both phases. Many statements use the
/// same specialized libfunc, so only allocate a branch cost table once.
pub(crate) struct GasGraph {
    costs: Vec<Rc<[BranchCost]>>,
    targets: Edges<usize>,
    wallet_order: Vec<usize>,
    flow_order: Vec<usize>,
}

impl GasGraph {
    pub(crate) fn new(prog: &SierraProgram, reg: &Registry) -> Result<Self, String> {
        let n = prog.statements.len();
        let mut costs = Vec::with_capacity(n);
        let mut declarations = DeclCache::new(prog.libfuncs.len());
        let empty: Rc<[BranchCost]> = Rc::from([]);
        let mut targets = Edges::new(n);
        for (i, st) in prog.statements.iter().enumerate() {
            match st {
                Statement::Return(_) => {
                    costs.push(Rc::clone(&empty));
                    targets.push([]);
                }
                Statement::Invoke(inv) => {
                    let cs = declarations.get_or_try_init(inv.libfunc, || {
                        let lf = reg.libfunc(inv.libfunc);
                        lf.map(|lf| Rc::<[BranchCost]>::from(lf.price.as_slice()))
                            .ok_or_else(|| format!("unknown libfunc at statement {i}"))
                    })?;
                    if cs.len() != inv.branches.len() {
                        return Err(format!("gas branch count mismatch at statement {i}"));
                    }
                    costs.push(Rc::clone(cs));
                    targets.push(inv.branches.iter().map(|b| next_statement(i, b.target)));
                }
            }
        }
        if prog.functions.iter().any(|f| f.entry >= n)
            || targets.all().iter().any(|t| *t >= n)
            || declarations.values().flat_map(|cs| cs.iter()).any(|bc| {
                matches!(bc,
            BranchCost::Function(_, t) | BranchCost::Refund(t) if *t >= n)
            })
        {
            return Err("gas analysis: entry or branch target outside program".into());
        }
        // Each source is expanded once by the traversal. Stamp destinations by
        // source to preserve first occurrence order without a set per instruction,
        // including on large enum dispatches and shared call/return targets.
        let mut seen = vec![n; n];
        let (wallet_order, cycle) = crate::ap_change::traversal(n, |i, deps| {
            let mut visit = |target: usize| {
                if seen[target] != i {
                    seen[target] = i;
                    deps.push(target);
                }
            };
            for (&target, cost) in targets[i].iter().zip(costs[i].iter()) {
                match cost {
                    BranchCost::Function(_, entry) | BranchCost::Refund(entry) => visit(*entry),
                    BranchCost::Withdraw(true, _) => continue,
                    _ => {}
                }
                visit(target);
            }
        });
        if let Some(i) = cycle {
            return Err(format!("unexpected cycle in gas dependencies at statement {i}"));
        }
        let flow_order = reverse_topological(n, |i, deps| deps.extend_from_slice(&targets[i]));
        Ok(Self { costs, targets, wallet_order, flow_order })
    }

    pub(crate) fn pre(&self, prog: &SierraProgram) -> Result<GasInfo, String> {
        compute_costs(prog, self, &PreContext, &BTreeMap::new())
    }

    pub(crate) fn post(
        &self,
        prog: &SierraProgram,
        ap_var: &dyn Fn(usize) -> i64,
        pre: &GasInfo,
        costs: &BTreeMap<usize, i64>,
    ) -> Result<GasInfo, String> {
        let enforced = costs.iter().map(|(&k, &v)| (k, Post(v))).collect();
        compute_costs(prog, self, &PostContext { ap_var, pre: &pre.variables }, &enforced)
    }
}

/// Upstream `compute_costs`.
#[allow(clippy::too_many_lines)]
fn compute_costs<X: Context>(
    prog: &SierraProgram,
    graph: &GasGraph,
    ctx: &X,
    enforced: &BTreeMap<usize, X::C>,
) -> Result<GasInfo, String> {
    let n = prog.statements.len();
    let GasGraph { costs, targets, wallet_order, flow_order } = graph;
    let mut fixed = vec![None; n];
    for (&i, target) in enforced {
        *fixed.get_mut(i).ok_or("entry cost outside program")? = Some(target);
    }
    let wallet_at = |w: &[X::C], i: usize| fixed[i].unwrap_or(&w[i]).clone();
    // Both wallet passes use the same validated dependency order.
    let prepare = |tv: Option<&[Option<X::C>]>, w: &mut [X::C]| {
        for &i in wallet_order {
            let bcs = costs[i].as_ref();
            let at = |j| wallet_at(w, j);
            let required = targets[i]
                .iter()
                .zip(bcs)
                .map(|(&t, bc)| ctx.requirement(&at, i, t, bc).rectify())
                .reduce(|acc, r| acc.max(&r))
                .unwrap_or_else(X::C::zero);
            w[i] = match tv.and_then(|v| v[i].as_ref()) {
                Some(t) => required.max(t),
                None => required,
            };
        }
    };
    let mut wallets = vec![X::C::zero(); n];
    prepare(None, &mut wallets);
    let mut excess: Vec<Option<X::C>> = vec![None; n];
    let mut finalized = vec![false; n];
    // Unseen targets and a path carrying zero excess are different states.
    for &i in flow_order.iter().rev() {
        finalized[i] = true;
        let wallet = &wallets[i];
        let current = fixed[i].map_or_else(
            || excess[i].take().unwrap_or_else(X::C::zero),
            |target| target.sub(wallet).rectify(),
        );
        let bcs = costs[i].as_ref();
        let at = |j| wallet_at(&wallets, j);
        for (&t, bc) in targets[i].iter().zip(bcs) {
            if finalized[t] {
                break;
            }
            let actual = if bcs.len() > 1 || matches!(bc, BranchCost::Refund(_)) {
                match bc {
                    BranchCost::Withdraw(true, table) => {
                        current.sub(&ctx.withdrawal(i, *table, wallet, &at(t))).rectify()
                    }
                    _ => current.add(&wallet.sub(&ctx.requirement(&at, i, t, bc)).rectify()),
                }
            } else if *bc == BranchCost::Redeposit {
                X::C::zero()
            } else {
                current.clone()
            };
            excess[t] = Some(match &excess[t] {
                Some(old) => old.min(&actual),
                None => actual,
            });
        }
        // A finalized entry can no longer receive contributions. Reuse its
        // slot for the target of the second pass where one is required.
        excess[i] =
            (bcs.len() > 1 || matches!(bcs, [BranchCost::Redeposit])).then(|| wallet.add(&current));
    }
    prepare(Some(&excess), &mut wallets);
    for (&i, target) in enforced {
        if &wallets[i] != target {
            return Err(format!("cannot enforce cost at statement {i}"));
        }
    }

    // Upstream `analyze_gas_statements`.
    let mut variables: BTreeMap<(usize, Token), i64> = BTreeMap::new();
    let mut insert = |k: (usize, Token), v: i64| -> Result<(), String> {
        if variables.insert(k, v).is_some() {
            return Err(format!("gas variable set twice at statement {}", k.0));
        }
        Ok(())
    };
    let at = |j: usize| wallet_at(&wallets, j);
    for i in 0..n {
        let bcs = costs[i].as_ref();
        if bcs.is_empty()
            || matches!(
                bcs,
                [BranchCost::Regular(..) | BranchCost::BranchAlign | BranchCost::Function(..)]
            )
        {
            continue;
        }
        let wallet = at(i);
        for (&t, bc) in targets[i].iter().zip(bcs) {
            let req = ctx.requirement(&at, i, t, bc);
            match bc {
                BranchCost::Withdraw(true, table) => {
                    let w = ctx.withdrawal(i, *table, &wallet, &at(t));
                    for (tok, amount) in ctx.full_cost(&w) {
                        insert((i, tok), amount.max(0))?;
                        insert((t, tok), (-amount).max(0))?;
                    }
                }
                BranchCost::Unspent => {
                    for (tok, amount) in ctx.full_cost(&wallet) {
                        insert((i, tok), amount)?;
                    }
                }
                BranchCost::Redeposit | BranchCost::Refund(_) => {
                    for (tok, amount) in ctx.full_cost(&wallet.sub(&req)) {
                        insert((i, tok), amount)?;
                    }
                }
                _ if bcs.len() > 1 => {
                    for (tok, amount) in ctx.full_cost(&wallet.sub(&req)) {
                        insert((t, tok), amount)?;
                    }
                }
                _ => {}
            }
        }
    }
    // Reuse the excess buffer after the final solve. While a target may
    // have several predecessors, they must all supply the same wallet.
    excess.fill(None);
    for func in &prog.functions {
        excess[func.entry] = Some(at(func.entry));
    }
    check_wallets(graph, ctx, &at, &variables, &mut excess)?;
    let function_costs = prog.functions.iter().map(|f| (f.id, ctx.to_map(&at(f.entry)))).collect();
    Ok(GasInfo { variables, function_costs })
}

/// Replay the wallet in program order as in upstream annotations.rs.
/// Only function entry amounts and solved variables are trusted here.
/// In particular the target of a successful withdrawal is checked against
/// the amount actually withdrawn, not the solver's desired future wallet.
fn check_wallets<X: Context>(
    graph: &GasGraph,
    ctx: &X,
    wallet_at: &dyn Fn(usize) -> X::C,
    variables: &BTreeMap<(usize, Token), i64>,
    incoming: &mut [Option<X::C>],
) -> Result<(), String> {
    for (i, targets) in graph.targets.rows().enumerate() {
        let available =
            incoming[i].clone().ok_or_else(|| format!("no gas wallet at statement {i}"))?;
        for (&target, branch) in targets.iter().zip(graph.costs[i].iter()) {
            let base = ctx.base_charge(wallet_at, i, branch);
            let charge = match branch {
                BranchCost::Withdraw(true, _) => base.sub(&ctx.variable(variables, i)),
                BranchCost::BranchAlign | BranchCost::Redeposit | BranchCost::Refund(_) => {
                    base.add(&ctx.variable(variables, i))
                }
                _ => base,
            };
            let after = available.sub(&charge);
            if after != after.rectify() {
                return Err(format!("insufficient gas at statement {i} on branch to {target}"));
            }
            match &incoming[target] {
                Some(other) if other != &after => {
                    return Err(format!("inconsistent gas wallets at statement {target}"));
                }
                Some(_) => {}
                None => incoming[target] = Some(after),
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{CostValue, Pre, Token, cost_computation_steps};

    #[test]
    fn wallet_checks_all_paths_and_rejects_unfunded_branches() {
        use super::{BranchCost, GasGraph, Post, PostContext, PreContext, check_wallets, steps};
        use std::collections::BTreeMap;
        use std::rc::Rc;
        // Split, burn a different amount on each branch, then rejoin.
        let graph = GasGraph {
            costs: vec![
                Rc::from([
                    BranchCost::regular(steps(0), vec![]),
                    BranchCost::regular(steps(1), vec![]),
                ]),
                Rc::from([BranchCost::BranchAlign]),
                Rc::from([BranchCost::BranchAlign]),
                Rc::from([]),
            ],
            targets: {
                let mut edges = super::Edges::new(4);
                edges.push([1, 2]);
                edges.push([3]);
                edges.push([3]);
                edges.push([]);
                edges
            },
            wallet_order: vec![],
            flow_order: vec![],
        };
        let amount = steps(1).value();
        let ctx = PostContext { ap_var: &|_| 0, pre: &BTreeMap::new() };
        let replay = |initial, burn| {
            let mut incoming = [Some(Post(initial)), None, None, None];
            check_wallets(
                &graph,
                &ctx,
                &|_| Post(0),
                &BTreeMap::from([((1, Token::Const), burn)]),
                &mut incoming,
            )
        };
        assert!(replay(amount, amount).is_ok());
        assert!(replay(amount, 0).unwrap_err().contains("inconsistent"));
        assert!(replay(amount - 1, 0).unwrap_err().contains("insufficient"));
        let mut incoming = [Some(Pre::zero()), None, None, None];
        let vars = BTreeMap::from([((1, Token::Blake), 1)]);
        assert!(
            check_wallets(&graph, &PreContext, &|_| Pre::zero(), &vars, &mut incoming)
                .unwrap_err()
                .contains("insufficient")
        );
    }

    #[test]
    fn cost_computation_steps_follow_upstream() {
        // No builtin token: nothing to compute.
        assert_eq!(cost_computation_steps(false, |_| 0), 0);
        // One token used once: 2 steps, plus 4 to fetch the table when it is not available.
        let one = |t| i64::from(t == Token::Bitwise);
        assert_eq!(cost_computation_steps(true, one), 2);
        assert_eq!(cost_computation_steps(false, one), 6);
        // A token used more than once costs 3.
        assert_eq!(cost_computation_steps(true, |t| if t == Token::Pedersen { 5 } else { 0 }), 3);
    }

    #[test]
    fn builtin_vector_covers_every_token_except_const() {
        for (i, token) in super::PRECOST_TOKENS.iter().enumerate() {
            assert_eq!(*token as usize, i);
        }
        assert_eq!(Token::Const as usize, super::PRECOST_TOKENS.len());
        let negative = Pre::from([(Token::Blake, -2)]);
        assert_eq!(negative.min(&Pre::zero()), Pre::zero());
        assert_eq!(negative.max(&Pre::zero()), negative);
    }

    #[test]
    fn precost_arithmetic_drops_zeros_and_min_intersects() {
        let a = Pre::from([(Token::Bitwise, 2), (Token::Pedersen, 1)]);
        let b = Pre::from([(Token::Bitwise, 2), (Token::Poseidon, 3)]);
        assert_eq!(a.sub(&b), Pre::from([(Token::Pedersen, 1), (Token::Poseidon, -3)]));
        assert_eq!(a.min(&b), Pre::from([(Token::Bitwise, 2)]));
        assert_eq!(
            a.max(&b),
            Pre::from([(Token::Pedersen, 1), (Token::Poseidon, 3), (Token::Bitwise, 2)])
        );
        assert_eq!(a.sub(&b).rectify(), Pre::from([(Token::Pedersen, 1)]));
    }
}
