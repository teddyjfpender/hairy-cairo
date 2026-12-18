//! Gas metadata: the per-statement amounts `withdraw_gas`, `redeposit_gas` and the
//! `branch_align`s after branching libfuncs take or burn, and each function's cost, as upstream's
//! linear solver computes them.
//!
//! Behaviour follows `cairo-lang-sierra-gas-2.19.6/src/compute_costs.rs` (the wallet
//! propagation, excess handling and variable extraction), `objects.rs` (`ConstCost`, `PreCost`,
//! `WithdrawGasBranchInfo`), `core_libfunc_cost_base.rs` (the per-libfunc branch costs) and
//! `lib.rs` (`compute_precost_info`, `compute_postcost_info`), with
//! `BuiltinCostsType::cost_computation_steps` from
//! `cairo-lang-sierra-2.19.6/src/extensions/modules/gas.rs` (cited, not copied). It is a port of
//! the Haskell reference (`hs/hc-compile` `HairyCairo.Compile.Gas`). Orderings follow upstream
//! exactly: they decide which merge sees which wallet first.
//!
//! Check the solved charges by propagating the entry wallets along every
//! branch. This enforces the upstream nonnegative balance and merge rules
//! independently for the builtin tokens and the Const cost.

use std::collections::{BTreeMap, btree_map::Entry};
use std::rc::Rc;

use hc_sierra::{FunctionId, SierraProgram, Statement, next_statement};
use num_bigint::BigInt;
use num_traits::Zero;

use crate::ap_change::reverse_topological;
use crate::edges::Edges;
use crate::registry::{
    DivRemAlgorithm, FeltOp, Kind, Libfunc, Registry, UintWidth, div_rem_algorithm, u128_bound,
};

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
    steps: i64,
    holes: i64,
    range_checks: i64,
    range_checks96: i64,
}

impl ConstCost {
    /// Upstream `ConstCost::cost`.
    fn value(self) -> i64 {
        self.steps * 100 + self.holes * 10 + self.range_checks * 70 + self.range_checks96 * 56
    }
}

fn steps(n: i64) -> ConstCost {
    ConstCost { steps: n, ..ConstCost::default() }
}

fn rcs(s: i64, r: i64) -> ConstCost {
    ConstCost { steps: s, range_checks: r, ..ConstCost::default() }
}

/// Upstream `BranchCost`, with a separate variant for negative function costs.
#[derive(Debug, Clone, PartialEq, Eq)]
enum BranchCost {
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

fn regular(c: ConstCost) -> BranchCost {
    BranchCost::Regular(c, Pre::zero())
}

fn builtin(t: Token, n: i64, c: ConstCost) -> BranchCost {
    BranchCost::Regular(c, Pre::from([(t, n)]))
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

/// The branch costs of a libfunc (upstream `core_libfunc_cost`). One arm per upstream libfunc
/// family.
#[allow(clippy::too_many_lines, clippy::match_same_arms)]
fn libfunc_costs(reg: &Registry, lf: &Libfunc) -> Result<Vec<BranchCost>, String> {
    let size = |t| {
        reg.type_size(t)
            .and_then(|s| i64::try_from(s).ok())
            .ok_or_else(|| "cost of an unsized type".to_owned())
    };
    let zero = || vec![regular(ConstCost::default())];
    let r = |c: ConstCost| vec![regular(c)];
    let two = |a: ConstCost, b: ConstCost| vec![regular(a), regular(b)];
    Ok(match &lf.kind {
        Kind::Circuit(op) => {
            use crate::registry::CircuitOp as C;
            let count = |n: usize| i64::try_from(n).map_err(|_| "oversized circuit".to_owned());
            let with_rc = |n, rc| r(ConstCost { range_checks96: rc, ..steps(n) });
            match op {
                C::Modulus => two(steps(6), steps(7)),
                C::Init(_, n) => with_rc(0, count(*n)?),
                C::Input => two(steps(7), steps(7)),
                C::Descriptor(..) => r(steps(6)),
                C::Eval(_, a, m) => {
                    let c = BranchCost::Regular(
                        steps(if *a == 0 { 15 } else { 22 }),
                        Pre::from([(Token::AddMod, count(*a)?), (Token::MulMod, count(*m)?)]),
                    );
                    vec![c.clone(), c]
                }
                C::Output(_) => r(steps(5)),
                C::Failure => with_rc(32, 6),
                C::Verify => with_rc(1, 1),
                C::Compare(1) => zero(),
                C::Compare(_) => two(steps(2), steps(2)),
                C::CompareAll(n) => with_rc(count(2 * n + 1)?, 1),
            }
        }
        Kind::FeltBinOp(op) | Kind::FeltBinOpConst(op, _) => {
            r(steps(if *op == FeltOp::Div { 5 } else { 0 }))
        }
        Kind::FeltIsZero | Kind::UintIsZero => two(steps(1), steps(1)),
        Kind::StoreTemp(t) | Kind::ArrayAppend(t) => r(steps(size(*t)?)),
        Kind::FeltConst(_)
        | Kind::Rename
        | Kind::Drop
        | Kind::Dup
        | Kind::EnableApTracking
        | Kind::DisableApTracking
        | Kind::RevokeApTracking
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
        | Kind::BoundedIntOp(_)
        | Kind::Unbox
        | Kind::Null
        | Kind::NullableFromBox => zero(),
        Kind::Jump | Kind::ArrayNew | Kind::FinalizeLocals | Kind::U128GuaranteeMul => r(steps(1)),
        Kind::BranchAlign => vec![BranchCost::BranchAlign],
        Kind::FunctionCall(f) => {
            vec![BranchCost::Function(steps(2), reg.function_entry(*f).ok_or("unknown function")?)]
        }
        Kind::EnumMatchV2 { boxed, deltas, .. } => match deltas.len() {
            0 => vec![],
            1 => zero(),
            2 => vec![regular(steps(1 + i64::from(*boxed))); 2],
            _ => deltas
                .iter()
                .enumerate()
                .map(|(i, &depth)| {
                    let split_steps = i64::try_from(depth).map_err(|_| "enum match depth")?;
                    Ok(regular(steps(split_steps + 1 + i64::from(i != 0))))
                })
                .collect::<Result<Vec<_>, String>>()?,
        },
        Kind::EnumMatch(_) => match lf.sig.branches.len() {
            0 => vec![],
            1 => zero(),
            2 => two(steps(1), steps(1)),
            n => {
                let mut v = vec![regular(steps(1))];
                v.extend(std::iter::repeat_n(regular(steps(2)), n - 1));
                v
            }
        },
        Kind::UintOverflowingAdd(UintWidth::U128) | Kind::UintOverflowingSub(_) => {
            two(rcs(3, 1), rcs(5, 1))
        }
        Kind::UintOverflowingAdd(_) => two(rcs(4, 1), rcs(5, 1)),
        Kind::UintEq => two(steps(2), steps(3)),
        Kind::UintDivmod(UintWidth::U128) => r(rcs(11, 4)),
        Kind::UintDivmod(_) => r(rcs(7, 3)),
        Kind::U128MulGuaranteeVerify => r(rcs(23, 9)),
        Kind::FeltDowncast(to) => {
            let success = 3 + i64::from(!to.lower.is_zero()) + i64::from(to.upper != u128_bound());
            two(rcs(success, 2), rcs(9 + i64::from(!to.upper.is_zero()), 3))
        }
        Kind::Downcast(to, above, below) => {
            let extra_below = i64::from(!to.lower.is_zero());
            let extra_above = i64::from(!to.upper.is_zero());
            match (above, below) {
                (false, false) => two(ConstCost::default(), ConstCost::default()),
                (true, false) => two(rcs(3, 1), rcs(3 + extra_above, 1)),
                (false, true) => two(rcs(2 + extra_below, 1), rcs(4, 1)),
                (true, true) => two(rcs(4 + extra_below, 2), rcs(5, 1)),
            }
        }
        Kind::WithdrawGas => {
            vec![BranchCost::Withdraw(true, false), BranchCost::Withdraw(false, false)]
        }
        Kind::WithdrawGasAll => {
            vec![BranchCost::Withdraw(true, true), BranchCost::Withdraw(false, true)]
        }
        Kind::RedepositGas => vec![BranchCost::Redeposit],
        Kind::GetBuiltinCosts | Kind::ConstAsBox(..) => r(steps(3)),
        Kind::AllocLocal(t) => r(ConstCost { holes: size(*t)?, ..ConstCost::default() }),
        Kind::StoreLocal(t) => {
            let s = size(*t)?;
            r(ConstCost { steps: s, holes: -s, ..ConstCost::default() })
        }
        Kind::BoundedIntTrim(v) => {
            let c = steps(if v.is_zero() { 1 } else { 2 });
            two(c, c)
        }
        Kind::BoundedIntDivRem(lhs, rhs) => match div_rem_algorithm(lhs, rhs) {
            Some(DivRemAlgorithm::KnownSmallRhs) => r(rcs(7, 3)),
            Some(DivRemAlgorithm::KnownSmallQuotient(_)) => r(rcs(9, 4)),
            Some(DivRemAlgorithm::KnownSmallLhs(_)) => r(rcs(11, 4)),
            None => return Err("bounded_int_div_rem without an algorithm".into()),
        },
        Kind::BoundedIntConstrain(b) => {
            two(rcs(2 + i64::from(*b != u128_bound()), 1), rcs(3 + i64::from(!b.is_zero()), 1))
        }
        Kind::EnumFromBoundedInt(n) => r(steps(i64::from(*n > 2))),
        Kind::SintOverflowing(_, lo, hi) => {
            let h = BigInt::from(1) << 127_u32;
            if *lo == -h.clone() && *hi == h - 1 {
                vec![regular(rcs(4, 1)), regular(rcs(6, 1)), regular(rcs(6, 1))]
            } else {
                vec![regular(rcs(6, 2)), regular(rcs(6, 1)), regular(rcs(6, 1))]
            }
        }
        Kind::SintDiff(_) => two(rcs(3, 1), rcs(5, 1)),
        Kind::Bitwise => vec![builtin(Token::Bitwise, 1, steps(2))],
        Kind::Pedersen => vec![builtin(Token::Pedersen, 1, steps(2))],
        Kind::HadesPermutation => vec![builtin(Token::Poseidon, 1, steps(3))],
        Kind::U256Divmod => r(rcs(26, 6)),
        Kind::U512DivmodU256 => r(rcs(47, 12)),
        Kind::U128sFromFelt => two(rcs(2, 1), rcs(11, 3)),
        Kind::BoolNot => r(steps(1)),
        Kind::ArrayPopFront(_) | Kind::ArrayPopBack(_) => two(steps(2), steps(3)),
        Kind::ArrayGet(t) => {
            let c = rcs(if size(*t)? == 1 { 5 } else { 6 }, 1);
            two(c, c)
        }
        Kind::ArrayLen(t) => r(steps(i64::from(size(*t)? != 1))),
        Kind::ArraySlice(t) => {
            if size(*t)? == 1 {
                two(rcs(5, 1), rcs(7, 1))
            } else {
                two(rcs(7, 1), rcs(8, 1))
            }
        }
        Kind::MatchNullable => two(steps(1), steps(1)),
        Kind::StorageBase => r(rcs(10, 3)),
        Kind::SintTryFromFelt(range) => {
            two(if range.size() == u128_bound() { rcs(3, 1) } else { rcs(5, 2) }, rcs(10, 3))
        }
        Kind::SplitU32 => r(steps(7)),
        Kind::VerifyU32 => r(rcs(3, 2)),
        Kind::IntoBox(t) => r(steps(size(*t)?.max(1))),
        Kind::LocalIntoBox => r(steps(2)),
        Kind::Cheatcode(_) => r(steps(1)),
        Kind::SpanFromTuple(_) => r(steps(0)),
        Kind::TupleFromSpan(_) => two(steps(3), steps(3)),
        Kind::U256Inv => two(rcs(40, 9), rcs(25, 7)),
        Kind::BoolAnd | Kind::StructBoxed(_) => r(steps(0)),
        Kind::BoolOr => r(steps(2)),
        Kind::BoolXor => r(steps(1)),
        Kind::ArrayPopConsume(_) => two(steps(2), steps(3)),
        Kind::UnspentGas => vec![BranchCost::Unspent],
        Kind::ReserveGas => two(rcs(3, 1), rcs(5, 1)),
        Kind::UtilizeGas => zero(),
        Kind::DebugPrint | Kind::Trace(_) => r(steps(1)),
        Kind::UnsafePanic => vec![],
        Kind::EnumBoxed(fields) => match fields.len() {
            0 => vec![],
            1 => zero(),
            2 => two(steps(2), steps(2)),
            n => (0..n).map(|i| regular(steps(if i == 0 { 2 } else { 3 }))).collect(),
        },
        Kind::RangeNew => two(rcs(3, 1), rcs(5, 1)),
        Kind::RangePop => two(steps(2), steps(2)),
        Kind::EcZero | Kind::EcNeg => zero(),
        Kind::EcIsZero => two(steps(1), steps(1)),
        Kind::EcFromX => two(rcs(14, 3), steps(9)),
        Kind::EcAdd => r(steps(10)),
        Kind::Blake(_) => vec![builtin(Token::Blake, 1, steps(0))],
        Kind::QmBinary(_) => r(steps(1)),
        Kind::QmPack => r(steps(6)),
        Kind::QmUnpack => r(rcs(15, 5)),
        Kind::CouponBuy(f) => {
            vec![BranchCost::Function(steps(0), reg.function_entry(*f).ok_or("unknown function")?)]
        }
        Kind::CouponRefund(f) => {
            vec![BranchCost::Refund(reg.function_entry(*f).ok_or("unknown function")?)]
        }
        Kind::CouponCall(_) | Kind::DummyCall(..) => r(steps(2)),
        Kind::WideTryFromFelt(_) => two(rcs(7, 3), rcs(9, 3)),
        Kind::UintSqrt => r(rcs(9, 4)),
        Kind::U256Sqrt => r(rcs(30, 7)),
        Kind::U256IsZero => two(steps(2), steps(2)),
        Kind::UintTryFromFelt(_) => two(rcs(4, 2), rcs(10, 3)),
        Kind::EcTryNew => two(steps(7), steps(7)),
        Kind::EcUnwrap => zero(),
        // Upstream `syscall_cost`: `SYSTEM_CALL_STEPS + 5 + arg_size` on both branches.
        Kind::Syscall(_, _, _, arg_size) => {
            two(steps(100 + 5 + arg_size), steps(100 + 5 + arg_size))
        }
        Kind::ArrayMultiPop(..) => two(rcs(4, 1), rcs(5, 1)),
        Kind::U128ByteReverse => vec![builtin(Token::Bitwise, 4, steps(24))],
        Kind::EcStateInit => r(steps(7)),
        Kind::EcStateAddMul => vec![builtin(Token::EcOp, 1, steps(5))],
        Kind::EcStateFinalize => two(steps(12), steps(6)),
        // Upstream `core_libfunc_cost_base` with `SEGMENT_ARENA_ALLOCATION_COST` (8 steps),
        // `DICT_SQUASH_FIXED_COST` (57 steps, 3 range checks) and `DICT_SQUASH_UNIQUE_KEY_COST`
        // (46 steps, 6 range checks).
        Kind::DictNew => r(steps(9 + 8)),
        Kind::DictSquash => r(rcs(57, 3)),
        Kind::DictEntryGet => r(rcs(1 + 46, 6)),
        Kind::DictEntryFinalize => r(steps(1)),
    })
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
struct Pre([i64; PRECOST_TOKENS.len()]);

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
        let mut declarations = BTreeMap::new();
        let empty: Rc<[BranchCost]> = Rc::from([]);
        let mut targets = Edges::new(n);
        for (i, st) in prog.statements.iter().enumerate() {
            match st {
                Statement::Return(_) => {
                    costs.push(Rc::clone(&empty));
                    targets.push([]);
                }
                Statement::Invoke(inv) => {
                    let cs = match declarations.entry(inv.libfunc) {
                        Entry::Occupied(e) => Rc::clone(e.get()),
                        Entry::Vacant(e) => {
                            let lf = reg
                                .libfunc(inv.libfunc)
                                .ok_or_else(|| format!("unknown libfunc at statement {i}"))?;
                            let table: Rc<[BranchCost]> = libfunc_costs(reg, lf)?.into();
                            Rc::clone(e.insert(table))
                        }
                    };
                    if cs.len() != inv.branches.len() {
                        return Err(format!("gas branch count mismatch at statement {i}"));
                    }
                    costs.push(cs);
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
        use super::{
            BranchCost, GasGraph, Post, PostContext, PreContext, check_wallets, regular, steps,
        };
        use std::collections::BTreeMap;
        use std::rc::Rc;
        // Split, burn a different amount on each branch, then rejoin.
        let graph = GasGraph {
            costs: vec![
                Rc::from([regular(steps(0)), regular(steps(1))]),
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
