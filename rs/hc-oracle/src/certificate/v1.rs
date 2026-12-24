//! The oracle's `hc-cert/sierra-casm/v1` certificate (docs/spec/04-certificates.md §4.2).
//!
//! What `hc-check sierra-casm` reads: per function, the parameter references at entry; per
//! statement, its first word, the registry implementation the checker will re-derive, each
//! branch's ap change and output references, and the soundness lemma each hint cites. Everything
//! else (instances, jump targets, environments) the checker recomputes.
//!
//! Sources in upstream (paths relative to the crate root in the cargo registry):
//! - statement layout and references:
//!   `cairo-lang-sierra-to-casm-2.22.0/src/compiler.rs` (`SierraStatementDebugInfo`,
//!   `StatementKindDebugInfo::Invoke`, `result_branch_changes`);
//! - reference expressions: `cairo-lang-casm-2.22.0/src/cell_expression.rs`;
//! - parameter sizes: `cairo-lang-runnable-utils-2.22.0/src/builder.rs` (`type_size`).
//!
//! Which statements are claimed, under which implementation name and citing which lemma, follows
//! the documented rules of docs/spec/04-certificates.md §4.2.1, with upstream's type sizes
//! (`cairo-lang-sierra-type-size-2.22.0`, the table `spec/HairyCairoSpec/Sierra/TypeSize.lean`
//! restates). `hs/hc-cert` produces the same bytes from the Haskell compiler's
//! own data. Two claim tables ([`Claims`]):
//! - [`Claims::Baseline`]: the §4.2.1 table every producer shares; [`sierra_casm`] uses it, and
//!   `hc-conform differential` compares its bytes.
//! - [`Claims::Registry`]: every statement the checker's registry certifies (its `families`
//!   table, docs/spec/04 §4.2.1), the entry table
//!   (`functions[i].entry_pc`). The gas libfuncs are claimed only in their constant-cost form
//!   (no builtin cost token charged); their amounts come from upstream's gas metadata
//!   (`hc-oracle gas-meta`), which only the verifier gives the checker (`hc-check --meta`): the
//!   certificate never names it (review 3 finding 2).

use std::collections::BTreeMap;

use anyhow::{Result, anyhow, ensure};
use cairo_lang_casm::ap_change::ApChange;
use cairo_lang_casm::cell_expression::{CellExpression, CellOperator};
use cairo_lang_casm::operand::{CellRef, DerefOrImmediate, Register};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_sierra::extensions::core::{CoreLibfunc, CoreType};
use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{
    ConcreteLibfuncLongId, ConcreteTypeLongId, GenericArg, Program, Statement, StatementIdx,
};
use cairo_lang_sierra::program_registry::ProgramRegistry;
use cairo_lang_sierra_to_casm::compiler::{SierraStatementDebugInfo, StatementKindDebugInfo};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_sierra_to_casm::references::ReferenceExpression;
use cairo_lang_sierra_type_size::{TypeSizeMap, get_type_size_map};
use serde_json::{Value, json};

/// Format tag of the certificate this module emits.
pub const FORMAT: &str = "hc-cert/sierra-casm/v1";

/// Where the certificate says its programs are, relative to itself (`hc-check <cert>`).
pub const INPUTS: [(&str, &str); 2] =
    [("sierra", "program.sierra.json"), ("casm", "program.casm.json")];

/// Which statements a certificate claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claims {
    /// The §4.2.1 table shared by every producer (the differential's contract).
    Baseline,
    /// Every statement the checker's registry certifies, with the entry table.
    Registry,
}

/// Fully qualified soundness lemma of each implementation: the registry's `Impl.lemmaName`, from
/// the shared table ([`hc_core::claims`]). A [`Claims::Baseline`] certificate claims only
/// baseline implementations, so one table serves both claim sets.
fn lemma(_claims: Claims, implementation: &str) -> Option<&'static str> {
    hc_core::claims::lemma(implementation)
}

/// The type declarations of a program, by id, with upstream's sizes
/// (`cairo-lang-sierra-type-size-2.22.0/src/lib.rs`, `get_type_size_map`).
struct Types<'a> {
    declarations: BTreeMap<u64, &'a ConcreteTypeLongId>,
    sizes: TypeSizeMap,
}

impl<'a> Types<'a> {
    fn new(program: &'a Program) -> Result<Self> {
        let registry = ProgramRegistry::<CoreType, CoreLibfunc>::new(program)?;
        Ok(Self {
            declarations: program.type_declarations.iter().map(|d| (d.id.id, &d.long_id)).collect(),
            sizes: get_type_size_map(program, &registry)?,
        })
    }

    fn get(&self, ty: &ConcreteTypeId) -> Option<&'a ConcreteTypeLongId> {
        self.declarations.get(&ty.id).copied()
    }

    /// Upstream's size of `ty`, or `None` where upstream gives it none.
    fn size(&self, ty: &ConcreteTypeId) -> Option<usize> {
        self.sizes.get(ty).and_then(|&s| usize::try_from(s).ok())
    }
}

fn type_arg(arg: &GenericArg) -> Option<&ConcreteTypeId> {
    match arg {
        GenericArg::Type(t) => Some(t),
        _ => None,
    }
}

fn value_arg(arg: &GenericArg) -> Option<&num_bigint::BigInt> {
    match arg {
        GenericArg::Value(v) => Some(v),
        _ => None,
    }
}

fn enum_variants(types: &Types<'_>, ty: &ConcreteTypeId) -> Option<Vec<usize>> {
    let long = types.get(ty)?;
    if long.generic_id.0 != "Enum" {
        return None;
    }
    long.generic_args.iter().skip(1).map(|m| types.size(type_arg(m)?)).collect()
}

/// Match exactly Box? Snapshot? Enum, with known sizes for every field.
fn v2_variants(types: &Types<'_>, args: &[GenericArg]) -> Option<usize> {
    let [arg] = args else { return None };
    let mut ty = type_arg(arg)?;
    for wrapper in ["Box", "Snapshot"] {
        let long = types.get(ty)?;
        if long.generic_id.0 == wrapper {
            let [GenericArg::Type(inner)] = long.generic_args.as_slice() else { return None };
            ty = inner;
        }
    }
    let long = types.get(ty)?;
    matches!(long.generic_args.first(), Some(GenericArg::UserType(_))).then_some(())?;
    Some(enum_variants(types, ty)?.len())
}

/// The implementation a certificate claims for a libfunc (docs/spec/04 §4.2.1), or `None`.
fn implementation(types: &Types<'_>, libfunc: &ConcreteLibfuncLongId) -> Option<&'static str> {
    let generic = libfunc.generic_id.0.as_str();
    let args = &libfunc.generic_args;
    let width = generic.split('_').next().unwrap_or_default();
    let small = ["u8", "u16", "u32", "u64"].contains(&width);
    let unsigned = small || width == "u128";
    Some(match generic {
        "felt252_add" | "felt252_sub" | "felt252_mul" => "felt252_binop",
        "felt252_const" => {
            args.first().and_then(value_arg)?;
            "const"
        }
        "const_as_immediate" => {
            let c = types.get(args.first().and_then(type_arg)?)?;
            let [inner, value] = c.generic_args.as_slice() else { return None };
            if c.generic_id.0 != "Const" || types.size(type_arg(inner)?) != Some(1) {
                return None;
            }
            value_arg(value)?;
            "const"
        }
        "rename" => "rename",
        "dup" => "dup",
        "drop" => "drop",
        "store_temp" => "store_temp",
        "jump" => "jump",
        "branch_align" => "branch_align",
        "felt252_is_zero" => "felt252_is_zero",
        "u128_overflowing_add" => "u128_overflowing_add",
        g if small && g.ends_with("_overflowing_add") => "small_overflowing_add",
        g if unsigned && g.ends_with("_overflowing_sub") => "overflowing_sub",
        g if unsigned && g.ends_with("_eq") && g == format!("{width}_eq") => "uint_eq",
        "enum_init" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            let index = usize::try_from(args.get(1).and_then(value_arg)?).ok()?;
            if sizes.len() > 2 || index >= sizes.len() {
                return None;
            }
            "enum_init"
        }
        "enum_match" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            if sizes.len() != 2 {
                return None;
            }
            "enum_match"
        }
        "function_call" => "function_call",
        _ => return None,
    })
}

/// Validate the source-level provenance of a legacy empty match.
fn empty_arm(program: &Program, idx: usize) -> Option<bool> {
    use cairo_lang_sierra::program::BranchTarget;
    let entries = program.funcs.iter().map(|f| f.entry_point.0);
    let edges = program.statements.iter().enumerate().flat_map(|(i, s)| {
        let branches = match s {
            Statement::Invocation(inv) => inv.branches.as_slice(),
            Statement::Return(_) => &[],
        };
        branches.iter().enumerate().map(move |(k, b)| {
            (
                i,
                k,
                match b.target {
                    BranchTarget::Fallthrough => i + 1,
                    BranchTarget::Statement(StatementIdx(j)) => j,
                },
            )
        })
    });
    let at = |i: usize| {
        let Statement::Invocation(inv) = program.statements.get(i)? else { return None };
        let long = &program.libfunc_declarations.iter().find(|d| d.id == inv.libfunc_id)?.long_id;
        Some((inv, long.generic_id.0.as_str(), long.generic_args.as_slice()))
    };
    let (child, "enum_match", [GenericArg::Type(ty)]) = at(idx)? else { return None };
    let [x] = child.args.as_slice() else { return None };
    if !child.branches.is_empty() {
        return None;
    }
    let step = |i| {
        let (inv, generic, args) = at(i)?;
        let [next] = inv.branches.as_slice() else { return None };
        if !matches!(next.target, BranchTarget::Fallthrough)
            || inv.args.contains(x)
            || next.results.contains(x)
            || (generic == "branch_align"
                && !(args.is_empty() && inv.args.is_empty() && next.results.is_empty()))
        {
            return None;
        }
        Some(generic)
    };
    let origin = hc_core::claims::empty_path(idx, &entries, &edges, step)?;
    let hc_core::claims::EmptyOrigin::Carrier(parent, arm) = origin else {
        let mut funcs = program.funcs.iter().filter(|f| f.entry_point.0 == idx);
        let mut params = funcs.next()?.params.iter().filter(|p| p.id == *x);
        return Some(funcs.next().is_none() && params.next()?.ty == *ty && params.next().is_none());
    };
    let (outer, "enum_match" | "enum_snapshot_match", [GenericArg::Type(carrier)]) = at(parent)?
    else {
        return None;
    };
    let long = &program.type_declarations.iter().find(|d| d.id == *carrier)?.long_id;
    let [GenericArg::UserType(_), fields @ ..] = long.generic_args.as_slice() else { return None };
    Some(
        long.generic_id.0 == "Enum"
            && outer.args.len() == 1
            && (1..=127).contains(&fields.len())
            && fields.len() == outer.branches.len()
            && matches!(fields.get(arm), Some(GenericArg::Type(field)) if field == ty)
            && outer.branches.get(arm)?.results == child.args,
    )
}

/// Accept only the exact three-statement verifier, including argument order
/// and the checker's mandatory RC store and return.
fn product_call(program: &Program, args: &[GenericArg]) -> Option<bool> {
    let [GenericArg::UserFunc(id)] = args else { return None };
    let function = program.funcs.iter().find(|function| function.id == *id)?;
    let [first, second] = function.params.as_slice() else { return None };
    let (rc_param, rc, token_param, token) = (&first.id, &first.ty, &second.id, &second.ty);
    let entry = function.entry_point.0;
    let name = |ty| {
        let ty = &program.type_declarations.iter().find(|d| &d.id == ty)?.long_id;
        ty.generic_args.is_empty().then_some(ty.generic_id.0.as_str())
    };
    if rc_param == token_param
        || function.signature.ret_types.as_slice() != std::slice::from_ref(rc)
        || name(rc)? != "RangeCheck"
        || name(token)? != "U128MulGuarantee"
    {
        return None;
    }
    let at = |i: usize| {
        let Statement::Invocation(inv) = program.statements.get(i)? else { return None };
        let [branch] = inv.branches.as_slice() else { return None };
        let long = &program.libfunc_declarations.iter().find(|d| d.id == inv.libfunc_id)?.long_id;
        matches!(branch.target, cairo_lang_sierra::program::BranchTarget::Fallthrough).then_some((
            long.generic_id.0.as_str(),
            long.generic_args.as_slice(),
            inv.args.as_slice(),
            branch.results.as_slice(),
        ))
    };
    let ("u128_mul_guarantee_verify", [], [rc_arg, token_arg], [verified]) = at(entry)? else {
        return None;
    };
    let ("store_temp", [GenericArg::Type(saved)], [source], [stored]) = at(entry + 1)? else {
        return None;
    };
    let Statement::Return(out) = program.statements.get(entry + 2)? else { return None };
    Some(
        rc_arg == rc_param
            && token_arg == token_param
            && source == verified
            && saved == rc
            && out.as_slice() == std::slice::from_ref(stored),
    )
}

fn tuple_step(
    program: &Program,
    types: &Types<'_>,
    i: usize,
) -> Option<hc_core::claims::TupleStep> {
    use hc_core::claims::{TupleOp, TupleStep};
    let invocation = match program.statements.get(i)? {
        Statement::Return(xs) => {
            return Some(TupleStep(TupleOp::Return, xs.iter().map(|v| v.id).collect(), vec![]));
        }
        Statement::Invocation(inv) => inv,
    };
    let [branch] = invocation.branches.as_slice() else { return None };
    if !matches!(branch.target, cairo_lang_sierra::program::BranchTarget::Fallthrough) {
        return None;
    }
    let long =
        &program.libfunc_declarations.iter().find(|d| d.id == invocation.libfunc_id)?.long_id;
    let op = match (long.generic_id.0.as_str(), long.generic_args.as_slice()) {
        ("store_temp", [GenericArg::Type(ty)]) => TupleOp::Save(ty.id),
        ("struct_construct", [GenericArg::Type(ty)]) => TupleOp::Pack(ty.id),
        ("struct_deconstruct", [GenericArg::Type(ty)]) => {
            let members = types.get(ty)?;
            if members.generic_id.0 != "Struct" {
                return None;
            }
            TupleOp::Unpack(
                members
                    .generic_args
                    .iter()
                    .skip(1)
                    .map(|a| types.size(type_arg(a)?))
                    .collect::<Option<_>>()?,
            )
        }
        ("drop", [GenericArg::Type(_)]) => TupleOp::Drop,
        ("u128_mul_guarantee_verify", []) => TupleOp::Verify,
        ("function_call", [GenericArg::UserFunc(id)]) => {
            let function = program.funcs.iter().find(|f| f.id == *id)?;
            let signature = || {
                let [rc, pair] = function.params.as_slice() else { return None };
                let ty = types.get(&pair.ty)?;
                let [_, GenericArg::Type(first), GenericArg::Type(second)] =
                    ty.generic_args.as_slice()
                else {
                    return None;
                };
                let pointer = types.get(&rc.ty)?;
                let token = types.get(first)?;
                (function.signature.ret_types.as_slice() == std::slice::from_ref(&rc.ty)
                    && ty.generic_id.0 == "Struct"
                    && first == second
                    && pointer.generic_id.0 == "RangeCheck"
                    && pointer.generic_args.is_empty()
                    && token.generic_id.0 == "U128MulGuarantee"
                    && token.generic_args.is_empty())
                .then_some((rc.ty.id, pair.ty.id))
            };
            TupleOp::Call(
                function.entry_point.0,
                function.params.iter().map(|p| p.id.id).collect(),
                signature(),
            )
        }
        _ => return None,
    };
    Some(TupleStep(
        op,
        invocation.args.iter().map(|v| v.id).collect(),
        branch.results.iter().map(|v| v.id).collect(),
    ))
}

/// Supply consecutive fallthrough statements to the shared guarantee checker.
fn paired(program: &Program, types: &Types<'_>, idx: usize, name: &str) -> bool {
    use hc_core::claims::Consumer;
    if name == "enum_match_empty" {
        return empty_arm(program, idx).unwrap_or(false);
    }
    let at = |i: usize| {
        let Statement::Invocation(inv) = program.statements.get(i)? else { return None };
        let [br] = inv.branches.as_slice() else { return None };
        matches!(br.target, cairo_lang_sierra::program::BranchTarget::Fallthrough)
            .then_some((inv, br.results.as_slice()))
    };
    let step = |i| {
        let (inv, outputs) = at(i)?;
        let long = &program.libfunc_declarations.iter().find(|d| d.id == inv.libfunc_id)?.long_id;
        let (id, args) = (long.generic_id.0.as_str(), long.generic_args.as_slice());
        match (id, args, inv.args.as_slice(), outputs) {
            ("branch_align", [], [], []) => Some(Consumer::Align),
            ("drop", _, [x], []) => Some(Consumer::Drop(x)),
            ("store_temp", [GenericArg::Type(_)], [x], [y]) if x == y => Some(Consumer::Save(x)),
            ("function_call", _, [r, t], [w]) if product_call(program, args)? => {
                Some(Consumer::Product(r, t, w))
            }
            ("store_temp", [GenericArg::Type(_)], [x], [y]) | ("redeposit_gas", [], [x], [y]) => {
                Some(Consumer::Unary(x, y))
            }
            ("u128_mul_guarantee_verify", [], [r, t], [w]) => Some(Consumer::Product(r, t, w)),
            (
                "bounded_int_guarantee_verify",
                [GenericArg::Value(lo), GenericArg::Value(hi)],
                [r, t],
                [w],
            ) if *lo == num_bigint::BigInt::from(0)
                && *hi == num_bigint::BigInt::from(u32::MAX) =>
            {
                Some(Consumer::Word(r, t, w))
            }
            _ => None,
        }
    };
    if name == "u256_guarantee_inv_mod_n" {
        let Some(Statement::Invocation(producer)) = program.statements.get(idx) else {
            return false;
        };
        let [yes, no] = producer.branches.as_slice() else { return false };
        let (
            cairo_lang_sierra::program::BranchTarget::Fallthrough,
            cairo_lang_sierra::program::BranchTarget::Statement(StatementIdx(j)),
        ) = (&yes.target, &no.target)
        else {
            return false;
        };
        return hc_core::claims::paired_inverse(
            (idx + 1, &yes.results),
            (*j, &no.results),
            step,
            |site, tokens| {
                let [first, second] = tokens else { return false };
                hc_core::claims::tuple_products(site, [first.id, second.id], |i| {
                    tuple_step(program, types, i)
                }) == Some(true)
            },
        );
    }
    hc_core::claims::paired(name, at(idx).map(|(_, xs)| xs), |delta| step(idx + delta))
}

/// Adapt Sierra into the shared, source-only boxed word checker.
fn boxed_words(program: &Program, sites: &[usize]) -> bool {
    use cairo_lang_sierra::program::BranchTarget;
    use hc_core::claims::MessageStep::{Branch, Call, Invoke, Return};
    let entries = program.funcs.iter().map(|f| f.entry_point.0).collect::<Vec<_>>();
    let steps = program
        .statements
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let inv = match s {
                Statement::Return(xs) => return Some(Return(xs.as_slice())),
                Statement::Invocation(inv) => inv,
            };
            let long =
                &program.libfunc_declarations.iter().find(|d| d.id == inv.libfunc_id)?.long_id;
            let name = long.generic_id.0.as_str();
            if let [branch] = inv.branches.as_slice()
                && matches!(branch.target, BranchTarget::Fallthrough)
            {
                if matches!(name, "function_call" | "coupon_call" | "dummy_function_call") {
                    let GenericArg::UserFunc(id) = long.generic_args.first()? else { return None };
                    let f = program.funcs.iter().find(|f| f.id == *id)?;
                    return Some(Call(f.entry_point.0, branch.results.as_slice()));
                }
                return Some(Invoke(name, inv.args.as_slice(), branch.results.as_slice()));
            }
            let targets = inv
                .branches
                .iter()
                .map(|b| match b.target {
                    BranchTarget::Fallthrough => i + 1,
                    BranchTarget::Statement(StatementIdx(j)) => j,
                })
                .collect();
            Some(Branch(targets))
        })
        .collect::<Option<Vec<_>>>();
    steps.is_some_and(|steps| hc_core::claims::boxed_words(sites, &entries, &steps))
}

/// A dummy declaration is for size estimation. Claim only the subcase
/// that also describes the real target signature and ap change.
fn registry_call(
    prog: &Program,
    builder: &RunnableBuilder,
    long: &ConcreteLibfuncLongId,
) -> Option<&'static str> {
    match (long.generic_id.0.as_str(), long.generic_args.as_slice()) {
        ("coupon_call", [GenericArg::UserFunc(_)]) => Some("coupon_call"),
        (
            "dummy_function_call",
            [GenericArg::UserFunc(id), GenericArg::Value(flag), types @ ..],
        ) => {
            let f = prog.funcs.iter().find(|f| f.id == *id)?;
            if flag == &num_bigint::BigInt::default()
                && builder.metadata().ap_change_info.function_ap_change.get(id) != Some(&0)
            {
                return None;
            }
            let expected =
                [&f.signature.param_types, &f.signature.ret_types].into_iter().flat_map(|ts| {
                    std::iter::once(GenericArg::Value(ts.len().into()))
                        .chain(ts.iter().cloned().map(GenericArg::Type))
                });
            expected.eq(types.iter().cloned()).then_some("dummy_function_call")
        }
        _ => None,
    }
}

/// Constraining a nonzero integer tests the same field value.
fn constraint_range(
    types: &Types<'_>,
    t: &ConcreteTypeId,
) -> Option<(num_bigint::BigInt, num_bigint::BigInt)> {
    let decl = types.get(t)?;
    let inner = match (decl.generic_id.0.as_str(), decl.generic_args.as_slice()) {
        ("NonZero", [GenericArg::Type(inner)]) => inner,
        _ => t,
    };
    range_of(types, inner)
}

/// The registry entries beyond the §4.2.1 baseline: the checker's `families`, from
/// the table every producer shares ([`hc_core::claims`]). A `fixed` family is claimed outright, so a new
/// registry entry of that kind is claimed as soon as its row is added; the other kinds
/// re-derive an amount from the declaration and are claimed when it can be derived here too (the
/// baseline kinds are [`implementation`]'s). `cost_table`: the statement charges a builtin cost
/// token, so use the implementation that reads the runtime price table.
fn registry_only(
    types: &Types<'_>,
    libfunc: &ConcreteLibfuncLongId,
    cost_table: bool,
) -> Option<&'static str> {
    let (kind, name) = hc_core::claims::family(libfunc.generic_id.0.as_str())?;
    let args = &libfunc.generic_args;
    let claimable = match kind {
        "noArgs" | "signedOverflow" | "withdrawGasAll" | "getBuiltinCosts" => args.is_empty(),
        "feltConst" | "feltOpConst" => args.first().and_then(value_arg).is_some(),
        "circuit" => match args.as_slice() {
            [GenericArg::Type(_), GenericArg::Type(_)] => name == "get_circuit_output",
            [GenericArg::Type(_)] => name != "get_circuit_output",
            _ => false,
        },
        "limbCount" => {
            let [GenericArg::Value(n)] = args.as_slice() else { return None };
            let min = if name.ends_with("_v2") { 1 } else { 2 };
            (min..=4).contains(&usize::try_from(n).ok()?)
        }
        "traceFlag" | "cheatcodeSelector" => matches!(args.as_slice(), [GenericArg::Value(_)]),
        "structDeconstruct" => {
            let s = types.get(args.first().and_then(type_arg)?)?;
            s.generic_id.0 == "Struct"
                && s.generic_args
                    .iter()
                    .skip(1)
                    .all(|m| type_arg(m).and_then(|t| types.size(t)).is_some())
        }
        // Locals, unbox and array pops require a known size for the first type argument.
        "localBox" => types.size(args.first().and_then(type_arg)?)? > 0,
        "positiveSize" => args.len() == 1 && types.size(args.first().and_then(type_arg)?)? > 0,
        "allocLocal" | "elemSize" => types.size(args.first().and_then(type_arg)?).is_some(),
        // Dictionary values occupy a single cell.
        "unitElem" => types.size(args.first().and_then(type_arg)?) == Some(1),
        "withdrawGas" if cost_table => return Some("withdraw_gas_priced"),
        "redepositGas" | "unspentGas" if cost_table => return Some("priced_refund"),
        "fixed" | "finalizeLocals" | "qmConst" | "redepositGas" | "withdrawGas" | "unspentGas" => {
            true
        }
        // A constant of one or more cells (the checker's `constCells`): `NonZero` of one, a
        // struct of them, or one cell. The plain one-cell form is the baseline's.
        "constAsImmediate" | "staticBox" => {
            const_cells(types, args.first().and_then(type_arg)?, 8).is_some()
        }
        // More than two variants (`build_enum_match_long`, selector `2 (n - k) - 1`); the
        // checker bounds the table at 127 variants. Up to two variants is the baseline's.
        "enumInit" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            let index = usize::try_from(args.get(1).and_then(value_arg)?).ok()?;
            sizes.len() > 2 && sizes.len() <= 127 && index < sizes.len()
        }
        "enumMatchV2" => v2_variants(types, args)? < 1 << 30,
        "boxedEnum" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            !sizes.is_empty() && sizes.len() <= 127
        }
        "enumMatch" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            if sizes.is_empty() {
                return Some("enum_match_empty");
            }
            if sizes.len() == 1 {
                return Some("enum_match_single");
            }
            if sizes.len() == 2 {
                return Some(name);
            }
            if sizes.len() < 2 || sizes.len() > 127 {
                return None;
            }
            return Some("enum_match_long");
        }
        "indexEnum" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            args.len() == 1
                && !sizes.is_empty()
                && sizes.len() <= 127
                && sizes.iter().all(|n| *n == 0)
        }
        "constrainInt" => {
            let [GenericArg::Type(t), GenericArg::Value(boundary)] = args.as_slice() else {
                return None;
            };
            let (lo, hi) = constraint_range(types, t)?;
            let bound = num_bigint::BigInt::from(1) << 128_u32;
            lo >= -&bound && lo < *boundary && *boundary < hi && hi <= bound
        }
        "verifyU32" => {
            matches!(args.as_slice(), [GenericArg::Value(lo), GenericArg::Value(hi)]
                if *lo == num_bigint::BigInt::from(0) && *hi == num_bigint::BigInt::from(u32::MAX))
        }
        "boundedDiv" => return division_claim(types, args, name),
        "trim" => {
            let [t] = args.as_slice() else { return None };
            range_of(types, type_arg(t)?).is_some()
        }
        "downcast" => return downcast_claim(types, args, name),
        _ => false,
    };
    claimable.then_some(name)
}

/// Select the number of checks by the exact Sierra intervals. The checked
/// builder derives the actual quotient or square-root limit independently.
fn division_claim(
    types: &Types<'_>,
    args: &[GenericArg],
    name: &'static str,
) -> Option<&'static str> {
    use num_bigint::BigInt;
    let [GenericArg::Type(lhs), GenericArg::Type(rhs)] = args else { return None };
    let (lo, hi) = range_of(types, lhs)?;
    let (min, end) = range_of(types, rhs)?;
    let factor = BigInt::from(hc_core::claims::DIV_FACTOR_LIMIT);
    let range = BigInt::from(1) << 128_u32;
    let first = min.clone().max(BigInt::from(1));
    if lo < BigInt::from(0)
        || lo >= hi
        || hi > &factor * &range + 1
        || min < BigInt::from(0)
        || min >= end
        || end > &range + 1
        || hi > &first * &range
    {
        return None;
    }
    if end <= factor {
        Some(name)
    } else {
        (hi <= &first * &factor || hi <= &factor * &factor).then_some("bounded_div_rem_four")
    }
}

/// Derive the number and direction of checked bounds from Sierra's two ranges.
fn downcast_claim(
    types: &Types<'_>,
    args: &[GenericArg],
    name: &'static str,
) -> Option<&'static str> {
    let [src, dst] = args else { return None };
    let (src, dst) = (type_arg(src)?, type_arg(dst)?);
    let (tl, tu) = range_of(types, dst)?;
    let from = types.get(src)?;
    if from.generic_id.0 == "felt252" && from.generic_args.is_empty() {
        return (tl < tu && &tu - &tl < hc_core::claims::FIELD_CAST_LIMIT.into())
            .then_some("downcast_field");
    }
    let (fl, fu) = range_of(types, src)?;
    let bound = num_bigint::BigInt::from(1) << 128_u32;
    let zero = num_bigint::BigInt::from(0);
    if fl >= -&bound && fl < tl && tl < tu && tu > zero && tu < fu && fu <= bound {
        return Some("downcast_both");
    }
    if fl >= -&bound && fl < zero && tl == zero && fu > zero && fu <= tu && tu <= bound {
        return Some("downcast_nonnegative");
    }
    if fl > zero && fl == tl && tl < tu && tu < fu && fu <= bound {
        return Some("downcast_positive");
    }
    (fl == zero && tl <= zero && tu > zero && fu <= bound && tu < bound && (tu < fu || src == dst))
        .then_some(name)
}

/// The number of cells of a constant type as the checker derives them (`Sierra.constCells`):
/// `Const<T, c>` with `T` of one cell, `Const<NonZero<T>, C>`, `Const<S, C0, .., Ck>` for a struct
/// `S`; the cells must add up to the type's size.
fn const_cells(types: &Types<'_>, c: &ConcreteTypeId, fuel: u32) -> Option<usize> {
    if fuel == 0 {
        return None;
    }
    let cd = types.get(c)?;
    if cd.generic_id.0 != "Const" {
        return None;
    }
    let (ty, rest) = cd.generic_args.split_first()?;
    let ty = type_arg(ty)?;
    let td = types.get(ty)?;
    let n = match (td.generic_id.0.as_str(), rest) {
        ("EcPoint", [x, y]) if value_arg(x).is_some() && value_arg(y).is_some() => 2,
        ("NonZero", [a]) => const_cells(types, type_arg(a)?, fuel - 1)?,
        ("Enum", [i, a]) => {
            let index = usize::try_from(value_arg(i)?).ok()?;
            let sizes = enum_variants(types, ty)?;
            let payload = const_cells(types, type_arg(a)?, fuel - 1)?;
            if sizes.len() > 127 || payload != *sizes.get(index)? {
                return None;
            }
            1 + sizes.into_iter().max()?
        }
        ("Struct", members) => members
            .iter()
            .map(|a| const_cells(types, type_arg(a)?, fuel - 1))
            .sum::<Option<usize>>()?,
        (_, [a]) => {
            value_arg(a)?;
            if types.size(ty) != Some(1) {
                return None;
            }
            1
        }
        _ => return None,
    };
    (types.size(ty) == Some(n)).then_some(n)
}

/// Upstream's `Range::from_type_info`, half-open, for signed and unsigned integers and `BoundedInt` (the
/// checker's `Sierra.rangeOf`).
fn range_of(
    types: &Types<'_>,
    ty: &ConcreteTypeId,
) -> Option<(num_bigint::BigInt, num_bigint::BigInt)> {
    use num_bigint::BigInt;
    let long = types.get(ty)?;
    let bits = match (long.generic_id.0.as_str(), long.generic_args.as_slice()) {
        ("u8", []) => 8,
        ("u16", []) => 16,
        ("u32", []) => 32,
        ("u64", []) => 64,
        ("u128", []) => 128,
        ("i8", []) => return Some((-(BigInt::from(1) << 7usize), BigInt::from(1) << 7usize)),
        ("i16", []) => return Some((-(BigInt::from(1) << 15usize), BigInt::from(1) << 15usize)),
        ("i32", []) => return Some((-(BigInt::from(1) << 31usize), BigInt::from(1) << 31usize)),
        ("i64", []) => return Some((-(BigInt::from(1) << 63usize), BigInt::from(1) << 63usize)),
        ("i128", []) => return Some((-(BigInt::from(1) << 127usize), BigInt::from(1) << 127usize)),
        ("BoundedInt", [lo, hi]) => {
            return Some((value_arg(lo)?.clone(), value_arg(hi)? + 1));
        }
        _ => return None,
    };
    Some((BigInt::from(0), BigInt::from(1) << bits))
}

fn cell(c: CellRef) -> Value {
    let reg = if c.register == Register::AP { "ap" } else { "fp" };
    json!({ "reg": reg, "off": c.offset })
}

fn cell_expression(e: &CellExpression) -> Value {
    match e {
        CellExpression::Deref(c) => json!({ "deref": cell(*c) }),
        CellExpression::DoubleDeref(c, k) => json!({ "double_deref": [cell(*c), k] }),
        CellExpression::Immediate(v) => json!({ "imm": v.to_string() }),
        CellExpression::BinOp { op, a, b } => {
            let op = match op {
                CellOperator::Add => "add",
                CellOperator::Sub => "sub",
                CellOperator::Mul => "mul",
                CellOperator::Div => "div",
            };
            let b = match b {
                DerefOrImmediate::Deref(c) => json!({ "deref": cell(*c) }),
                DerefOrImmediate::Immediate(v) => json!({ "imm": v.value.to_string() }),
            };
            json!({ "binop": { "op": op, "a": cell(*a), "b": b } })
        }
    }
}

fn reference(r: &ReferenceExpression) -> Value {
    Value::Array(r.cells.iter().map(cell_expression).collect())
}

fn ap_change(change: ApChange) -> Value {
    match change {
        ApChange::Known(n) => json!(n),
        ApChange::Unknown => json!("unknown"),
    }
}

/// Upstream's size of every sized type of `program`: type id (decimal) to cells. The checker's
/// table (`spec/HairyCairoSpec/Sierra/TypeSize.lean`) is compared with this on the corpus
/// (`tools/check_type_sizes.py`).
pub fn type_sizes(program: &Program) -> Result<Value> {
    let types = Types::new(program)?;
    Ok(Value::Object(
        program
            .type_declarations
            .iter()
            .filter_map(|d| Some((d.id.id.to_string(), json!(types.size(&d.id)?))))
            .collect(),
    ))
}

/// Per function: the parameter references at entry and, under [`Claims::Registry`], the pc of
/// its entry statement.
fn functions(
    program: &Program,
    builder: &RunnableBuilder,
    info: &[SierraStatementDebugInfo],
    claims: Claims,
) -> Result<Vec<Value>> {
    program
        .funcs
        .iter()
        .map(|function| {
            let sizes: Vec<i16> =
                function.params.iter().map(|p| builder.type_size(&p.ty)).collect();
            let mut offset = -sizes.iter().sum::<i16>() - 2;
            let params: Vec<Value> = sizes
                .iter()
                .map(|&size| {
                    let cells = (offset..offset + size)
                        .map(|off| json!({ "deref": { "reg": "fp", "off": off } }))
                        .collect();
                    offset += size;
                    Value::Array(cells)
                })
                .collect();
            let mut entry = json!({ "params": params });
            if claims == Claims::Registry {
                let start = info
                    .get(function.entry_point.0)
                    .ok_or_else(|| anyhow!("function {}: no entry statement", function.id))?;
                entry["entry_pc"] = json!(start.start_offset);
            }
            Ok(entry)
        })
        .collect()
}

/// Builds the v1 certificate of `program` under [`Claims::Baseline`] (canonicalise with
/// `hc_core::to_canonical`).
pub fn sierra_casm(program: &Program) -> Result<Value> {
    sierra_casm_with(program, Claims::Baseline)
}

/// Builds the v1 certificate of `program` under `claims` (canonicalise with
/// `hc_core::to_canonical`).
pub fn sierra_casm_with(program: &Program, claims: Claims) -> Result<Value> {
    sierra_casm_config(program, claims, MetadataComputationConfig::default())
}

/// Reject baseline claims even for an unused extension declaration.
fn check_profile(program: &Program, claims: Claims) -> Result<()> {
    if program.libfunc_declarations.iter().any(|d| d.long_id.generic_id.0 == "enum_match_v2") {
        ensure!(claims == Claims::Registry, "enum_match_v2 requires Cairo 2.22.0 registry claims");
    }
    Ok(())
}

/// Record the actual lowering selected by a verifier-specified entry configuration.
pub fn sierra_casm_config(
    program: &Program,
    claims: Claims,
    config: MetadataComputationConfig,
) -> Result<Value> {
    check_profile(program, claims)?;
    let builder = RunnableBuilder::new(program.clone(), Some(config))?;
    let casm = builder.casm_program();
    let types = Types::new(program)?;
    let info = &casm.debug_info.sierra_statement_info;
    ensure!(info.len() == program.statements.len(), "statement debug info is incomplete");

    let mut hinted = Vec::new();
    let mut pc = 0;
    for instruction in &casm.instructions {
        if !instruction.hints.is_empty() {
            hinted.push(pc);
        }
        pc += instruction.body.op_size();
    }

    let functions = functions(program, &builder, info, claims)?;
    let gas = &builder.metadata().gas_info.variable_values;
    let cost_table = |idx: usize| {
        CostTokenType::iter_precost()
            .any(|t| gas.get(&(StatementIdx(idx), *t)).is_some_and(|&v| v > 0))
    };

    let mut statements = Vec::with_capacity(program.statements.len());
    let mut complete = true;
    let mut exports = Vec::new();
    for (idx, (statement, debug)) in program.statements.iter().zip(info).enumerate() {
        let (name, branches) = match (statement, &debug.additional_kind_info) {
            (Statement::Return(_), StatementKindDebugInfo::Return(_)) => ("return", Vec::new()),
            (Statement::Invocation(invocation), StatementKindDebugInfo::Invoke(invoke)) => {
                let declaration = program
                    .libfunc_declarations
                    .iter()
                    .find(|d| d.id == invocation.libfunc_id)
                    .ok_or_else(|| anyhow!("statement {idx}: undeclared libfunc"))?;
                let name = implementation(&types, &declaration.long_id)
                    .or_else(|| match claims {
                        Claims::Baseline => None,
                        Claims::Registry => registry_call(program, &builder, &declaration.long_id)
                            .or_else(|| {
                                registry_only(&types, &declaration.long_id, cost_table(idx))
                            })
                            .filter(|name| {
                                paired(program, &types, idx, name)
                                    || hc_core::claims::defer_word(name, idx, &mut exports)
                            }),
                    })
                    .unwrap_or("uncertified");
                let branches = invoke
                    .result_branch_changes
                    .iter()
                    .map(|changes| {
                        let refs: Vec<Value> =
                            changes.refs.iter().map(|r| reference(&r.expression)).collect();
                        json!({ "ap_change": ap_change(changes.ap_change), "refs_out": refs })
                    })
                    .collect();
                (name, branches)
            }
            _ => return Err(anyhow!("statement {idx}: debug info of the wrong kind")),
        };
        complete &= name != "uncertified";
        let hints: Vec<Value> = match lemma(claims, name) {
            None => Vec::new(),
            Some(lemma) => {
                hc_core::claims::hint_addresses(&hinted, debug.start_offset, debug.end_offset)
                    .iter()
                    .map(|pc| json!({ "pc": pc, "constrained_by": { "lemma": lemma } }))
                    .collect()
            }
        };
        let mut entry = json!({
            "pc": debug.start_offset,
            "impl": name,
            "branches": branches,
            "hints": hints,
        });
        if name == "branch_align" {
            entry["align"] = entry["branches"][0]["ap_change"].clone();
        }
        statements.push(entry);
    }

    // Exported guarantees require the complete kernel. A partial
    // certificate must also withhold these statements and their hints.
    if !exports.is_empty() && (!complete || !boxed_words(program, &exports)) {
        complete = false;
        for idx in exports {
            statements[idx]["impl"] = json!("uncertified");
            statements[idx]["hints"] = json!([]);
        }
    }
    let code_size = info.last().map_or(0, |s| s.end_offset);
    let inputs: serde_json::Map<String, Value> =
        INPUTS.iter().map(|(k, v)| ((*k).to_owned(), json!(v))).collect();
    Ok(json!({
        "format": FORMAT,
        "upstream": format!("cairo-lang-{}", crate::UPSTREAM_VERSION),
        "scope": if complete { "complete" } else { "partial" },
        "code_size": code_size,
        "inputs": Value::Object(inputs),
        "functions": functions,
        "statements": statements,
    }))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::{Claims, FORMAT, sierra_casm, sierra_casm_with};

    fn corpus() -> std::path::PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|dir| dir.ends_with("rs"))
            .expect("workspace under rs")
            .join("../conformance/corpus")
    }

    #[test]
    fn felt_arith_has_one_ordered_entry_per_statement() {
        let program =
            crate::sierra::read_json(&corpus().join("felt_arith/program.sierra.json")).unwrap();
        let cert = sierra_casm(&program).unwrap();
        assert_eq!(cert["format"], FORMAT);
        let statements = cert["statements"].as_array().unwrap();
        assert_eq!(statements.len(), program.statements.len());
        assert!(statements.windows(2).all(|w| w[0]["pc"].as_u64() <= w[1]["pc"].as_u64()));
    }

    #[test]
    fn registry_claims_give_every_entry_pc() {
        // Baseline claims exist only for a program without enum_match_v2.
        let program =
            crate::sierra::read_json(&corpus().join("felt_arith/program.sierra.json")).unwrap();
        let baseline = sierra_casm(&program).unwrap();
        assert!(baseline["functions"][0].get("entry_pc").is_none());
        let program =
            crate::sierra::read_json(&corpus().join("mutual_recursion/program.sierra.json"))
                .unwrap();
        assert!(sierra_casm(&program).is_err());
        let registry = sierra_casm_with(&program, Claims::Registry).unwrap();
        let functions = registry["functions"].as_array().unwrap();
        assert_eq!(functions.len(), program.funcs.len());
        for (function, sierra) in functions.iter().zip(&program.funcs) {
            let entry = &registry["statements"][sierra.entry_point.0]["pc"];
            assert_eq!(&function["entry_pc"], entry);
        }
    }

    #[test]
    fn registry_claims_never_name_the_gas_metadata() {
        // review 3 finding 2: the metadata is the verifier's input, not the certificate's
        let program =
            crate::sierra::read_json(&corpus().join("loop_sum/program.sierra.json")).unwrap();
        let registry = sierra_casm_with(&program, Claims::Registry).unwrap();
        assert!(registry["inputs"].get("meta").is_none());
        let program =
            crate::sierra::read_json(&corpus().join("felt_arith/program.sierra.json")).unwrap();
        let registry = sierra_casm_with(&program, Claims::Registry).unwrap();
        assert!(registry["inputs"].get("meta").is_none());
    }
}
