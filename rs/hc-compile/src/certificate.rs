//! The `hc-cert/sierra-casm/v1` certificate (docs/spec/04-certificates.md §4.2) of a compilation,
//! stated from this compiler's own layout, branch ap changes and output references, and the CASM
//! artifact in the oracle's `casm.json` shape.
//!
//! Which statements are claimed, under which implementation and citing which lemma, follows the
//! documented rules of 04 §4.2.1 with this compiler's own type sizes. On every program both
//! compile, the canonical encoding is byte-identical to the oracle's (`hc-oracle cert`) and the
//! Haskell producer's (`hc-hs compile --cert-v1`); `hc-conform differential` enforces both.

use hc_casm::{CellRef, DerefOrImm, Register};
use hc_core::CairoTarget;
use hc_sierra::{GenericArg, LongId, SierraProgram, Statement, TypeId};
use num_bigint::BigInt;
use serde_json::{Value, json};

use crate::compiler::CompiledProgram;
use crate::expression::{ApChange, CellExpr, CellOperator};
use crate::registry::Registry;

/// Format tag.
pub const FORMAT: &str = "hc-cert/sierra-casm/v1";

/// Default when no compiler profile is specified.
pub const UPSTREAM: &str = CairoTarget::DEFAULT.upstream();

fn uses_extensions(prog: &SierraProgram) -> bool {
    prog.libfuncs.iter().any(|d| d.long.generic == "enum_match_v2")
}

/// Produce the compiler's own constants for comparison with the upstream or checked solver.
/// The digest binds them to the exact input bytes. The verifier chooses which input to trust.
pub fn gas_meta(prog: &SierraProgram, compiled: &CompiledProgram, source: &[u8]) -> Value {
    gas_meta_for(CairoTarget::infer(uses_extensions(prog)), prog, compiled, source)
}

/// Produce gas metadata for the given profile. A source using an extension always
/// carries its actual minimum version, even if a caller bypasses CLI validation.
pub fn gas_meta_for(
    target: CairoTarget,
    prog: &SierraProgram,
    compiled: &CompiledProgram,
    source: &[u8],
) -> Value {
    let mut rows = Vec::new();
    let mut token_usages = Vec::new();
    for (idx, stmt) in prog.statements.iter().enumerate() {
        let Statement::Invoke(inv) = stmt else { continue };
        let Some(id) = prog.libfunc(inv.libfunc) else { continue };
        if matches!(
            id.generic.as_str(),
            "withdraw_gas" | "withdraw_gas_all" | "redeposit_gas" | "get_unspent_gas"
        ) {
            let amount = compiled.metadata.gas.value(idx, crate::gas::Token::Const);
            rows.push(json!({"statement": idx, "amount": amount}));
            let usages = crate::gas::PRECOST_TOKENS.map(|t| compiled.metadata.gas.value(idx, t));
            if usages.iter().any(|v| *v != 0) {
                token_usages.push(json!({"statement": idx, "usages": usages}));
            }
        }
    }
    let upstream = if uses_extensions(prog) { CairoTarget::V2_22_0 } else { target }.upstream();
    let mut meta = json!({
        "format": "hc-meta/gas/v1", "upstream": upstream,
        "sierra_sha256": hc_core::digest::sha256_hex(source), "gas": rows
    });
    if !token_usages.is_empty() {
        meta["token_usages"] = Value::Array(token_usages);
    }
    meta
}

/// Which statements a certificate claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claims {
    /// The §4.2.1 table shared by every producer (the differential's contract).
    Baseline,
    /// Every statement the checker's registry certifies (its `families`, from the shared
    /// [`hc_core::claims`] table), with the entry table (`functions[i].entry_pc`). The gas
    /// libfuncs are claimed only in their constant-cost form.
    Registry,
}

/// Fully qualified soundness lemma of each implementation: the registry's `Impl.lemmaName`, from
/// the shared table ([`hc_core::claims`]).
pub fn lemma(implementation: &str) -> Option<&'static str> {
    hc_core::claims::lemma(implementation)
}

/// Validate the source-level provenance of a legacy empty match.
fn empty_arm(program: &SierraProgram, idx: usize) -> Option<bool> {
    use hc_sierra::BranchTarget::{Fallthrough, Statement as Target};
    let entries = program.functions.iter().map(|f| f.entry);
    let edges = program.statements.iter().enumerate().flat_map(|(i, s)| {
        let branches = match s {
            Statement::Invoke(inv) => inv.branches.as_slice(),
            Statement::Return(_) => &[],
        };
        branches.iter().enumerate().map(move |(k, b)| {
            (
                i,
                k,
                match b.target {
                    Fallthrough => i + 1,
                    Target(j) => j,
                },
            )
        })
    });
    let at = |i: usize| {
        let Statement::Invoke(inv) = program.statements.get(i)? else { return None };
        let long = program.libfunc(inv.libfunc)?;
        Some((inv, long.generic.as_str(), long.args.as_slice()))
    };
    let (child, "enum_match", [GenericArg::Type(ty)]) = at(idx)? else { return None };
    let [x] = child.args.as_slice() else { return None };
    if !child.branches.is_empty() {
        return None;
    }
    let step = |i| {
        let (inv, generic, args) = at(i)?;
        let [next] = inv.branches.as_slice() else { return None };
        if !matches!(next.target, Fallthrough)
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
        let mut funcs = program.functions.iter().filter(|f| f.entry == idx);
        let mut params = funcs.next()?.params.iter().filter(|(v, _)| v == x);
        return Some(funcs.next().is_none() && params.next()?.1 == *ty && params.next().is_none());
    };
    let (outer, "enum_match" | "enum_snapshot_match", [GenericArg::Type(carrier)]) = at(parent)?
    else {
        return None;
    };
    let long = long_of(program, *carrier)?;
    let [GenericArg::UserType(_), fields @ ..] = long.args.as_slice() else { return None };
    Some(
        long.generic == "Enum"
            && outer.args.len() == 1
            && (1..=127).contains(&fields.len())
            && fields.len() == outer.branches.len()
            && matches!(fields.get(arm), Some(GenericArg::Type(field)) if field == ty)
            && outer.branches.get(arm)?.results == child.args,
    )
}

/// Accept only the exact three-statement verifier, including argument order
/// and the checker's mandatory RC store and return.
fn product_call(program: &SierraProgram, args: &[GenericArg]) -> Option<bool> {
    let [GenericArg::UserFunc(id)] = args else { return None };
    let function = program.functions.iter().find(|function| function.id == *id)?;
    let [(rc_param, rc), (token_param, token)] = function.params.as_slice() else { return None };
    let entry = function.entry;
    let name = |ty| {
        let ty = long_of(program, ty)?;
        ty.args.is_empty().then_some(ty.generic.as_str())
    };
    if rc_param == token_param
        || function.ret_types.as_slice() != [*rc]
        || name(*rc)? != "RangeCheck"
        || name(*token)? != "U128MulGuarantee"
    {
        return None;
    }
    let at = |i: usize| {
        let Statement::Invoke(inv) = program.statements.get(i)? else { return None };
        let [branch] = inv.branches.as_slice() else { return None };
        let long = program.libfunc(inv.libfunc)?;
        matches!(branch.target, hc_sierra::BranchTarget::Fallthrough).then_some((
            long.generic.as_str(),
            long.args.as_slice(),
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
    program: &SierraProgram,
    reg: &Registry,
    i: usize,
) -> Option<hc_core::claims::TupleStep> {
    use hc_core::claims::{TupleOp, TupleStep};
    let invocation = match program.statements.get(i)? {
        Statement::Return(xs) => {
            return Some(TupleStep(TupleOp::Return, xs.iter().map(|v| v.0).collect(), vec![]));
        }
        Statement::Invoke(inv) => inv,
    };
    let [branch] = invocation.branches.as_slice() else { return None };
    if !matches!(branch.target, hc_sierra::BranchTarget::Fallthrough) {
        return None;
    }
    let long = program.libfunc(invocation.libfunc)?;
    let op = match (long.generic.as_str(), long.args.as_slice()) {
        ("store_temp", [GenericArg::Type(ty)]) => TupleOp::Save(ty.0),
        ("struct_construct", [GenericArg::Type(ty)]) => TupleOp::Pack(ty.0),
        ("struct_deconstruct", [GenericArg::Type(ty)]) => {
            let members = long_of(program, *ty)?;
            if members.generic != "Struct" {
                return None;
            }
            TupleOp::Unpack(
                members
                    .args
                    .iter()
                    .skip(1)
                    .map(|a| reg.type_size(type_arg(Some(a))?))
                    .collect::<Option<_>>()?,
            )
        }
        ("drop", [GenericArg::Type(_)]) => TupleOp::Drop,
        ("u128_mul_guarantee_verify", []) => TupleOp::Verify,
        ("function_call", [GenericArg::UserFunc(id)]) => {
            let function = program.functions.iter().find(|f| f.id == *id)?;
            let signature = || {
                let [(_, rc), (_, pair)] = function.params.as_slice() else { return None };
                let ty = long_of(program, *pair)?;
                let [_, GenericArg::Type(first), GenericArg::Type(second)] = ty.args.as_slice()
                else {
                    return None;
                };
                let pointer = long_of(program, *rc)?;
                let token = long_of(program, *first)?;
                (function.ret_types.as_slice() == [*rc]
                    && ty.generic == "Struct"
                    && first == second
                    && pointer.generic == "RangeCheck"
                    && pointer.args.is_empty()
                    && token.generic == "U128MulGuarantee"
                    && token.args.is_empty())
                .then_some((rc.0, pair.0))
            };
            TupleOp::Call(
                function.entry,
                function.params.iter().map(|(id, _)| id.0).collect(),
                signature(),
            )
        }
        _ => return None,
    };
    Some(TupleStep(
        op,
        invocation.args.iter().map(|v| v.0).collect(),
        branch.results.iter().map(|v| v.0).collect(),
    ))
}

/// Supply consecutive fallthrough statements to the shared guarantee checker.
fn paired(program: &SierraProgram, reg: &Registry, idx: usize, name: &str) -> bool {
    use hc_core::claims::Consumer;
    if name == "enum_match_empty" {
        return empty_arm(program, idx).unwrap_or(false);
    }
    let at = |i: usize| {
        let Statement::Invoke(inv) = program.statements.get(i)? else { return None };
        let [br] = inv.branches.as_slice() else { return None };
        matches!(br.target, hc_sierra::BranchTarget::Fallthrough)
            .then_some((inv, br.results.as_slice()))
    };
    let step = |i| {
        let (inv, outputs) = at(i)?;
        let long = program.libfunc(inv.libfunc)?;
        let (id, args) = (long.generic.as_str(), long.args.as_slice());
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
            ) if *lo == BigInt::from(0) && *hi == BigInt::from(u32::MAX) => {
                Some(Consumer::Word(r, t, w))
            }
            _ => None,
        }
    };
    if name == "u256_guarantee_inv_mod_n" {
        let Some(Statement::Invoke(producer)) = program.statements.get(idx) else { return false };
        let [yes, no] = producer.branches.as_slice() else { return false };
        let (hc_sierra::BranchTarget::Fallthrough, hc_sierra::BranchTarget::Statement(j)) =
            (&yes.target, &no.target)
        else {
            return false;
        };
        return hc_core::claims::paired_inverse(
            (idx + 1, &yes.results),
            (*j, &no.results),
            step,
            |site, tokens| {
                let [first, second] = tokens else { return false };
                hc_core::claims::tuple_products(site, [first.0, second.0], |i| {
                    tuple_step(program, reg, i)
                }) == Some(true)
            },
        );
    }
    hc_core::claims::paired(name, at(idx).map(|(_, xs)| xs), |delta| step(idx + delta))
}

/// Adapt Sierra into the shared, source-only boxed word checker.
fn boxed_words(program: &SierraProgram, sites: &[usize]) -> bool {
    use hc_core::claims::MessageStep::{Branch, Call, Invoke, Return};
    use hc_sierra::BranchTarget::{Fallthrough, Statement as Target};
    let entries = program.functions.iter().map(|f| f.entry).collect::<Vec<_>>();
    let steps = program
        .statements
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let inv = match s {
                Statement::Return(xs) => return Some(Return(xs.as_slice())),
                Statement::Invoke(inv) => inv,
            };
            let long = program.libfunc(inv.libfunc)?;
            let name = long.generic.as_str();
            if let [branch] = inv.branches.as_slice()
                && matches!(branch.target, Fallthrough)
            {
                if matches!(name, "function_call" | "coupon_call" | "dummy_function_call") {
                    let GenericArg::UserFunc(id) = long.args.first()? else { return None };
                    let f = program.functions.iter().find(|f| f.id == *id)?;
                    return Some(Call(f.entry, branch.results.as_slice()));
                }
                return Some(Invoke(name, inv.args.as_slice(), branch.results.as_slice()));
            }
            let targets = inv
                .branches
                .iter()
                .map(|b| match b.target {
                    Fallthrough => i + 1,
                    Target(j) => j,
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
    prog: &SierraProgram,
    compiled: &CompiledProgram,
    long: &LongId,
) -> Option<&'static str> {
    match (long.generic.as_str(), long.args.as_slice()) {
        ("coupon_call", [GenericArg::UserFunc(_)]) => Some("coupon_call"),
        (
            "dummy_function_call",
            [GenericArg::UserFunc(id), GenericArg::Value(flag), types @ ..],
        ) => {
            let f = prog.functions.iter().find(|f| f.id == *id)?;
            if flag == &BigInt::default()
                && compiled.metadata.function_ap_change.get(id) != Some(&0)
            {
                return None;
            }
            let expected = [&f.param_types, &f.ret_types].into_iter().flat_map(|ts| {
                std::iter::once(GenericArg::Value(ts.len().into()))
                    .chain(ts.iter().copied().map(GenericArg::Type))
            });
            expected.eq(types.iter().cloned()).then_some("dummy_function_call")
        }
        _ => None,
    }
}

/// Constraining a nonzero integer tests the same field value.
fn constraint_range(prog: &SierraProgram, t: TypeId) -> Option<(BigInt, BigInt)> {
    let decl = long_of(prog, t)?;
    let inner = match (decl.generic.as_str(), decl.args.as_slice()) {
        ("NonZero", [GenericArg::Type(inner)]) => *inner,
        _ => t,
    };
    checker_range(prog, inner)
}

/// The registry entries beyond the §4.2.1 baseline, as `hc-oracle` and `hc-hs` claim them: a
/// `fixed` family outright, the other kinds when the amount they re-derive is derivable here
/// (the baseline kinds are [`implementation`]'s). `cost_table`: the statement charges a builtin
/// cost token, so use the implementation that reads the runtime price table.
fn registry_only(
    reg: &Registry,
    prog: &SierraProgram,
    libfunc: &LongId,
    cost_table: bool,
) -> Option<&'static str> {
    let (kind, name) = hc_core::claims::family(libfunc.generic.as_str())?;
    let first = type_arg(libfunc.args.first());
    let claimable = match kind {
        "noArgs" | "signedOverflow" | "withdrawGasAll" | "getBuiltinCosts" => {
            libfunc.args.is_empty()
        }
        "feltConst" | "feltOpConst" => matches!(libfunc.args.first(), Some(GenericArg::Value(_))),
        "circuit" => match libfunc.args.as_slice() {
            [GenericArg::Type(_), GenericArg::Type(_)] => name == "get_circuit_output",
            [GenericArg::Type(_)] => name != "get_circuit_output",
            _ => false,
        },
        "limbCount" => {
            let [GenericArg::Value(n)] = libfunc.args.as_slice() else { return None };
            let min = if name.ends_with("_v2") { 1 } else { 2 };
            (min..=4).contains(&usize::try_from(n).ok()?)
        }
        "traceFlag" | "cheatcodeSelector" => {
            matches!(libfunc.args.as_slice(), [GenericArg::Value(_)])
        }
        "structDeconstruct" => {
            let s = long_of(prog, first?)?;
            s.generic == "Struct"
                && s.args
                    .iter()
                    .skip(1)
                    .all(|m| type_arg(Some(m)).and_then(|t| reg.type_size(t)).is_some())
        }
        // Locals, unbox and array pops require a known size for the first type argument.
        "localBox" => reg.type_size(first?)? > 0,
        "positiveSize" => libfunc.args.len() == 1 && reg.type_size(first?)? > 0,
        "allocLocal" | "elemSize" => reg.type_size(first?).is_some(),
        // Dictionary values occupy a single cell.
        "unitElem" => reg.type_size(first?) == Some(1),
        "withdrawGas" if cost_table => return Some("withdraw_gas_priced"),
        "redepositGas" | "unspentGas" if cost_table => return Some("priced_refund"),
        "fixed" | "finalizeLocals" | "qmConst" | "redepositGas" | "withdrawGas" | "unspentGas" => {
            true
        }
        // A constant of one or more cells (the checker's `constCells`): `NonZero` of one, a
        // struct of them, or one cell. The plain one-cell form is the baseline's.
        "constAsImmediate" | "staticBox" => const_cells(reg, prog, first?, 8).is_some(),
        // More than two variants (`build_enum_match_long`, selector `2 (n - k) - 1`); the
        // checker bounds the table at 127 variants. Up to two variants is the baseline's.
        "enumInit" => {
            let sizes = enum_variant_sizes(reg, prog, first?)?;
            let Some(GenericArg::Value(i)) = libfunc.args.get(1) else { return None };
            let i = usize::try_from(i).ok()?;
            sizes.len() > 2 && sizes.len() <= 127 && i < sizes.len()
        }
        "enumMatchV2" => v2_variants(reg, prog, &libfunc.args)? < 1 << 30,
        "boxedEnum" => {
            let sizes = enum_variant_sizes(reg, prog, first?)?;
            !sizes.is_empty() && sizes.len() <= 127
        }
        "enumMatch" => {
            let sizes = enum_variant_sizes(reg, prog, first?)?;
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
            let sizes = enum_variant_sizes(reg, prog, first?)?;
            libfunc.args.as_slice().len() == 1
                && !sizes.is_empty()
                && sizes.len() <= 127
                && sizes.iter().all(|n| *n == 0)
        }
        "constrainInt" => {
            let [GenericArg::Type(t), GenericArg::Value(boundary)] = libfunc.args.as_slice() else {
                return None;
            };
            let (lo, hi) = constraint_range(prog, *t)?;
            let bound = BigInt::from(1) << 128_u32;
            lo >= -&bound && lo < *boundary && *boundary < hi && hi <= bound
        }
        "verifyU32" => {
            matches!(libfunc.args.as_slice(), [GenericArg::Value(lo), GenericArg::Value(hi)]
                if *lo == BigInt::from(0) && *hi == BigInt::from(u32::MAX))
        }
        "boundedDiv" => return division_claim(prog, &libfunc.args, name),
        "trim" => {
            let [GenericArg::Type(t)] = libfunc.args.as_slice() else { return None };
            checker_range(prog, *t).is_some()
        }
        "downcast" => return downcast_claim(prog, &libfunc.args, name),
        _ => false,
    };
    claimable.then_some(name)
}

/// Select the number of checks by the exact Sierra intervals. The checked
/// builder derives the actual quotient or square-root limit independently.
fn division_claim(
    prog: &SierraProgram,
    args: &[GenericArg],
    name: &'static str,
) -> Option<&'static str> {
    let [GenericArg::Type(lhs), GenericArg::Type(rhs)] = args else { return None };
    let (lo, hi) = checker_range(prog, *lhs)?;
    let (min, end) = checker_range(prog, *rhs)?;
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
    prog: &SierraProgram,
    args: &[GenericArg],
    name: &'static str,
) -> Option<&'static str> {
    let [GenericArg::Type(src), GenericArg::Type(dst)] = args else {
        return None;
    };
    let (tl, tu) = checker_range(prog, *dst)?;
    let from = long_of(prog, *src)?;
    if from.generic == "felt252" && from.args.is_empty() {
        return (tl < tu && &tu - &tl < hc_core::claims::FIELD_CAST_LIMIT.into())
            .then_some("downcast_field");
    }
    let (fl, fu) = checker_range(prog, *src)?;
    let bound = BigInt::from(1) << 128_u32;
    let zero = BigInt::from(0);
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

/// Upstream's `Range::from_type_info`, half-open, for signed and unsigned integers and `BoundedInt` only (the
/// checker's `Sierra.rangeOf`).
fn checker_range(prog: &SierraProgram, t: TypeId) -> Option<(BigInt, BigInt)> {
    let long = long_of(prog, t)?;
    let bits = match (long.generic.as_str(), long.args.as_slice()) {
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
        ("BoundedInt", [GenericArg::Value(lo), GenericArg::Value(hi)]) => {
            return Some((lo.clone(), hi + 1));
        }
        _ => return None,
    };
    Some((BigInt::from(0), BigInt::from(1) << bits))
}

fn type_arg(a: Option<&GenericArg>) -> Option<TypeId> {
    match a {
        Some(GenericArg::Type(t)) => Some(*t),
        _ => None,
    }
}

/// The number of cells of a constant type as the checker derives them (`Sierra.constCells`).
fn const_cells(reg: &Registry, prog: &SierraProgram, c: TypeId, fuel: u32) -> Option<usize> {
    if fuel == 0 {
        return None;
    }
    let cd = long_of(prog, c)?;
    if cd.generic != "Const" {
        return None;
    }
    let (ty, rest) = cd.args.split_first()?;
    let ty = type_arg(Some(ty))?;
    let td = long_of(prog, ty)?;
    let n = match (td.generic.as_str(), rest) {
        ("EcPoint", [GenericArg::Value(_), GenericArg::Value(_)]) => 2,
        ("NonZero", [a]) => const_cells(reg, prog, type_arg(Some(a))?, fuel - 1)?,
        ("Enum", [GenericArg::Value(i), a]) => {
            let index = usize::try_from(i).ok()?;
            let sizes = enum_variant_sizes(reg, prog, ty)?;
            let payload = const_cells(reg, prog, type_arg(Some(a))?, fuel - 1)?;
            if sizes.len() > 127 || payload != *sizes.get(index)? {
                return None;
            }
            1 + sizes.into_iter().max()?
        }
        ("Struct", members) => members
            .iter()
            .map(|a| const_cells(reg, prog, type_arg(Some(a))?, fuel - 1))
            .sum::<Option<usize>>()?,
        (_, [GenericArg::Value(_)]) => {
            if reg.type_size(ty) != Some(1) {
                return None;
            }
            1
        }
        _ => return None,
    };
    (reg.type_size(ty) == Some(n)).then_some(n)
}

fn long_of(prog: &SierraProgram, t: TypeId) -> Option<&LongId> {
    prog.types.iter().find(|d| d.id == t).map(|d| &d.long)
}

fn enum_variant_sizes(reg: &Registry, prog: &SierraProgram, t: TypeId) -> Option<Vec<usize>> {
    let long = long_of(prog, t)?;
    if long.generic != "Enum" {
        return None;
    }
    long.args.iter().skip(1).map(|m| reg.type_size(type_arg(Some(m))?)).collect()
}

/// Match exactly Box? Snapshot? Enum, with known sizes for every field.
fn v2_variants(reg: &Registry, prog: &SierraProgram, args: &[GenericArg]) -> Option<usize> {
    let [arg] = args else { return None };
    let mut ty = type_arg(Some(arg))?;
    for wrapper in ["Box", "Snapshot"] {
        let long = long_of(prog, ty)?;
        if long.generic == wrapper {
            let [GenericArg::Type(inner)] = long.args.as_slice() else { return None };
            ty = *inner;
        }
    }
    let long = long_of(prog, ty)?;
    matches!(long.args.first(), Some(GenericArg::UserType(_))).then_some(())?;
    Some(enum_variant_sizes(reg, prog, ty)?.len())
}

/// The implementation a certificate claims for a libfunc (04 §4.2.1), if any.
pub fn implementation(
    reg: &Registry,
    prog: &SierraProgram,
    libfunc: &LongId,
) -> Option<&'static str> {
    let g = libfunc.generic.as_str();
    let args = &libfunc.args;
    let (width, suffix) = g.split_at(g.find('_').unwrap_or(g.len()));
    let small = ["u8", "u16", "u32", "u64"].contains(&width);
    let unsigned = small || width == "u128";
    Some(match g {
        "felt252_add" | "felt252_sub" | "felt252_mul" => "felt252_binop",
        "felt252_const" => matches!(args.first(), Some(GenericArg::Value(_))).then_some("const")?,
        "const_as_immediate" => {
            let c = long_of(prog, type_arg(args.first())?)?;
            match (c.generic.as_str(), c.args.as_slice()) {
                ("Const", [GenericArg::Type(inner), GenericArg::Value(_)])
                    if reg.type_size(*inner) == Some(1) =>
                {
                    "const"
                }
                _ => return None,
            }
        }
        "rename"
        | "dup"
        | "drop"
        | "store_temp"
        | "jump"
        | "branch_align"
        | "felt252_is_zero"
        | "u128_overflowing_add" => match g {
            "rename" => "rename",
            "dup" => "dup",
            "drop" => "drop",
            "store_temp" => "store_temp",
            "jump" => "jump",
            "branch_align" => "branch_align",
            "felt252_is_zero" => "felt252_is_zero",
            _ => "u128_overflowing_add",
        },
        _ if small && suffix == "_overflowing_add" => "small_overflowing_add",
        _ if unsigned && suffix == "_overflowing_sub" => "overflowing_sub",
        _ if unsigned && suffix == "_eq" => "uint_eq",
        "enum_init" => {
            let sizes = enum_variant_sizes(reg, prog, type_arg(args.first())?)?;
            let Some(GenericArg::Value(i)) = args.get(1) else { return None };
            let i = usize::try_from(i).ok()?;
            (sizes.len() <= 2 && i < sizes.len()).then_some("enum_init")?
        }
        "enum_match" => {
            let sizes = enum_variant_sizes(reg, prog, type_arg(args.first())?)?;
            (sizes.len() == 2).then_some("enum_match")?
        }
        "function_call" => "function_call",
        _ => return None,
    })
}

fn cell(c: CellRef) -> Value {
    json!({ "reg": if c.register == Register::Ap { "ap" } else { "fp" }, "off": c.offset })
}

fn cell_expr(e: &CellExpr) -> Value {
    match e {
        CellExpr::Deref(c) => json!({ "deref": cell(*c) }),
        CellExpr::DoubleDeref(c, k) => json!({ "double_deref": [cell(*c), k] }),
        CellExpr::Imm(v) => json!({ "imm": v.to_string() }),
        CellExpr::BinOp(op, a, b) => {
            let op = match op {
                CellOperator::Add => "add",
                CellOperator::Sub => "sub",
                CellOperator::Mul => "mul",
                CellOperator::Div => "div",
            };
            let b = match b {
                DerefOrImm::Deref(c) => json!({ "deref": cell(*c) }),
                DerefOrImm::Imm(v) => json!({ "imm": v.to_string() }),
            };
            json!({ "binop": { "op": op, "a": cell(*a), "b": b } })
        }
    }
}

fn ap_change(c: ApChange) -> Value {
    match c {
        ApChange::Known(n) => json!(n),
        ApChange::Unknown => json!("unknown"),
    }
}

/// Per function: the parameter references at entry and, under [`Claims::Registry`], the pc of
/// its entry statement.
fn functions_table(
    reg: &Registry,
    prog: &SierraProgram,
    compiled: &CompiledProgram,
    claims: Claims,
) -> Result<Vec<Value>, String> {
    let mut functions = Vec::with_capacity(prog.functions.len());
    for f in &prog.functions {
        let sizes = f
            .params
            .iter()
            .map(|(_, t)| {
                reg.type_size(*t)
                    .and_then(|s| i64::try_from(s).ok())
                    .ok_or_else(|| format!("no size for parameter type {}", prog.type_name(*t)))
            })
            .collect::<Result<Vec<i64>, _>>()?;
        let mut start = -sizes.iter().sum::<i64>() - 2;
        let params: Vec<Value> = sizes
            .iter()
            .map(|&size| {
                let cells = (start..start + size)
                    .map(|off| json!({ "deref": { "reg": "fp", "off": off } }))
                    .collect();
                start += size;
                Value::Array(cells)
            })
            .collect();
        let mut function = json!({ "params": params });
        if claims == Claims::Registry {
            let entry = compiled
                .statements
                .get(f.entry)
                .ok_or_else(|| format!("function {}: no entry statement", f.entry))?;
            function["entry_pc"] = json!(entry.start);
        }
        functions.push(function);
    }

    Ok(functions)
}

/// The v1 certificate of a compilation under [`Claims::Baseline`] (canonicalise with
/// `hc_core::to_canonical`).
pub fn v1(prog: &SierraProgram, compiled: &CompiledProgram) -> Result<Value, String> {
    v1_with(prog, compiled, Claims::Baseline)
}

/// The v1 certificate of a compilation under `claims`.
pub fn v1_with(
    prog: &SierraProgram,
    compiled: &CompiledProgram,
    claims: Claims,
) -> Result<Value, String> {
    v1_for(CairoTarget::infer(uses_extensions(prog)), prog, compiled, claims)
}

/// The v1 certificate bound to an explicit compiler profile, even on inputs
/// whose declarations are valid under multiple profiles.
pub fn v1_for(
    target: CairoTarget,
    prog: &SierraProgram,
    compiled: &CompiledProgram,
    claims: Claims,
) -> Result<Value, String> {
    if uses_extensions(prog) && (target != CairoTarget::V2_22_0 || claims != Claims::Registry) {
        return Err("enum_match_v2 requires Cairo 2.22.0 registry claims".into());
    }
    let reg = Registry::new(prog).map_err(|e| e.to_string())?;
    let functions = functions_table(&reg, prog, compiled, claims)?;

    let mut hinted = Vec::new();
    let mut pc = 0;
    for i in &compiled.instructions {
        if !i.hints.is_empty() {
            hinted.push(pc);
        }
        pc += i.size();
    }
    let mut statements = Vec::with_capacity(compiled.statements.len());
    let mut complete = true;
    let mut exports = Vec::new();
    for (idx, si) in compiled.statements.iter().enumerate() {
        let name = match prog.statements.get(idx) {
            Some(Statement::Return(_)) => "return",
            Some(Statement::Invoke(inv)) => {
                let long = prog
                    .libfunc(inv.libfunc)
                    .ok_or_else(|| format!("statement {idx}: undeclared libfunc"))?;
                let cost_table = || {
                    crate::gas::PRECOST_TOKENS
                        .iter()
                        .any(|t| compiled.metadata.gas.value(idx, *t) > 0)
                };
                implementation(&reg, prog, long)
                    .or_else(|| match claims {
                        Claims::Baseline => None,
                        Claims::Registry => registry_call(prog, compiled, long)
                            .or_else(|| registry_only(&reg, prog, long, cost_table()))
                            .filter(|name| {
                                paired(prog, &reg, idx, name)
                                    || hc_core::claims::defer_word(name, idx, &mut exports)
                            }),
                    })
                    .unwrap_or("uncertified")
            }
            None => return Err(format!("statement {idx}: missing")),
        };
        complete &= name != "uncertified";
        let branches: Vec<Value> = if name == "return" {
            Vec::new()
        } else {
            si.branches
                .iter()
                .map(|b| {
                    let refs: Vec<Value> = b
                        .refs
                        .iter()
                        .map(|cells| Value::Array(cells.iter().map(cell_expr).collect()))
                        .collect();
                    json!({ "ap_change": ap_change(b.ap_change), "refs_out": refs })
                })
                .collect()
        };
        let proof = if name == "u128_mul_guarantee_verify"
            && si.branches.first().is_some_and(|b| b.ap_change == ApChange::Known(10))
        {
            Some("HairyCairoSpec.Refine.compactVerifyMulImpl_sound")
        } else if name == "bounded_div_rem"
            && si.branches.first().is_some_and(|b| b.ap_change == ApChange::Known(4))
        {
            Some("HairyCairoSpec.Refine.constantDivImpl_sound")
        } else {
            lemma(name)
        };
        let hints: Vec<Value> = match proof {
            None => Vec::new(),
            Some(lemma) => hc_core::claims::hint_addresses(&hinted, si.start, si.end)
                .iter()
                .map(|pc| json!({ "pc": pc, "constrained_by": { "lemma": lemma } }))
                .collect(),
        };
        let mut entry =
            json!({ "pc": si.start, "impl": name, "branches": branches, "hints": hints });
        if let (true, Some(b)) = (name == "branch_align", si.branches.first()) {
            entry["align"] = ap_change(b.ap_change);
        }
        statements.push(entry);
    }
    // Exported guarantees require the complete kernel. A partial
    // certificate must also withhold these statements and their hints.
    if !exports.is_empty() && (!complete || !boxed_words(prog, &exports)) {
        complete = false;
        for idx in exports {
            statements[idx]["impl"] = json!("uncertified");
            statements[idx]["hints"] = json!([]);
        }
    }
    let code_size = compiled.statements.last().map_or(0, |s| s.end);
    Ok(json!({
        "format": FORMAT,
        "upstream": target.upstream(),
        "scope": if complete { "complete" } else { "partial" },
        "code_size": code_size,
        "inputs": { "sierra": "program.sierra.json", "casm": "program.casm.json" },
        "functions": functions,
        "statements": statements,
    }))
}

/// Upstream's Python rendering of a hint: `hc_casm`'s one-line renderings, plus the multi-line
/// `formatdoc!` blocks (which start with an empty line and end with a newline) of the hints the
/// extended subset emits.
fn hint_python(h: &hc_casm::Hint) -> Option<String> {
    if let Some(p) = h.python() {
        return Some(p);
    }
    let ins: Vec<String> = h.inputs.iter().map(|(_, r)| as_integer(r)).collect();
    let outs: Vec<String> = h.outputs.iter().map(|(_, c)| format!("memory{c}")).collect();
    let mask = "0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF";
    let lines: Vec<String> = match (h.name, ins.as_slice(), outs.as_slice()) {
        ("Uint256DivMod", [d0, d1, v0, v1], [q0, q1, r0, r1]) => vec![
            format!("dividend = {d0} + {d1} * 2**128"),
            format!("divisor = {v0} + {v1} * 2**128"),
            "quotient, remainder = divmod(dividend, divisor)".into(),
            format!("{q0} = quotient & {mask}"),
            format!("{q1} = quotient >> 128"),
            format!("{r0} = remainder & {mask}"),
            format!("{r1} = remainder >> 128"),
        ],
        ("Uint512DivModByUint256", [d0, d1, d2, d3, v0, v1], [q0, q1, q2, q3, r0, r1]) => vec![
            format!("dividend = {d0} + {d1} * 2**128 + {d2} * 2**256 + {d3} * 2**384"),
            format!("divisor = {v0} + {v1} * 2**128"),
            "quotient, remainder = divmod(dividend, divisor)".into(),
            format!("{q0} = quotient & {mask}"),
            format!("{q1} = (quotient >> 128) & {mask}"),
            format!("{q2} = (quotient >> 256) & {mask}"),
            format!("{q3} = quotient >> 384"),
            format!("{r0} = remainder & {mask}"),
            format!("{r1} = remainder >> 128"),
        ],
        ("LinearSplit", [v, sc, mx], [x, y]) => vec![
            format!("(value, scalar) = ({v}, {sc})"),
            format!("x = min(value // scalar, {mx})"),
            "y = value - x * scalar".into(),
            format!("{x} = x"),
            format!("{y} = y"),
        ],
        _ => return None,
    };
    let mut out = String::new();
    for l in &lines {
        out.push('\n');
        out.push_str(l);
    }
    out.push('\n');
    Some(out)
}

/// Upstream's `ResOperandAsIntegerFormatter`.
fn as_integer(r: &hc_casm::ResOperand) -> String {
    use hc_casm::{Operation, ResOperand};
    let deref_or_imm = |d: &DerefOrImm| match d {
        DerefOrImm::Deref(c) => format!("memory{c}"),
        DerefOrImm::Imm(v) => v.to_string(),
    };
    match r {
        ResOperand::Deref(c) => format!("memory{c}"),
        ResOperand::DoubleDeref(c, k) => format!("memory[memory{c} + {k}]"),
        ResOperand::Imm(v) => v.to_string(),
        ResOperand::BinOp(op, a, b) => {
            let op = if *op == Operation::Add { " + " } else { " * " };
            format!("(memory{a}{op}{}) % PRIME", deref_or_imm(b))
        }
    }
}

/// Upstream's instruction `text`: each hint's Python, wrapped as upstream's `Instruction`
/// `Display` does (a rendering that starts with a newline gets no padding spaces), then the body.
fn instruction_text(i: &hc_casm::CasmInstr) -> Result<String, String> {
    let mut out = String::new();
    for h in &i.hints {
        let p =
            hint_python(h).ok_or_else(|| format!("no Python rendering for hint {}", h.debug()))?;
        let (open, close) = if p.starts_with('\n') { ("%{", "%}\n") } else { ("%{ ", " %}\n") };
        out.push_str(open);
        out.push_str(&p);
        out.push_str(close);
    }
    out.push_str(&i.to_string());
    Ok(out)
}

/// The compiled program in the oracle's `casm.json` shape: every field but `producer` equals
/// upstream's (`rs/hc-oracle/src/casm.rs`), hint renderings included.
pub fn casm_artifact(compiled: &CompiledProgram, producer: &str) -> Result<Value, String> {
    artifact(&compiled.instructions, &compiled.bytecode, producer)
}

pub(crate) fn artifact(
    code: &[hc_casm::CasmInstr],
    bytecode: &[BigInt],
    producer: &str,
) -> Result<Value, String> {
    let mut placed = Vec::with_capacity(code.len());
    let mut pc = 0;
    for i in code {
        placed.push(json!({
            "pc": pc,
            "size": i.size(),
            "text": instruction_text(i)?,
            "hints": i.hints.iter().map(hc_casm::Hint::debug).collect::<Vec<_>>(),
        }));
        pc += i.size();
    }
    Ok(json!({
        "producer": producer,
        "bytecode": bytecode.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "instructions": placed,
    }))
}
