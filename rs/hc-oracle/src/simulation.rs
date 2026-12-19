//! D-SIERRA-SIM adapter. Delegates every invocation and branch to
//! `cairo_lang_sierra::simulation::run`. The optional scalar gas mode reads
//! upstream Sierra metadata. No CASM artifact or execution serves as input.
//! The consuming-pop diagnostic additionally probes its two local branches.
//!
//! Only acyclic, host-free programs in the executable comparison domain are
//! admitted. In particular, current upstream simulators panic on many valid
//! libfuncs. Refuse those explicitly before attempting to run the program.

use std::collections::{BTreeSet, HashMap};

use anyhow::{Context, Result, bail, ensure};
use cairo_lang_sierra::extensions::ConcreteLibfunc;
use cairo_lang_sierra::extensions::core::CoreConcreteLibfunc;
use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::ids::{ConcreteTypeId, VarId};
use cairo_lang_sierra::program::{
    ConcreteTypeLongId, Function, GenBranchTarget, GenericArg, Program, Statement, StatementIdx,
};
use cairo_lang_sierra::simulation::{self, value::CoreValue};
use cairo_lang_sierra_to_casm::metadata::{MetadataComputationConfig, calc_metadata};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use serde::Serialize;
use serde_json::{Value, json};

/// The observable entry result, with the same scalar convention as the VM.
#[derive(Debug, Serialize)]
pub struct Report {
    upstream: &'static str,
    entry: String,
    status: &'static str,
    values: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    entry_gas: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    gas: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    trace: Option<Vec<(usize, usize)>>,
}

/// Probe both outcomes of a single, typed consuming pop before relying on
/// the result arity at an SSA binding. Never repair the returned values.
fn pop_arities(func: &CoreConcreteLibfunc) -> Result<Vec<Value>> {
    let mut observed = Vec::new();
    for xs in [vec![], vec![CoreValue::Felt252(cairo_vm::Felt252::ONE)]] {
        let length = xs.len();
        let (values, branch) = simulation::core::simulate(
            func,
            vec![CoreValue::Array(xs)],
            || None,
            |_, _| Err(simulation::LibfuncSimulationError::WrongArgType),
        )?;
        let signature =
            func.branch_signatures().get(branch).context("pop branch outside signature")?;
        observed.push(json!({
            "length": length,
            "branch": branch,
            "expected": signature.vars.len(),
            "observed": values.len(),
        }));
    }
    Ok(observed)
}

/// Actual upstream signatures, including type IDs, cell counts, allowed input
/// layouts and per-branch reference kinds. The string descriptions below
/// expose version-specific upstream details for review. Neither a compiler
/// nor a checker reads them to decide whether a proof is valid.
pub fn signatures(program: &Program) -> Result<Value> {
    let registry = ProgramRegistryInfo::new(program)?;
    let mut rows = Vec::new();
    for decl in &program.libfunc_declarations {
        let func = registry.registry.get_libfunc(&decl.id)?;
        let mut params = Vec::new();
        for p in func.param_signatures() {
            params.push(json!({
                "type": p.ty.id,
                "cells": registry.type_sizes.get(&p.ty),
                "deferred": p.allow_deferred,
                "add_const": p.allow_add_const,
                "const": p.allow_const
            }));
        }
        let mut branches = Vec::new();
        for sig in func.branch_signatures() {
            let mut outputs = Vec::new();
            for out in &sig.vars {
                outputs.push(json!({
                    "type": out.ty.id,
                    "cells": registry.type_sizes.get(&out.ty),
                    "reference": format!("{:?}", out.ref_info)
                }));
            }
            branches.push(json!({"results": outputs, "ap": format!("{:?}", sig.ap_change)}));
        }
        let mut row = json!({
            "id": decl.id.id, "params": params, "branches": branches,
            "fallthrough": func.fallthrough(), "comparison_domain": supported(decl.long_id.generic_id.0.as_str())
        });
        if scalar_gas_op(decl.long_id.generic_id.0.as_str()) {
            row["requires_scalar_gas"] = json!(true);
        }
        if decl.long_id.generic_id.0 == "array_pop_front_consume"
            && let [GenericArg::Type(element)] = decl.long_id.generic_args.as_slice()
            && declaration(program, element)?.generic_id.0 == "felt252"
        {
            row["arity_probe"] = json!(pop_arities(func)?);
        }
        rows.push(row);
    }
    Ok(json!({"upstream": crate::UPSTREAM_VERSION, "signatures": rows}))
}

/// This is a comparison domain, not a claim about all operations supported
/// by the simulator. Grow it only alongside the other two participants.
/// Both releases implement `array_pop_front_consume` with different output
/// arities from the concrete signature. Keep that operation outside the
/// adapter and report the gap instead of inventing the missing array.
fn supported(name: &str) -> bool {
    match name {
        "drop"
        | "dup"
        | "rename"
        | "store_temp"
        | "snapshot_take"
        | "jump"
        | "branch_align"
        | "alloc_local"
        | "store_local"
        | "finalize_locals"
        | "disable_ap_tracking"
        | "enable_ap_tracking"
        | "revoke_ap_tracking"
        | "function_call"
        | "unwrap_non_zero"
        | "felt252_const"
        | "felt252_add"
        | "felt252_sub"
        | "felt252_mul"
        | "felt252_div"
        | "felt252_is_zero"
        | "felt252_add_const"
        | "felt252_sub_const"
        | "felt252_mul_const"
        | "felt252_div_const"
        | "struct_construct"
        | "struct_deconstruct"
        | "struct_boxed_deconstruct"
        | "struct_snapshot_deconstruct"
        | "enum_init"
        | "enum_match"
        | "enum_boxed_match"
        | "enum_snapshot_match"
        | "enum_match_v2"
        | "into_box"
        | "local_into_box"
        | "box_forward_snapshot"
        | "unbox"
        | "array_new"
        | "array_append"
        | "array_len"
        | "array_pop_front"
        | "array_get"
        | "array_slice"
        | "span_from_tuple"
        | "ec_point_try_new_nz"
        | "ec_point_unwrap"
        | "bitwise"
        | "bool_and_impl"
        | "bool_or_impl"
        | "bool_xor_impl"
        | "bool_not_impl"
        | "bool_to_felt252"
        | "u128_is_zero"
        | "u128_guarantee_mul"
        | "u128_mul_guarantee_verify"
        | "u128_safe_divmod"
        | "u128s_from_felt252" => true,
        _ => matches!(
            name.split_once('_'),
            Some(
                (
                    "u8" | "u16" | "u32" | "u64" | "u128",
                    "const" | "eq" | "overflowing_add" | "overflowing_sub" | "sqrt" | "to_felt252"
                ) | ("u8" | "u16" | "u32" | "u64", "wide_mul" | "try_from_felt252")
            )
        ),
    }
}

/// The upstream evaluator has no fuel limit. Charge all statements of a
/// function and every possible call (even mutually exclusive branches).
/// Forward control flow within each function makes this conservative. The
/// call graph itself may point to earlier functions, but may not be cyclic.
fn finite_calls(starts: &[usize], calls: &[(usize, usize)]) -> Result<Option<&'static str>> {
    let n = starts.len() - 1;
    let mut parents = vec![Vec::new(); n];
    let mut remaining = vec![0usize; n];
    for &(caller, target) in calls {
        let callee = starts.binary_search(&target).ok().context("invalid function entry")?;
        ensure!(callee < n, "callee beyond program");
        parents[callee].push(caller);
        remaining[caller] += 1;
    }
    let mut steps = starts.windows(2).map(|w| w[1] - w[0]).collect::<Vec<_>>();
    let mut depth = vec![1usize; n];
    let mut ready = (0..n).filter(|&i| remaining[i] == 0).collect::<Vec<_>>();
    let mut done = 0;
    while let Some(i) = ready.pop() {
        done += 1;
        if steps[i] > 100_000 || depth[i] > 64 {
            return Ok(Some("<simulation budget>"));
        }
        for &j in &parents[i] {
            steps[j] = steps[j].saturating_add(steps[i]);
            depth[j] = depth[j].max(depth[i] + 1);
            remaining[j] -= 1;
            if remaining[j] == 0 {
                ready.push(j);
            }
        }
    }
    Ok((done != n).then_some("<recursive call>"))
}

fn scalar_gas_op(name: &str) -> bool {
    matches!(name, "withdraw_gas" | "redeposit_gas" | "get_available_gas")
}

fn check_domain(program: &Program, gas: bool) -> Result<HashMap<StatementIdx, i64>> {
    let mut missing = BTreeSet::new();
    let mut alignment = HashMap::new();
    let mut starts = program.funcs.iter().map(|f| f.entry_point.0).collect::<Vec<_>>();
    starts.sort_unstable();
    starts.push(program.statements.len());
    ensure!(
        starts.first() == Some(&0) && starts.windows(2).all(|w| w[0] < w[1]),
        "invalid function entries"
    );
    let mut calls = Vec::new();
    let functions: HashMap<_, _> = program.funcs.iter().map(|f| (&f.id, f.entry_point.0)).collect();
    let libs: HashMap<_, _> =
        program.libfunc_declarations.iter().map(|d| (&d.id, &d.long_id)).collect();
    ensure!(
        functions.len() == program.funcs.len() && libs.len() == program.libfunc_declarations.len(),
        "duplicate declaration"
    );
    for (pc, stmt) in program.statements.iter().enumerate() {
        let Statement::Invocation(inv) = stmt else { continue };
        let caller = starts.partition_point(|&entry| entry <= pc) - 1;
        let op = libs.get(&inv.libfunc_id).context("undeclared libfunc")?;
        let name = op.generic_id.0.as_str();
        if !(supported(name) || gas && scalar_gas_op(name)) {
            missing.insert(name);
        }
        if name == "felt252_div_const" {
            let [GenericArg::Value(k)] = op.generic_args.as_slice() else {
                bail!("invalid felt252_div_const specialization");
            };
            ensure!(cairo_vm::Felt252::from(k) != cairo_vm::Felt252::ZERO, "zero field divisor");
        }
        if name == "branch_align" || scalar_gas_op(name) {
            // Upstream wants a row even for branch_align. Metered runs
            // replace these entries using the actual Sierra gas equations.
            alignment.insert(StatementIdx(pc), 0);
        }
        for branch in &inv.branches {
            let next = match branch.target {
                GenBranchTarget::Statement(target) => target.0,
                GenBranchTarget::Fallthrough => pc + 1,
            };
            if next <= pc {
                missing.insert("<backward branch>");
            } else if next >= starts[caller + 1] {
                missing.insert("<cross-function branch>");
            }
        }
        if name == "function_call" {
            let [GenericArg::UserFunc(id)] = op.generic_args.as_slice() else {
                bail!("invalid function_call specialization");
            };
            calls.push((caller, *functions.get(id).context("missing callee")?));
        }
    }
    if let Some(gap) = finite_calls(&starts, &calls)? {
        missing.insert(gap);
    }
    ensure!(missing.is_empty(), "SIERRA-SIM-UNSUPPORTED: {missing:?}");
    Ok(alignment)
}

fn declaration<'a>(p: &'a Program, id: &ConcreteTypeId) -> Result<&'a ConcreteTypeLongId> {
    Ok(&p.type_declarations.iter().find(|d| d.id == *id).context("undeclared type")?.long_id)
}

fn is_scalar(ty: &str) -> bool {
    matches!(ty, "felt252" | "u8" | "u16" | "u32" | "u64" | "u128")
}

fn input(ty: &str, args: &mut std::slice::Iter<'_, String>) -> Result<CoreValue> {
    if ty == "RangeCheck" {
        return Ok(CoreValue::RangeCheck);
    }
    if ty == "Bitwise" {
        return Ok(CoreValue::Bitwise);
    }
    ensure!(is_scalar(ty), "SIERRA-SIM-UNSUPPORTED: parameter {ty}");
    let text = args.next().context("missing argument")?;
    ensure!(
        !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()),
        "unsigned input required"
    );
    ensure!(!text.starts_with('0') || text == "0", "noncanonical scalar");
    Ok(match ty {
        "felt252" => {
            let x = cairo_vm::Felt252::from_dec_str(text).map_err(|_| anyhow::anyhow!("felt"))?;
            ensure!(x.to_string() == *text, "noncanonical felt252");
            CoreValue::Felt252(x)
        }
        "u8" => CoreValue::Uint8(text.parse()?),
        "u16" => CoreValue::Uint16(text.parse()?),
        "u32" => CoreValue::Uint32(text.parse()?),
        "u64" => CoreValue::Uint64(text.parse()?),
        "u128" => CoreValue::Uint128(text.parse()?),
        _ => bail!("SIERRA-SIM-UNSUPPORTED: parameter {ty}"),
    })
}

fn scalar(x: &CoreValue) -> Result<String> {
    Ok(match x {
        CoreValue::Felt252(n) => n.to_string(),
        CoreValue::Uint8(n) => n.to_string(),
        CoreValue::Uint16(n) => n.to_string(),
        CoreValue::Uint32(n) => n.to_string(),
        CoreValue::Uint64(n) => n.to_string(),
        CoreValue::Uint128(n) => n.to_string(),
        _ => bail!("SIERRA-SIM-UNSUPPORTED: non-scalar simulation result"),
    })
}

fn flatten(
    p: &Program,
    ty: &ConcreteTypeLongId,
    x: &CoreValue,
    depth: usize,
    out: &mut Vec<String>,
) -> Result<()> {
    ensure!(depth > 0, "SIERRA-SIM-UNSUPPORTED: result type nesting");
    if is_scalar(ty.generic_id.0.as_str()) {
        out.push(scalar(x)?);
        return Ok(());
    }
    ensure!(ty.generic_id.0 == "Struct", "SIERRA-SIM-UNSUPPORTED: result type {}", ty.generic_id.0);
    let CoreValue::Struct(fields) = x else { bail!("expected struct") };
    let [GenericArg::UserType(_), types @ ..] = ty.generic_args.as_slice() else {
        bail!("invalid struct declaration");
    };
    ensure!(fields.len() == types.len(), "wrong struct arity");
    for (field, spec) in fields.iter().zip(types) {
        let GenericArg::Type(id) = spec else { bail!("wrong struct field") };
        flatten(p, declaration(p, id)?, field, depth - 1, out)?;
    }
    Ok(())
}

fn output(
    p: &Program,
    ty: &ConcreteTypeLongId,
    x: &CoreValue,
) -> Result<(&'static str, Vec<String>)> {
    let mut out = Vec::new();
    if ty.generic_id.0 != "Enum" {
        flatten(p, ty, x, 64, &mut out)?;
        return Ok(("success", out));
    }
    let Some(GenericArg::UserType(name)) = ty.generic_args.first() else {
        bail!("enum lacks a user type");
    };
    ensure!(
        name.debug_name.as_ref().is_some_and(|s| s.starts_with("core::panics::PanicResult::")),
        "SIERRA-SIM-UNSUPPORTED: non-panic enum result"
    );
    let CoreValue::Enum { value, index } = x else { bail!("expected PanicResult") };
    let CoreValue::Struct(fields) = value.as_ref() else { bail!("expected panic tuple") };
    match (index, fields.as_slice()) {
        (0, _) => {
            let Some(GenericArg::Type(id)) = ty.generic_args.get(1) else {
                bail!("missing success type");
            };
            flatten(p, declaration(p, id)?, value, 64, &mut out)?;
            Ok(("success", out))
        }
        (1, [CoreValue::Struct(unit), CoreValue::Array(data)]) if unit.is_empty() => {
            Ok(("panic", data.iter().map(scalar).collect::<Result<_>>()?))
        }
        _ => bail!("SIERRA-SIM-UNSUPPORTED: panic payload"),
    }
}

/// Compute scalar charges directly from upstream Sierra metadata.
/// No compilation to CASM, VM output or certificate is an input here.
/// Bound every possible credit using the same whole-call-tree step budget.
fn initial_gas(
    program: &Program,
    id: &cairo_lang_sierra::ids::FunctionId,
    available: usize,
    charges: &mut HashMap<StatementIdx, i64>,
) -> Result<i64> {
    let registry = ProgramRegistryInfo::new(program)?;
    let info = calc_metadata(program, &registry, MetadataComputationConfig::default())?.gas_info;
    let costs = info.function_costs.get(id).context("missing metered entry cost")?;
    ensure!(
        costs.iter().all(|(key, v)| *key == CostTokenType::Const || *v == 0),
        "SIERRA-SIM-UNSUPPORTED: builtin-priced entry"
    );
    let fee = costs.get(&CostTokenType::Const).copied().unwrap_or(0);
    let budget = i64::try_from(available)?;
    ensure!(fee >= 0 && budget >= fee, "insufficient gas for entry");
    let start = budget - fee;
    for (i, amount) in charges {
        let cost = |token| info.variable_values.get(&(*i, token)).copied().unwrap_or(0);
        ensure!(
            CostTokenType::iter_precost().all(|t| cost(*t) == 0),
            "SIERRA-SIM-UNSUPPORTED: builtin-priced operation"
        );
        let k = cost(CostTokenType::Const);
        ensure!(k >= 0 && k <= (i64::MAX - start) / 100_000, "unbounded scalar gas credit");
        *amount = k;
    }
    Ok(start)
}

// Upstream's public run() exposes only final values. Replay the same core
// primitives to expose edge choices and reject unless all outputs match
// run(), including opaque tokens, aggregates and panic payloads.
struct Observer<'a> {
    program: &'a Program,
    charges: &'a HashMap<StatementIdx, i64>,
    info: ProgramRegistryInfo,
}

fn consume(vars: &mut HashMap<VarId, CoreValue>, ids: &[VarId]) -> Result<Vec<CoreValue>> {
    ids.iter().map(|id| vars.remove(id).context("trace used a dead variable")).collect()
}

impl Observer<'_> {
    fn call(
        &self,
        function: &Function,
        inputs: Vec<CoreValue>,
        path: &mut Vec<(usize, usize)>,
    ) -> Result<Vec<CoreValue>> {
        ensure!(function.params.len() == inputs.len(), "wrong trace parameter count");
        let mut vars = HashMap::new();
        for (parameter, value) in function.params.iter().zip(inputs) {
            ensure!(vars.insert(parameter.id.clone(), value).is_none(), "duplicate parameter");
        }
        let mut pc = function.entry_point;
        loop {
            let index = path.len();
            ensure!(index < 100_000, "trace budget exhausted");
            path.push((pc.0, 0));
            match self.program.get_statement(pc).context("trace left program")? {
                Statement::Return(names) => {
                    let results = consume(&mut vars, names)?;
                    ensure!(vars.is_empty(), "trace leaves live variables");
                    return Ok(results);
                }
                Statement::Invocation(inv) => {
                    let op = self.info.registry.get_libfunc(&inv.libfunc_id)?;
                    let values = consume(&mut vars, &inv.args)?;
                    let (out, branch) = if let CoreConcreteLibfunc::FunctionCall(call) = op {
                        (self.call(&call.function, values, path)?, 0)
                    } else {
                        simulation::core::simulate(
                            op,
                            values,
                            || self.charges.get(&pc).copied(),
                            |_, _| Err(simulation::LibfuncSimulationError::WrongArgType),
                        )?
                    };
                    path[index].1 = branch;
                    let edge = inv.branches.get(branch).context("trace branch out of bounds")?;
                    ensure!(edge.results.len() == out.len(), "trace result arity mismatch");
                    for (name, value) in edge.results.iter().zip(out) {
                        ensure!(vars.insert(name.clone(), value).is_none(), "trace result alias");
                    }
                    pc = pc.next(edge.target);
                }
            }
        }
    }
}

/// Simulate one unmetered entry. Reject unknown and ambiguous entry points.
pub fn run(p: &Program, suffix: &str, args: &[String]) -> Result<Report> {
    run_budget(p, suffix, args, None, false)
}

/// Optional scalar gas uses the same pre-entry budget as the upstream VM.
pub fn run_budget(
    p: &Program,
    suffix: &str,
    args: &[String],
    available_gas: Option<usize>,
    trace: bool,
) -> Result<Report> {
    let mut alignment = check_domain(p, available_gas.is_some())?;
    let mut entries = p.funcs.iter().filter(|f| f.id.to_string().ends_with(suffix));
    let f = entries.next().context("unknown entry")?;
    ensure!(entries.next().is_none(), "ambiguous entry");
    let initial = available_gas.map(|n| initial_gas(p, &f.id, n, &mut alignment)).transpose()?;
    let mut supplied = initial;
    let mut args = args.iter();
    let inputs = f
        .params
        .iter()
        .map(|arg| {
            let name = declaration(p, &arg.ty)?.generic_id.0.as_str();
            if name == "GasBuiltin" && initial.is_some() {
                return Ok(CoreValue::GasBuiltin(
                    supplied.take().context("multiple gas arguments")?,
                ));
            }
            input(name, &mut args)
        })
        .collect::<Result<Vec<_>>>()?;
    ensure!(args.next().is_none(), "extra arguments");
    ensure!(supplied.is_none(), "metered execution requires a gas argument");
    let replay = trace.then(|| inputs.clone());
    let outputs = simulation::run(p, &alignment, &f.id, inputs)?;
    let trace = if let Some(values) = replay {
        let observer =
            Observer { program: p, charges: &alignment, info: ProgramRegistryInfo::new(p)? };
        let mut path = Vec::new();
        ensure!(observer.call(f, values, &mut path)? == outputs, "upstream trace replay diverged");
        Some(path)
    } else {
        None
    };
    ensure!(outputs.len() == f.signature.ret_types.len(), "wrong result arity");
    let mut result = None;
    let mut gas = None;
    for (ty, x) in f.signature.ret_types.iter().zip(&outputs) {
        let ty = declaration(p, ty)?;
        if ty.generic_id.0 == "RangeCheck" {
            ensure!(*x == CoreValue::RangeCheck, "missing range-check token");
        } else if ty.generic_id.0 == "Bitwise" {
            ensure!(*x == CoreValue::Bitwise, "missing bitwise token");
        } else if ty.generic_id.0 == "GasBuiltin" {
            let CoreValue::GasBuiltin(counter) = x else { bail!("missing gas token") };
            ensure!(gas.is_none() && *counter >= 0, "invalid gas result");
            gas = Some(counter.to_string());
        } else {
            ensure!(result.is_none(), "SIERRA-SIM-UNSUPPORTED: multiple explicit outputs");
            result = Some(output(p, ty, x)?);
        }
    }
    let (status, values) = result.context("expected an explicit output")?;
    ensure!(gas.is_some() == initial.is_some(), "unbalanced gas result");
    Ok(Report {
        upstream: crate::UPSTREAM_VERSION,
        entry: f.id.to_string(),
        status,
        values,
        gas,
        trace,
        entry_gas: initial.map(|n| n.to_string()),
    })
}
