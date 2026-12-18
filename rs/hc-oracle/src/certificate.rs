//! The oracle's Sierra→CASM certificates: what upstream itself knows about its own lowering.
//!
//! Upstream records, while lowering Sierra to CASM, where every statement lands, where every
//! branch goes, the ap change and gas cost of every branch, and the hints it emitted
//! (`cairo-lang-sierra-to-casm-2.22.0/src/compiler.rs`, `SierraStatementDebugInfo` and
//! `InvokeStatementDebugInfo`; `src/metadata.rs`, `Metadata`).
//!
//! [`sierra_casm`] (this module) is that record of the lowering, in the vocabulary of the v1 certificate, under the
//! format `hc-cert/sierra-casm/v1-draft` (`hc-oracle cert --draft`): per function its entry, ap
//! change and gas; per statement its `pc_range`, generic libfunc, branch targets, ap changes and
//! gas costs, and its hints with their output cells. No checker reads it. It is the source of
//! *facts* the forgery operators use to find sites (`hc-conform`); the certificate the checker
//! validates is [`v1`].

use anyhow::{Context, Result, anyhow};
use cairo_lang_casm::ap_change::ApChange;
use cairo_lang_casm::hints::Hint;
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_sierra::extensions::gas::{CostTokenMap, CostTokenType};
use cairo_lang_sierra::program::{BranchTarget, Program, Statement};
use cairo_lang_sierra_to_casm::compiler::{SierraStatementDebugInfo, StatementKindDebugInfo};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use serde_json::{Map, Value, json};

pub mod v1;

/// Format tag of the certificate this module emits.
pub const FORMAT: &str = "hc-cert/sierra-casm/v1-draft";

/// Format tag of [`gas_meta`].
pub const GAS_META_FORMAT: &str = "hc-meta/gas/v1";

/// Upstream's gas metadata for the checker (`hc-check --meta`): for each withdrawal,
/// redeposit or unspent gas query, the builtin counts in precost order (omitted when
/// all zero) and the constant amount upstream's gas solver assigns it
/// (`gas_info.variable_values[(idx, CostTokenType::Const)]`, 0 when absent, exactly as
/// `token_usages` reads it in `cairo-lang-sierra-to-casm-2.22.0/src/invocations/mod.rs`).
///
/// This is the one input the checker takes from upstream rather than re-deriving: the gas
/// amounts change what those statements mean, so they must not come from the certificate or the
/// code under check (review2 finding 1). `sierra_sha256` is the SHA-256 of the Sierra file the
/// amounts were computed from (`sierra_bytes`); the checker recomputes it from the file under
/// check and rejects metadata for any other program (OBL-META-BIND).
pub fn gas_meta(program: &Program, sierra_bytes: &[u8]) -> Result<Value> {
    gas_meta_with_config(program, sierra_bytes, MetadataComputationConfig::default())
}

/// Export gas observations with the requested upstream cost constraints.
/// The observations do not certify or bind externally provided entry costs.
pub fn gas_meta_with_config(
    program: &Program,
    sierra_bytes: &[u8],
    config: MetadataComputationConfig,
) -> Result<Value> {
    let builder = RunnableBuilder::new(program.clone(), Some(config))?;
    let values = &builder.metadata().gas_info.variable_values;
    let mut gas = Vec::new();
    let mut token_usages = Vec::new();
    for (idx, statement) in program.statements.iter().enumerate() {
        let Statement::Invocation(invocation) = statement else { continue };
        let generic = program
            .libfunc_declarations
            .iter()
            .find(|d| d.id == invocation.libfunc_id)
            .map(|d| d.long_id.generic_id.to_string())
            .ok_or_else(|| anyhow!("undeclared libfunc at statement {idx}"))?;
        if !matches!(
            generic.as_str(),
            "withdraw_gas" | "withdraw_gas_all" | "redeposit_gas" | "get_unspent_gas"
        ) {
            continue;
        }
        let amount = values
            .get(&(cairo_lang_sierra::program::StatementIdx(idx), CostTokenType::Const))
            .copied()
            .unwrap_or(0);
        let amount = u64::try_from(amount).context("negative gas amount")?;
        gas.push(json!({ "statement": idx, "amount": amount }));
        let usages: Vec<i64> = CostTokenType::iter_precost()
            .map(|t| {
                values
                    .get(&(cairo_lang_sierra::program::StatementIdx(idx), *t))
                    .copied()
                    .unwrap_or(0)
            })
            .collect();
        if usages.iter().any(|v| *v < 0) {
            return Err(anyhow!("negative builtin count at statement {idx}"));
        }
        if usages.iter().any(|v| *v != 0) {
            token_usages.push(json!({ "statement": idx, "usages": usages }));
        }
    }
    let mut result = json!({
        "format": GAS_META_FORMAT,
        "upstream": format!("cairo-lang-{}", crate::UPSTREAM_VERSION),
        "sierra_sha256": hc_core::digest::sha256_hex(sierra_bytes),
        "gas": gas,
    });
    if !token_usages.is_empty() {
        result["token_usages"] = Value::Array(token_usages);
    }
    Ok(result)
}

/// Builds the oracle certificate of `program` (canonicalise with `hc_core::to_canonical`).
pub fn sierra_casm(program: &Program) -> Result<Value> {
    let builder =
        RunnableBuilder::new(program.clone(), Some(MetadataComputationConfig::default()))?;
    let casm = builder.casm_program();
    let metadata = builder.metadata();
    let info = &casm.debug_info.sierra_statement_info;
    let start_of = |idx: usize| -> Result<usize> {
        info.get(idx).map(|s| s.start_offset).ok_or_else(|| anyhow!("no statement {idx}"))
    };

    let mut pcs = Vec::with_capacity(casm.instructions.len());
    let mut pc = 0;
    for instruction in &casm.instructions {
        pcs.push(pc);
        pc += instruction.body.op_size();
    }

    let functions = program
        .funcs
        .iter()
        .map(|function| {
            let ap_change = metadata
                .ap_change_info
                .function_ap_change
                .get(&function.id)
                .map_or_else(|| json!("unknown"), |n| json!({ "known": n }));
            let gas = metadata
                .gas_info
                .function_costs
                .get(&function.id)
                .map_or_else(|| Value::Object(Map::new()), tokens);
            Ok(json!({
                "id": function.id.to_string(),
                "entry_statement": function.entry_point.0,
                "entry_pc": start_of(function.entry_point.0)?,
                "ap_change": ap_change,
                "gas": gas,
            }))
        })
        .collect::<Result<Vec<_>>>()?;

    let mut statements = Vec::with_capacity(program.statements.len());
    for (idx, (statement, debug)) in program.statements.iter().zip(info).enumerate() {
        let hints = casm
            .instructions
            .iter()
            .zip(&pcs)
            .filter(|(_, pc)| (debug.start_offset..debug.end_offset).contains(*pc))
            .flat_map(|(instruction, pc)| instruction.hints.iter().map(move |h| (pc, h)))
            .map(|(pc, hint)| hint_entry(*pc, hint))
            .collect::<Result<Vec<_>>>()?;
        let (implementation, branches) = match (statement, &debug.additional_kind_info) {
            (Statement::Return(_), _) => (json!("return"), Vec::new()),
            (Statement::Invocation(invocation), StatementKindDebugInfo::Invoke(invoke)) => {
                let generic = program
                    .libfunc_declarations
                    .iter()
                    .find(|d| d.id == invocation.libfunc_id)
                    .map(|d| d.long_id.generic_id.to_string())
                    .ok_or_else(|| anyhow!("undeclared libfunc at statement {idx}"))?;
                let branches = invocation
                    .branches
                    .iter()
                    .zip(&invoke.result_branch_changes)
                    .map(|(branch, changes)| {
                        let target_pc = match branch.target {
                            BranchTarget::Fallthrough => debug.end_offset,
                            BranchTarget::Statement(target) => start_of(target.0)?,
                        };
                        Ok(json!({
                            "target_pc": target_pc,
                            "ap_change": ap_change_json(changes.ap_change),
                            "gas_cost": tokens(&changes.gas_cost),
                        }))
                    })
                    .collect::<Result<Vec<_>>>()?;
                let implementation = json!({
                    "libfunc": generic,
                    "concrete": invocation.libfunc_id.to_string(),
                });
                (implementation, branches)
            }
            (Statement::Invocation(_), StatementKindDebugInfo::Return(_)) => {
                return Err(anyhow!("statement {idx}: invocation with return debug info"));
            }
        };
        statements.push(statement_entry(idx, debug, &implementation, &branches, &hints));
    }

    Ok(json!({
        "format": FORMAT,
        "upstream": format!("cairo-lang-{}", crate::UPSTREAM_VERSION),
        "libfunc_registry": format!("cairo-lang-sierra-{}", crate::UPSTREAM_VERSION),
        "functions": functions,
        "statements": statements,
    }))
}

fn statement_entry(
    idx: usize,
    debug: &SierraStatementDebugInfo,
    implementation: &Value,
    branches: &[Value],
    hints: &[Value],
) -> Value {
    json!({
        "idx": idx,
        "pc_range": [debug.start_offset, debug.end_offset],
        "impl": implementation,
        "branches": branches,
        "hints": hints,
    })
}

fn ap_change_json(change: ApChange) -> Value {
    match change {
        ApChange::Known(n) => json!({ "known": n }),
        ApChange::Unknown => json!("unknown"),
    }
}

fn tokens(costs: &CostTokenMap<i64>) -> Value {
    Value::Object(costs.iter().map(|(token, cost)| (token.name(), json!(cost))).collect())
}

/// `{pc, kind, outputs}` for one hint. Outputs are the cells the hint writes: the fields of the
/// hint whose value is a bare cell reference. Inputs are always wrapped (`Deref`, `DoubleDeref`,
/// `Immediate`, `BinOp`), so a bare `{register, offset}` object at the top level of the hint's
/// fields is an output by construction of upstream's hint types
/// (`cairo-lang-casm-2.22.0/src/hints/mod.rs`).
fn hint_entry(pc: usize, hint: &Hint) -> Result<Value> {
    let serialised = serde_json::to_value(hint).context("serialising a hint")?;
    let (kind, fields) = match &serialised {
        Value::Object(map) if map.len() == 1 => {
            map.iter().next().map(|(k, v)| (k.clone(), v.clone())).unwrap_or_default()
        }
        Value::String(unit) => (unit.clone(), Value::Null),
        other => return Err(anyhow!("unexpected hint shape {other}")),
    };
    let mut outputs = Vec::new();
    if let Value::Object(fields) = fields {
        for value in fields.values() {
            if let Some(cell) = cell_name(value) {
                outputs.push(Value::String(cell));
            }
        }
    }
    Ok(json!({ "pc": pc, "kind": kind, "outputs": outputs }))
}

/// `[ap+0]` / `[fp-3]` for a bare serialised `CellRef`.
fn cell_name(value: &Value) -> Option<String> {
    let map = value.as_object()?;
    if map.len() != 2 {
        return None;
    }
    let register = match map.get("register")?.as_str()? {
        "AP" => "ap",
        "FP" => "fp",
        _ => return None,
    };
    let offset = map.get("offset")?.as_i64()?;
    Some(if offset < 0 {
        format!("[{register}{offset}]")
    } else {
        format!("[{register}+{offset}]")
    })
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::{FORMAT, cell_name, sierra_casm};

    #[test]
    fn names_bare_cells_only() {
        assert_eq!(cell_name(&json!({ "register": "AP", "offset": 0 })).as_deref(), Some("[ap+0]"));
        assert_eq!(
            cell_name(&json!({ "register": "FP", "offset": -3 })).as_deref(),
            Some("[fp-3]")
        );
        assert_eq!(cell_name(&json!({ "Deref": { "register": "AP", "offset": 0 } })), None);
    }

    /// On a corpus program: statements tile the code, every branch lands on a statement start,
    /// and every hint lies inside its statement.
    #[test]
    fn layout_is_consistent_on_loop_sum() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|dir| dir.ends_with("rs"))
            .expect("workspace under rs")
            .join("../conformance/corpus/loop_sum/program.sierra.json");
        let program = crate::sierra::read_json(&path).unwrap();
        let cert = sierra_casm(&program).unwrap();
        assert_eq!(cert["format"], FORMAT);
        let statements = cert["statements"].as_array().unwrap();
        let range = |s: &serde_json::Value| {
            (s["pc_range"][0].as_u64().unwrap(), s["pc_range"][1].as_u64().unwrap())
        };
        let starts: Vec<u64> = statements.iter().map(|s| range(s).0).collect();
        for pair in statements.windows(2) {
            assert_eq!(range(&pair[0]).1, range(&pair[1]).0);
        }
        for s in statements {
            let (start, end) = range(s);
            for b in s["branches"].as_array().unwrap() {
                let target = b["target_pc"].as_u64().unwrap();
                assert!(starts.contains(&target) || target == end);
            }
            for h in s["hints"].as_array().unwrap() {
                assert!((start..end).contains(&h["pc"].as_u64().unwrap()));
            }
        }
    }
}
