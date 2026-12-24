//! The local gas costs of a Sierra program (`hc-meta/gas-costs/v1`) supply the Lean
//! solver with inputs for recomputing gas metadata (`hc-meta/gas/v1`). The checker CLI
//! accepts this table through `--costs` and compares with `--meta` when supplied.
//!
//! Upstream's postcost solver (`cairo-lang-sierra-gas-2.22.0/src/compute_costs.rs`) runs over a
//! `BranchCost` per branch of every statement. The checker derives each branch's *kind* from the
//! Sierra itself (`function_call`, `branch_align`, `withdraw_gas`, `withdraw_gas_all`,
//! `redeposit_gas`, `get_unspent_gas`, else regular) and applies upstream's formulas for the
//! non-regular kinds. What it cannot derive is written here:
//!
//! * `libfuncs`: per concrete libfunc, the constant cost of every branch of a regular libfunc and
//!   of `function_call` (upstream's private `core_libfunc_cost_base` table, read through the public
//!   `core_libfunc_cost` with an empty `GasInfo`, so no solver output enters);
//! * `ap_changes`: per `branch_align` statement, upstream's ap-change variable (the alignment,
//!   also checked against the bytecode by the v1 certificate's `align`);
//! * `token_usages`: per `withdraw_gas` / `withdraw_gas_all` / `redeposit_gas` /
//!   `get_unspent_gas` statement, upstream's precost token usages (builtin tokens, in
//!   `CostTokenType::iter_precost` order).
//!
//! None of these is an amount the solver assigns; the amounts (`hc-meta/gas/v1`) are what the
//! checker recomputes and compares.

use anyhow::{Result, anyhow};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_sierra::extensions::circuit::CircuitInfo;
use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{Program, Statement, StatementIdx};
use cairo_lang_sierra_gas::core_libfunc_cost::{InvocationCostInfoProvider, core_libfunc_cost};
use cairo_lang_sierra_gas::gas_info::GasInfo;
use cairo_lang_sierra_to_casm::circuit::CircuitsInfo;
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use serde_json::{Value, json};

/// Format tag of [`gas_costs`].
pub const GAS_COSTS_FORMAT: &str = "hc-meta/gas-costs/v1";

/// Generic ids whose branch costs the checker computes itself (not table entries).
pub(crate) const SOLVER_KINDS: [&str; 7] = [
    "branch_align",
    "withdraw_gas",
    "withdraw_gas_all",
    "redeposit_gas",
    "get_unspent_gas",
    "coupon_buy",
    "coupon_refund",
];

/// Type sizes and circuits for `core_libfunc_cost`; no ap change, no token usage.
pub(crate) struct Probe<'a> {
    pub(crate) info: &'a ProgramRegistryInfo,
    pub(crate) circuits: &'a CircuitsInfo,
}

impl InvocationCostInfoProvider for Probe<'_> {
    fn type_size(&self, ty: &ConcreteTypeId) -> usize {
        usize::try_from(self.info.type_sizes[ty]).expect("Sierra type sizes are nonnegative")
    }

    fn token_usages(&self, _token_type: CostTokenType) -> usize {
        0
    }

    fn ap_change_var_value(&self) -> usize {
        0
    }

    fn circuit_info(&self, ty: &ConcreteTypeId) -> &CircuitInfo {
        &self.circuits.circuits[ty]
    }
}

/// The local gas costs of `program` (see the module documentation).
pub fn gas_costs(program: &Program, sierra_bytes: &[u8]) -> Result<Value> {
    gas_costs_config(program, sierra_bytes, MetadataComputationConfig::default())
}

/// Derive local costs for the given solver configuration. The caller adds
/// the entry constraints separately to the verifier's v2 cost document.
pub fn gas_costs_config(
    program: &Program,
    sierra_bytes: &[u8],
    config: MetadataComputationConfig,
) -> Result<Value> {
    let builder = RunnableBuilder::new(program.clone(), Some(config))?;
    let metadata = builder.metadata();
    let info = ProgramRegistryInfo::new(program).map_err(|e| anyhow!("registry: {e}"))?;
    let circuits =
        CircuitsInfo::new(&info.registry, program.type_declarations.iter().map(|t| &t.id))
            .map_err(|e| anyhow!("circuits: {e:?}"))?;
    let probe = Probe { info: &info, circuits: &circuits };
    let empty = GasInfo {
        variable_values: OrderedHashMap::default(),
        function_costs: OrderedHashMap::default(),
    };

    let mut libfuncs = Vec::new();
    for decl in &program.libfunc_declarations {
        let generic = decl.long_id.generic_id.to_string();
        if SOLVER_KINDS.contains(&generic.as_str()) {
            continue;
        }
        let libfunc =
            info.registry.get_libfunc(&decl.id).map_err(|e| anyhow!("libfunc {}: {e}", decl.id))?;
        let costs = core_libfunc_cost(&empty, StatementIdx(0), libfunc, &probe);
        let branch_constants: Vec<i64> =
            costs.iter().map(|c| c.get(&CostTokenType::Const).copied().unwrap_or(0)).collect();
        libfuncs
            .push(json!({ "id": decl.id.id, "generic": generic, "branches": branch_constants }));
    }

    let generic_of = |id: &cairo_lang_sierra::ids::ConcreteLibfuncId| {
        program
            .libfunc_declarations
            .iter()
            .find(|d| &d.id == id)
            .map(|d| d.long_id.generic_id.to_string())
            .unwrap_or_default()
    };
    let mut ap_changes = Vec::new();
    let mut token_usages = Vec::new();
    for (idx, statement) in program.statements.iter().enumerate() {
        let Statement::Invocation(invocation) = statement else { continue };
        let generic = generic_of(&invocation.libfunc_id);
        let sidx = StatementIdx(idx);
        if generic == "branch_align" {
            let ap = metadata.ap_change_info.variable_values.get(&sidx).copied().unwrap_or(0);
            ap_changes.push(json!({ "statement": idx, "ap_change": ap }));
        } else if matches!(
            generic.as_str(),
            "withdraw_gas" | "withdraw_gas_all" | "redeposit_gas" | "get_unspent_gas"
        ) {
            let usages: Vec<i64> = CostTokenType::iter_precost()
                .map(|t| metadata.gas_info.variable_values.get(&(sidx, *t)).copied().unwrap_or(0))
                .collect();
            token_usages.push(json!({ "statement": idx, "usages": usages }));
        }
    }

    Ok(json!({
        "format": GAS_COSTS_FORMAT,
        "upstream": format!("cairo-lang-{}", crate::UPSTREAM_VERSION),
        "sierra_sha256": hc_core::digest::sha256_hex(sierra_bytes),
        "libfuncs": libfuncs,
        "ap_changes": ap_changes,
        "token_usages": token_usages,
    }))
}
