//! What upstream says about each declared operation of a program: signature, reference kinds,
//! `ap` changes and prices. The conformance runner compares this with the shared descriptions.

use std::collections::BTreeMap;

use anyhow::{Result, anyhow};
use cairo_lang_sierra::extensions::ConcreteLibfunc;
use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::extensions::lib_func::{
    DeferredOutputKind, OutputVarReferenceInfo, SierraApChange,
};
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{Program, StatementIdx};
use cairo_lang_sierra_ap_change::ApChange;
use cairo_lang_sierra_ap_change::core_libfunc_ap_change::{
    InvocationApChangeInfoProvider, core_libfunc_ap_change,
};
use cairo_lang_sierra_gas::core_libfunc_cost::core_libfunc_cost;
use cairo_lang_sierra_gas::gas_info::GasInfo;
use cairo_lang_sierra_to_casm::circuit::CircuitsInfo;
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

use crate::gas_costs::{Probe, SOLVER_KINDS};

/// One declared operation, in neutral terms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Operation {
    /// The declaration's id.
    pub id: u64,
    /// Its generic id.
    pub generic: String,
    /// Parameter types.
    pub params: Vec<u64>,
    /// The branch that falls through.
    pub fallthrough: Option<usize>,
    /// Its branches.
    pub branches: Vec<Branch>,
}

/// One branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Branch {
    /// Output types with their reference kinds.
    pub outputs: Vec<(u64, String)>,
    /// The signature's `ap` change.
    pub signature_ap: String,
    /// The code's `ap` change, with no builtin tokens.
    pub ap: String,
    /// The price by resource. `None` where only the gas solver knows it.
    pub price: Option<BTreeMap<&'static str, i64>>,
}

struct Sizes<'a>(&'a ProgramRegistryInfo);

impl InvocationApChangeInfoProvider for Sizes<'_> {
    fn type_size(&self, ty: &ConcreteTypeId) -> usize {
        usize::try_from(self.0.type_sizes[ty]).expect("Sierra type sizes are nonnegative")
    }

    fn token_usages(&self, _: CostTokenType) -> usize {
        0
    }
}

fn reference(info: &OutputVarReferenceInfo) -> String {
    match info {
        OutputVarReferenceInfo::SameAsParam { param_idx } => format!("same {param_idx}"),
        OutputVarReferenceInfo::PartialParam { param_idx } => format!("part {param_idx}"),
        OutputVarReferenceInfo::NewTempVar { idx } => format!("temp {idx}"),
        OutputVarReferenceInfo::NewLocalVar => "local".into(),
        OutputVarReferenceInfo::Deferred(DeferredOutputKind::Const) => "const".into(),
        OutputVarReferenceInfo::Deferred(DeferredOutputKind::AddConst) => "add".into(),
        OutputVarReferenceInfo::Deferred(DeferredOutputKind::Generic) => "generic".into(),
        OutputVarReferenceInfo::SimpleDerefs => "cells".into(),
        OutputVarReferenceInfo::ZeroSized => "none".into(),
    }
}

fn resource(token: CostTokenType) -> &'static str {
    match token {
        CostTokenType::Const => "const",
        CostTokenType::Pedersen => "pedersen",
        CostTokenType::Poseidon => "poseidon",
        CostTokenType::Bitwise => "bitwise",
        CostTokenType::EcOp => "ecop",
        CostTokenType::AddMod => "addmod",
        CostTokenType::MulMod => "mulmod",
        CostTokenType::Blake => "blake",
        _ => "other",
    }
}

/// Every declared operation of `program`, in declaration order.
pub fn operations(program: &Program) -> Result<Vec<Operation>> {
    let info = ProgramRegistryInfo::new(program).map_err(|e| anyhow!("registry: {e}"))?;
    let circuits =
        CircuitsInfo::new(&info.registry, program.type_declarations.iter().map(|t| &t.id))
            .map_err(|e| anyhow!("circuits: {e:?}"))?;
    let probe = Probe { info: &info, circuits: &circuits };
    let empty = GasInfo {
        variable_values: OrderedHashMap::default(),
        function_costs: OrderedHashMap::default(),
    };
    let mut out = Vec::with_capacity(program.libfunc_declarations.len());
    for declaration in &program.libfunc_declarations {
        let generic = declaration.long_id.generic_id.to_string();
        let libfunc = info
            .registry
            .get_libfunc(&declaration.id)
            .map_err(|e| anyhow!("libfunc {}: {e}", declaration.id))?;
        let changes = core_libfunc_ap_change(libfunc, &Sizes(&info));
        let signatures = libfunc.branch_signatures();
        let prices = if SOLVER_KINDS.contains(&generic.as_str()) {
            vec![None; signatures.len()]
        } else {
            core_libfunc_cost(&empty, StatementIdx(0), libfunc, &probe)
                .into_iter()
                .map(|cost| {
                    let nonzero = cost.iter().filter(|(_, n)| **n != 0);
                    Some(nonzero.map(|(t, n)| (resource(*t), *n)).collect())
                })
                .collect()
        };
        anyhow::ensure!(
            changes.len() == signatures.len() && prices.len() == signatures.len(),
            "{generic}: upstream branch counts differ"
        );
        let branches = signatures
            .iter()
            .zip(changes)
            .zip(prices)
            .map(|((signature, change), price)| Branch {
                outputs: signature
                    .vars
                    .iter()
                    .map(|var| (var.ty.id, reference(&var.ref_info)))
                    .collect(),
                signature_ap: match &signature.ap_change {
                    SierraApChange::Unknown => "unknown".into(),
                    SierraApChange::Known { new_vars_only } => format!("known {new_vars_only}"),
                    SierraApChange::BranchAlign => "align".into(),
                    SierraApChange::FunctionCall(f) => format!("call {}", f.id),
                },
                ap: match change {
                    ApChange::Unknown => "unknown".into(),
                    ApChange::Known(n) => format!("known {n}"),
                    ApChange::FromMetadata => "align".into(),
                    ApChange::AtLocalsFinalization(n) => format!("locals {n}"),
                    ApChange::FunctionCall(f) => format!("call {}", f.id),
                    ApChange::FinalizeLocals => "finalize".into(),
                    ApChange::EnableApTracking => "enable".into(),
                    ApChange::DisableApTracking => "disable".into(),
                },
                price,
            })
            .collect();
        out.push(Operation {
            id: declaration.id.id,
            generic,
            params: libfunc.param_signatures().iter().map(|p| p.ty.id).collect(),
            fallthrough: libfunc.fallthrough(),
            branches,
        });
    }
    Ok(out)
}
