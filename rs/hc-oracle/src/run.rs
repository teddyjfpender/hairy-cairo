//! Running a Sierra entry point on the upstream VM and reporting resources.

use anyhow::{Result, anyhow};
use cairo_lang_runner::{RunResultValue, SierraCasmRunner, StarknetState};
use cairo_lang_sierra::program::Program;
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use hc_core::ResourceReport;
use serde::Serialize;

/// Gas made available to the entry point. Large enough never to bind for corpus programs.
pub const AVAILABLE_GAS: usize = 1 << 40;

/// Outcome of a run.
#[derive(Debug, Clone, Serialize)]
pub struct RunReport {
    /// Entry point that ran.
    pub entry: String,
    /// `success` or `panic`.
    pub status: &'static str,
    /// Returned (or panic) values as decimal felts.
    pub values: Vec<String>,
    /// Resources consumed.
    pub resources: ResourceReport,
}

/// Runs the function whose name ends with `entry_suffix` with no user arguments.
pub fn run(program: &Program, entry_suffix: &str, bytecode_len: u64) -> Result<RunReport> {
    let runner = SierraCasmRunner::new(
        program.clone(),
        Some(MetadataComputationConfig::default()),
        OrderedHashMap::default(),
        None,
    )?;
    let function = runner.find_function(entry_suffix)?;
    let entry = function.id.to_string();
    let result = runner
        .run_function_with_starknet_context(
            function,
            vec![],
            Some(AVAILABLE_GAS),
            StarknetState::default(),
        )
        .map_err(|err| anyhow!("run of {entry} failed: {err}"))?;
    let basic = &result.used_resources.basic_resources;
    let (status, values) = match &result.value {
        RunResultValue::Success(values) => ("success", values),
        RunResultValue::Panic(values) => ("panic", values),
    };
    Ok(RunReport {
        entry,
        status,
        values: values.iter().map(ToString::to_string).collect(),
        resources: ResourceReport {
            steps: u64::try_from(basic.n_steps)?,
            memory_holes: u64::try_from(basic.n_memory_holes)?,
            builtins: basic
                .builtin_instance_counter
                .iter()
                .filter(|(_, count)| **count > 0)
                .map(|(name, count)| Ok((name.to_string(), u64::try_from(*count)?)))
                .collect::<Result<_>>()?,
            bytecode_len,
        },
    })
}
