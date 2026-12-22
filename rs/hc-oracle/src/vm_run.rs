//! One complete run on the upstream VM, before relocation.
//!
//! The VM works on relocatable values, `(segment, offset)`. A relocated trace
//! has lost the segment of every pointer. `tools/check_vm_contracts.lean`
//! needs both views to test the memory contracts of `docs/spec/02-trust-base.md`
//! on a real run, so this module writes the run as the VM held it: every
//! segment cell by cell, the registers of every step, and the segments that
//! each hint created. The reader does the relocation.

use std::any::Any;
use std::collections::HashMap;
use std::sync::Arc;

use anyhow::{Result, anyhow, ensure};
use cairo_lang_runner::casm_run::{build_cairo_runner, run_function_with_runner};
use cairo_lang_runner::{
    CairoHintProcessor, PreparedStarknetContext, SierraCasmRunner, initialize_vm,
};
use cairo_lang_sierra::program::Program;
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::Felt252;
use cairo_vm::hint_processor::hint_processor_definition::{
    HintProcessor, HintProcessorLogic, HintReference,
};
use cairo_vm::serde::deserialize_program::ApTracking;
use cairo_vm::types::builtin_name::BuiltinName;
use cairo_vm::types::exec_scope::ExecutionScopes;
use cairo_vm::types::relocatable::MaybeRelocatable;
use cairo_vm::vm::errors::hint_errors::HintError;
use cairo_vm::vm::errors::vm_errors::VirtualMachineError;
use cairo_vm::vm::runners::builtin_runner::BuiltinRunner;
use cairo_vm::vm::runners::cairo_runner::{ResourceTracker, RunResources};
use cairo_vm::vm::vm_core::VirtualMachine;
use serde::Serialize;
use serde_json::{Value, json};

use crate::run::{CasmProgram, CasmRun, prepare_casm, prepare_executable, run_casm};

/// Step limit of a recorded run. No corpus program comes near it.
const MAX_STEPS: usize = 10_000_000;

/// The segments one hint created.
#[derive(Debug, Clone, Serialize)]
pub struct Creation {
    /// Index of the step the hint ran before, counted from the start of the entry header.
    pub step: usize,
    /// Indices of the new segments.
    pub segments: Vec<usize>,
}

/// The run before relocation.
#[derive(Debug, Serialize)]
pub struct VmRun {
    /// `hc-test/vm-run/v1`.
    pub format: &'static str,
    /// Producer and version, e.g. `cairo-lang 2.22.0`.
    pub producer: String,
    /// The same program and CASM through the public runner.
    pub outcome: CasmRun,
    /// Offset of the CASM program in segment 0, behind the entry header.
    pub header: usize,
    /// Every segment, in index order: `null` for a hole, a decimal string for a felt, and
    /// `[segment, offset]` for a pointer.
    pub segments: Vec<Vec<Value>>,
    /// `[pc, ap, fp]` before each step: an offset in segment 0 and two in segment 1.
    pub trace: Vec<[usize; 3]>,
    /// Every hint that created a segment, in order.
    pub created: Vec<Creation>,
    /// Number of temporary segments the run asked for. No cell points into one that was not joined.
    #[serde(skip)]
    pub temporary: usize,
    /// The segment of the output builtin, if the run has one.
    #[serde(skip)]
    pub output: Option<usize>,
}

impl VmRun {
    /// The number of steps inside the CASM program.
    fn inside(&self) -> Result<u64> {
        Ok(u64::try_from(self.trace.iter().filter(|row| row[0] >= self.header).count())?)
    }
}

/// Runs the hints of `inner` and records which of them create segments.
struct Recorder<'a> {
    inner: &'a mut dyn HintProcessor,
    created: Vec<Creation>,
}

impl HintProcessorLogic for Recorder<'_> {
    fn execute_hint(
        &mut self,
        vm: &mut VirtualMachine,
        exec_scopes: &mut ExecutionScopes,
        hint_data: &Box<dyn Any>,
    ) -> Result<(), HintError> {
        let (step, before) = (vm.get_current_step(), vm.segments.num_segments());
        self.inner.execute_hint(vm, exec_scopes, hint_data)?;
        let after = vm.segments.num_segments();
        if after > before {
            self.created.push(Creation { step, segments: (before..after).collect() });
        }
        Ok(())
    }

    fn compile_hint(
        &self,
        hint_code: &str,
        ap_tracking_data: &ApTracking,
        reference_ids: &HashMap<String, usize>,
        references: &[HintReference],
        accessible_scopes: &[String],
        constants: Arc<HashMap<String, Felt252>>,
    ) -> Result<Box<dyn Any>, VirtualMachineError> {
        self.inner.compile_hint(
            hint_code,
            ap_tracking_data,
            reference_ids,
            references,
            accessible_scopes,
            constants,
        )
    }
}

impl ResourceTracker for Recorder<'_> {
    fn consumed(&self) -> bool {
        self.inner.consumed()
    }

    fn consume_step(&mut self) {
        self.inner.consume_step();
    }

    fn get_n_steps(&self) -> Option<usize> {
        self.inner.get_n_steps()
    }

    fn run_resources(&self) -> &RunResources {
        self.inner.run_resources()
    }
}

/// The cells of every segment of a finished run.
fn cells(vm: &VirtualMachine) -> Result<Vec<Vec<Value>>> {
    (0..vm.segments.num_segments())
        .map(|segment| {
            let size = vm
                .get_segment_used_size(segment)
                .ok_or_else(|| anyhow!("segment {segment} has no size"))?;
            let index = isize::try_from(segment)?;
            (0..size)
                .map(|offset| {
                    Ok(match vm.get_maybe(&MaybeRelocatable::from((index, offset))) {
                        None => Value::Null,
                        Some(MaybeRelocatable::Int(value)) => json!(value.to_string()),
                        Some(MaybeRelocatable::RelocatableValue(p)) => {
                            json!([usize::try_from(p.segment_index)?, p.offset])
                        }
                    })
                })
                .collect()
        })
        .collect()
}

/// Runs `casm` in place of the program upstream compiles from `program`, with no arguments, and
/// returns the VM's memory, trace and segments. The public runner runs it too, and both runs
/// must take the same number of steps inside the program.
pub fn vm_run(program: &Program, entry_suffix: &str, casm: &CasmProgram) -> Result<VmRun> {
    let outcome = run_casm(program, entry_suffix, casm, MAX_STEPS)?;
    let runner = SierraCasmRunner::new(
        program.clone(),
        Some(MetadataComputationConfig::default()),
        OrderedHashMap::default(),
        None,
    )?;
    let function = runner.find_function(entry_suffix)?;
    let (processor, prepared, header) = prepare_casm(&runner, function, program, casm, MAX_STEPS)?;
    let run = observe(processor, prepared, header, outcome)?;
    ensure!(run.temporary == 0, "the run left a temporary segment");
    if let CasmRun::Returned { steps, .. } = &run.outcome {
        ensure!(
            *steps == run.inside()?,
            "the recorded run has {} steps, not {steps}",
            run.inside()?
        );
    }
    Ok(run)
}

/// Runs `casm` behind upstream's executable wrapper, which checks the segment arena before it
/// ends, with an empty input. The entry has the signature of an executable. The outcome's values
/// are the words the program appended to its output, with the pointers of the run relocated.
///
/// As upstream's own executor does, the run places all dictionaries after the first in temporary
/// segments, which the hints of the wrapper's check then join.
pub fn vm_run_executable(
    program: &Program,
    entry_suffix: &str,
    casm: &CasmProgram,
) -> Result<VmRun> {
    let runner = SierraCasmRunner::new(
        program.clone(),
        Some(MetadataComputationConfig::default()),
        OrderedHashMap::default(),
        None,
    )?;
    let (processor, prepared, header) =
        prepare_executable(&runner, program, entry_suffix, casm, MAX_STEPS)?;
    let mut run = observe(processor, prepared, header, CasmRun::RunnerPanic)?;
    let words = run
        .output
        .and_then(|segment| run.segments.get(segment))
        .ok_or_else(|| anyhow!("an executable without an output segment"))?;
    let values = words
        .iter()
        .map(|word| {
            word.as_str().map(ToOwned::to_owned).ok_or_else(|| anyhow!("the output has a {word}"))
        })
        .collect::<Result<_>>()?;
    // The wrapper asserts that the entry did not panic.
    run.outcome = CasmRun::Returned { status: "success", values, steps: run.inside()?, gas: None };
    Ok(run)
}

/// Runs a prepared program and writes down what the VM held.
fn observe(
    mut processor: CairoHintProcessor<'_>,
    prepared: PreparedStarknetContext,
    header: usize,
    outcome: CasmRun,
) -> Result<VmRun> {
    let data: Vec<MaybeRelocatable> =
        prepared.bytecode.iter().map(Felt252::from).map(MaybeRelocatable::from).collect();
    let data_len = data.len();
    let mut vm_runner = build_cairo_runner(data, prepared.builtins, prepared.hints_dict)
        .map_err(|err| anyhow!("VM setup failed: {err}"))?;
    let mut recorder = Recorder { inner: &mut processor, created: Vec::new() };
    run_function_with_runner(|vm| initialize_vm(vm, data_len), &mut recorder, &mut vm_runner)
        .map_err(|err| anyhow!("recorded run failed: {err}"))?;
    let created = recorder.created;

    let table = vm_runner.vm.segments.relocate_segments()?;
    let base = |segment: usize| {
        table.get(segment).copied().ok_or_else(|| anyhow!("segment {segment} was not relocated"))
    };
    let (code, stack) = (base(0)?, base(1)?);
    let relocated =
        vm_runner.relocated_trace.as_ref().ok_or_else(|| anyhow!("the run has no trace"))?;
    let trace = relocated
        .iter()
        .map(|row| {
            Ok([
                row.pc.checked_sub(code).ok_or_else(|| anyhow!("pc below the program"))?,
                row.ap.checked_sub(stack).ok_or_else(|| anyhow!("ap below the stack"))?,
                row.fp.checked_sub(stack).ok_or_else(|| anyhow!("fp below the stack"))?,
            ])
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(VmRun {
        format: "hc-test/vm-run/v1",
        producer: format!("cairo-lang {}", crate::UPSTREAM_VERSION),
        outcome,
        header,
        segments: cells(&vm_runner.vm)?,
        trace,
        created,
        temporary: vm_runner.vm.segments.num_temp_segments(),
        output: vm_runner
            .vm
            .get_builtin_runners()
            .iter()
            .find(|builtin| builtin.name() == BuiltinName::output)
            .map(BuiltinRunner::base),
    })
}
