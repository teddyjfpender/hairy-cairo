//! Sierra to CASM, via the upstream backend, and the documented `*.casm.json` format.

use anyhow::Result;
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_sierra::program::Program;
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use serde::{Deserialize, Serialize};

/// One CASM instruction as placed in the bytecode.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlacedInstruction {
    /// Offset of the instruction word in `bytecode`.
    pub pc: usize,
    /// Number of words: 1, or 2 with an immediate.
    pub size: usize,
    /// Upstream's textual rendering.
    pub text: String,
    /// Hints attached to the instruction, rendered by upstream (`Hint::representing_string`).
    pub hints: Vec<String>,
}

/// The documented CASM artifact.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CasmArtifact {
    /// Producer and version, e.g. `cairo-lang 2.19.6`.
    pub producer: String,
    /// Program words as signed decimal integers (upstream immediates may be negative).
    pub bytecode: Vec<String>,
    /// Instructions in program order; constant segments follow the last instruction.
    pub instructions: Vec<PlacedInstruction>,
}

/// Lowers Sierra to CASM with gas checking enabled, exactly as the upstream runner does.
pub fn sierra_to_casm(program: &Program) -> Result<CasmArtifact> {
    sierra_to_casm_with(program, true)
}

/// Lowers Sierra to CASM; without `gas`, no gas metadata is computed, as upstream `cairo-run`
/// does for a program compiled without gas (the program must not need a gas counter).
pub fn sierra_to_casm_with(program: &Program, gas: bool) -> Result<CasmArtifact> {
    let builder =
        RunnableBuilder::new(program.clone(), gas.then(MetadataComputationConfig::default))?;
    let casm = builder.casm_program();
    let assembled = casm.assemble();
    let mut instructions = Vec::with_capacity(casm.instructions.len());
    let mut pc = 0;
    for instruction in &casm.instructions {
        let size = instruction.body.op_size();
        instructions.push(PlacedInstruction {
            pc,
            size,
            text: instruction.to_string(),
            // Same rendering as upstream `Hint::representing_string` (its `Debug` form).
            hints: instruction.hints.iter().map(|hint| format!("{hint:?}")).collect(),
        });
        pc += size;
    }
    Ok(CasmArtifact {
        producer: format!("cairo-lang {}", crate::UPSTREAM_VERSION),
        bytecode: assembled.bytecode.iter().map(ToString::to_string).collect(),
        instructions,
    })
}
