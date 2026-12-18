//! In-memory metered compilation for paired backend measurements.
//! Upstream program decoding and class packaging stay outside the timer.

use std::collections::BTreeMap;

use anyhow::{Context, Result, ensure};
use cairo_lang_casm::assembler::AssembledCairoProgram;
use cairo_lang_sierra::program::Program;
use cairo_lang_sierra_to_casm::{
    compiler::{SierraToCasmConfig, compile},
    metadata::{MetadataComputationConfig, calc_metadata},
};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_starknet_classes::{
    casm_contract_class::{CasmContractClass, ENTRY_POINT_COST},
    contract_class::ContractClass,
};
use num_bigint::BigInt;

/// Compile one serialized Starknet Sierra class with this oracle's pinned wrapper.
/// This does not consult the independent backend or any pre-existing CASM output.
pub fn recompile_class(source: &[u8]) -> Result<String> {
    let class: ContractClass = serde_json::from_slice(source)?;
    let extracted = class.extract_sierra_program(false)?;
    let casm = CasmContractClass::from_contract_class(class, extracted, false, usize::MAX)?;
    Ok(serde_json::to_string(&casm)? + "\n")
}

/// A decoded program and its requested entry charges. An optional class
/// carries the independent Starknet wrapper's result for a parity check.
pub struct Trial {
    program: Program,
    config: MetadataComputationConfig,
    class: Option<CasmContractClass>,
    /// Versioned Sierra consumed by both backends.
    pub sierra: Vec<u8>,
    /// Fixed Const costs keyed by function entry statement.
    pub entries: BTreeMap<usize, i64>,
}

impl std::fmt::Debug for Trial {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Trial")
            .field("statements", &self.program.statements.len())
            .field("entries", &self.entries)
            .finish_non_exhaustive()
    }
}

impl Trial {
    /// Prepare metered, versioned Sierra with no entry constraints.
    pub fn ordinary(sierra: Vec<u8>) -> Result<Self> {
        let program = crate::sierra::from_json_str(std::str::from_utf8(&sierra)?)?;
        Ok(Self {
            program,
            config: MetadataComputationConfig::default(),
            class: None,
            entries: BTreeMap::new(),
            sierra,
        })
    }

    /// Extract both backend inputs before calling either compiler. This also
    /// permits a rejection comparison if the reference wrapper cannot lower.
    pub fn extract_class(source: &[u8]) -> Result<Self> {
        let class: ContractClass = serde_json::from_slice(source)?;
        let extracted = class.extract_sierra_program(false)?;
        Self::from_entries(&class, &extracted.program)
    }

    fn from_entries(class: &ContractClass, program: &Program) -> Result<Self> {
        let sierra = serde_json::to_vec(&program.clone().into_artifact())?;
        let mut trial = Self::ordinary(sierra)?;
        ensure!(&trial.program == program, "Sierra round trip changed the program");
        let points = &class.entry_points_by_type;
        for point in points.constructor.iter().chain(&points.external).chain(&points.l1_handler) {
            let func =
                trial.program.funcs.get(point.function_idx).context("invalid entry index")?;
            trial.entries.insert(func.entry_point.0, i64::from(ENTRY_POINT_COST));
        }
        trial.config = crate::casm::entry_config(&trial.program, &trial.entries)?;
        Ok(trial)
    }

    /// Decode a Starknet class and obtain the entry indices from its ABI
    /// table. The packaged class must agree with the provided Scarb output.
    pub fn starknet(source: &[u8], scarb: &[u8]) -> Result<Self> {
        let class: ContractClass = serde_json::from_slice(source)?;
        let extracted = class.extract_sierra_program(false)?;
        let mut trial = Self::from_entries(&class, &extracted.program)?;
        let packaged = CasmContractClass::from_contract_class(class, extracted, false, usize::MAX)?;
        let reference: CasmContractClass = serde_json::from_slice(scarb)?;
        ensure!(packaged.bytecode == reference.bytecode, "Scarb and oracle bytecode differ");
        ensure!(packaged.hints == reference.hints, "Scarb and oracle hints differ");
        ensure!(
            packaged.entry_points_by_type == reference.entry_points_by_type,
            "Scarb and oracle entries differ"
        );
        trial.class = Some(packaged);
        Ok(trial)
    }

    /// Timed path. Construct fresh state on every invocation.
    pub fn lower(&self) -> Result<AssembledCairoProgram> {
        let info = ProgramRegistryInfo::new(&self.program)?;
        let metadata = calc_metadata(&self.program, &info, self.config.clone())?;
        let options = SierraToCasmConfig { gas_usage_check: true, max_bytecode_size: usize::MAX };
        Ok(compile(&self.program, &info, &metadata, options)?.assemble())
    }

    /// Verify signed words modulo the class prime and all hint payloads.
    /// Hash the concatenation of 32-byte big-endian field words.
    pub fn check_class(&self, code: &AssembledCairoProgram) -> Result<Option<String>> {
        let Some(class) = &self.class else { return Ok(None) };
        ensure!(class.bytecode.len() == code.bytecode.len(), "class word count changed");
        ensure!(class.hints == code.hints, "class hint payloads changed");
        let prime = BigInt::from(class.prime.clone());
        let mut bytes = Vec::with_capacity(code.bytecode.len() * 32);
        for (pc, (word, expected)) in code.bytecode.iter().zip(&class.bytecode).enumerate() {
            let reduced = (word % &prime + &prime) % &prime;
            ensure!(reduced == BigInt::from(expected.value.clone()), "class differs at word {pc}");
            let field = expected.value.to_bytes_be();
            ensure!(field.len() <= 32, "oversized class word");
            bytes.resize(bytes.len() + 32 - field.len(), 0);
            bytes.extend_from_slice(&field);
        }
        Ok(Some(hc_core::sha256_hex(&bytes)))
    }

    /// Upstream artifact for additional compiler and gas metadata comparisons.
    pub fn class_json(&self) -> Result<Option<Vec<u8>>> {
        Ok(self.class.as_ref().map(serde_json::to_vec).transpose()?)
    }
}
