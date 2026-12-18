//! Isolated Cairo 2.22.0 reference for tools/check_enum_v2.py.
//! The main Rust workspace keeps its pinned Cairo 2.19.6 dependencies.

use std::collections::BTreeMap;
use std::{env, fs};

use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::program::{Statement, StatementIdx, VersionedProgram};
use cairo_lang_sierra_to_casm::compiler::{SierraToCasmConfig, compile};
use cairo_lang_sierra_to_casm::metadata::{MetadataComputationConfig, calc_metadata};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use serde_json::json;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let input = args.next().ok_or("missing Sierra file")?;
    let output = args.next().ok_or("missing output file")?;
    let versioned: VersionedProgram = serde_json::from_slice(&fs::read(input)?)?;
    let program = versioned.into_v1()?.program;
    let mut config = MetadataComputationConfig::default();
    if let Some(file) = args.next() {
        let mut entries: BTreeMap<usize, i32> = serde_json::from_slice(&fs::read(file)?)?;
        for f in &program.funcs {
            if let Some(cost) = entries.remove(&f.entry_point.0) {
                config.function_set_costs.insert(
                    f.id.clone(),
                    [(CostTokenType::Const, cost)].into_iter().collect(),
                );
            }
        }
        if !entries.is_empty() {
            return Err("unknown entry statement".into());
        }
    }
    let info = ProgramRegistryInfo::new(&program)?;
    let md = calc_metadata(&program, &info, config)?;
    let casm = compile(
        &program,
        &info,
        &md,
        SierraToCasmConfig {
            gas_usage_check: true,
            max_bytecode_size: usize::MAX,
        },
    )?;
    let mut pc = 0;
    let mut instructions = Vec::new();
    for instruction in &casm.instructions {
        let size = instruction.body.op_size();
        let hints: Vec<_> = instruction
            .hints
            .iter()
            .map(|hint| format!("{hint:?}"))
            .collect();
        instructions.push(json!({
            "text": instruction.to_string(), "pc": pc, "size": size, "hints": hints,
        }));
        pc += size;
    }
    let names: BTreeMap<_, _> = program
        .libfunc_declarations
        .iter()
        .map(|d| (d.id.id, d.long_id.generic_id.to_string()))
        .collect();
    let mut gas = Vec::new();
    let mut token_usages = Vec::new();
    for (idx, stmt) in program.statements.iter().enumerate() {
        let Statement::Invocation(inv) = stmt else {
            continue;
        };
        let name = &names[&inv.libfunc_id.id];
        if !matches!(
            name.as_str(),
            "withdraw_gas" | "withdraw_gas_all" | "redeposit_gas" | "get_unspent_gas"
        ) {
            continue;
        }
        let amount = |tok| {
            md.gas_info
                .variable_values
                .get(&(StatementIdx(idx), tok))
                .copied()
                .unwrap_or(0)
        };
        gas.push(json!({"statement":idx, "amount":amount(CostTokenType::Const)}));
        let counts: Vec<_> = CostTokenType::iter_precost().copied().map(amount).collect();
        if counts.iter().any(|n| *n != 0) {
            token_usages.push(json!({"statement":idx, "usages":counts}));
        }
    }
    let assembled = casm.assemble();
    let bytecode: Vec<_> = assembled.bytecode.iter().map(ToString::to_string).collect();
    fs::write(
        output,
        serde_json::to_vec(&json!({
            "bytecode": bytecode, "instructions": instructions, "hints": assembled.hints,
            "gas": gas, "token_usages": token_usages,
        }))?,
    )?;
    Ok(())
}
