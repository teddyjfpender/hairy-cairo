//! `c1-run`: compile one modern Cairo file and run its `::main`, printing resources as JSON.
//!
//! The same source is built twice: against upstream cairo-lang =2.19.6 from crates.io
//! (`Cargo.toml`) and against the starknet-innovation fork by path (`fork/Cargo.toml`).
//! It mirrors upstream `crates/bin/cairo-run/src/main.rs`: with `--available-gas` the program
//! is compiled with automatic `withdraw_gas`; without it, gas is disabled (`skip_auto_withdraw_gas`
//! plus `cfg(gas: "disabled")`), which is the closest analogue of Cairo 0 (no gas metering).
//! Steps exclude the runner's entry header, as both runners' `execute` subtract it.

use std::path::PathBuf;

use anyhow::{Context, Result, anyhow, bail};
use cairo_lang_compiler::db::RootDatabase;
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_compiler::project::setup_project;
use cairo_lang_compiler::{CompilerConfig, compile_prepared_db_program};
use cairo_lang_filesystem::cfg::{Cfg, CfgSet};
use cairo_lang_filesystem::db::init_dev_corelib;
use cairo_lang_filesystem::ids::CrateInput;
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::{RunResultValue, SierraCasmRunner, StarknetState};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use clap::Parser;

#[derive(Debug, Parser)]
struct Args {
    /// A single `.cairo` file.
    path: PathBuf,
    /// Path to `corelib/src` matching the linked compiler.
    #[arg(long)]
    corelib: PathBuf,
    /// Gas to provide; omit to compile and run without gas metering.
    #[arg(long)]
    available_gas: Option<usize>,
    /// Label printed in the output.
    #[arg(long, default_value = "")]
    compiler: String,
}

fn main() -> Result<()> {
    let args = Args::parse();
    let mut builder = RootDatabase::builder();
    if args.available_gas.is_none() {
        builder.skip_auto_withdraw_gas().with_cfg(CfgSet::from_iter([Cfg::kv("gas", "disabled")]));
    }
    let mut db = builder.build()?;
    init_dev_corelib(&mut db, args.corelib.clone());
    let crates = setup_project(&mut db, &args.path).map_err(|err| anyhow!("{err:?}"))?;
    let mut diagnostics = String::new();
    let program = compile_prepared_db_program(
        &db,
        CrateInput::into_crate_ids(&db, crates),
        CompilerConfig {
            diagnostics_reporter: DiagnosticsReporter::write_to_string(&mut diagnostics),
            replace_ids: true,
            ..CompilerConfig::default()
        },
    )
    .map_err(|err| anyhow!("{err}\n{diagnostics}"))?;
    if args.available_gas.is_none() && program.requires_gas_counter() {
        bail!("program requires a gas counter");
    }
    let metadata =
        args.available_gas.map(|_| MetadataComputationConfig::default());
    let bytecode_len = RunnableBuilder::new(program.clone(), metadata.clone())?
        .casm_program()
        .assemble()
        .bytecode
        .len();
    let runner = SierraCasmRunner::new(program, metadata, OrderedHashMap::default(), None)?;
    let function = runner.find_function("::main")?;
    let result = runner
        .run_function_with_starknet_context(
            function,
            vec![],
            args.available_gas,
            StarknetState::default(),
        )
        .context("run failed")?;
    let basic = &result.used_resources.basic_resources;
    let (status, values) = match &result.value {
        RunResultValue::Success(values) => ("success", values),
        RunResultValue::Panic(values) => ("panic", values),
    };
    let builtins: serde_json::Map<String, serde_json::Value> = basic
        .builtin_instance_counter
        .iter()
        .filter(|(_, count)| **count > 0)
        .map(|(name, count)| (name.to_string(), serde_json::Value::from(*count)))
        .collect();
    let out = serde_json::json!({
        "compiler": args.compiler,
        "gas": args.available_gas.is_some(),
        "status": status,
        "values": values.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "steps": basic.n_steps,
        "memory_holes": basic.n_memory_holes,
        "builtins": builtins,
        "bytecode_len": bytecode_len,
    });
    println!("{}", serde_json::to_string(&out)?);
    Ok(())
}
