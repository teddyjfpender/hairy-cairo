//! `o1-run`: the O1 pilot's oracle driver (bench/o1/README.md).
//!
//! * `sierra <file.cairo> -o <program.sierra.json>` compiles modern Cairo to versioned Sierra JSON
//!   with upstream cairo-lang =2.22.0 (no gas: `skip_auto_withdraw_gas` + `cfg(gas: "disabled")`,
//!   as `bench/cairo0/runner`; `--gas` for automatic `withdraw_gas`).
//! * `run <program.sierra.json> [--arg N]...` lowers the Sierra with upstream's Sierra->CASM and
//!   runs `::main` on the given runtime arguments through `SierraCasmRunner`, printing outputs and
//!   resources as one JSON line (steps exclude the runner's entry header, as upstream's `execute`).
//!
//! The optimiser never runs here: it reads and writes Sierra JSON files between the two commands,
//! so every CASM byte and every executed step comes from the unmodified upstream compiler and VM.

use std::path::PathBuf;

use anyhow::{Context, Result, anyhow, bail};
use cairo_lang_compiler::db::{RootDatabase, validate_corelib};
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_compiler::project::setup_project;
use cairo_lang_compiler::{CompilerConfig, compile_prepared_db_program};
use cairo_lang_filesystem::cfg::{Cfg, CfgSet};
use cairo_lang_filesystem::db::init_dev_corelib;
use cairo_lang_filesystem::ids::CrateInput;
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState};
use cairo_lang_sierra::program::{ProgramArtifact, VersionedProgram};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use clap::{Parser, Subcommand};
use starknet_types_core::felt::Felt;

#[derive(Debug, Parser)]
#[command(version = cairo_lang_filesystem::db::CORELIB_VERSION)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Compile one `.cairo` file to versioned Sierra JSON.
    Sierra {
        path: PathBuf,
        /// Path to `corelib/src` matching the linked compiler.
        #[arg(long)]
        corelib: PathBuf,
        /// Compile with automatic `withdraw_gas` (default: gas disabled).
        #[arg(long)]
        gas: bool,
        #[arg(short, long)]
        out: PathBuf,
        /// Also write upstream's textual Sierra here.
        #[arg(long)]
        text: Option<PathBuf>,
    },
    /// Lower a Sierra JSON program with upstream Sierra->CASM and run `::main`.
    Run {
        path: PathBuf,
        /// A runtime argument of `::main` (decimal felt252), in order.
        #[arg(long = "arg")]
        args: Vec<String>,
        /// Gas to provide; omit for a program compiled without gas.
        #[arg(long)]
        available_gas: Option<usize>,
        /// Label printed in the output.
        #[arg(long, default_value = "")]
        label: String,
    },
    /// Print the CASM upstream's Sierra->CASM produces for a Sierra JSON program (no gas).
    Casm { path: PathBuf },
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Sierra { path, corelib, gas, out, text } => sierra(path, corelib, gas, out, text),
        Command::Run { path, args, available_gas, label } => run(path, args, available_gas, label),
        Command::Casm { path } => casm(path),
    }
}

fn sierra(
    path: PathBuf,
    corelib: PathBuf,
    gas: bool,
    out: PathBuf,
    text: Option<PathBuf>,
) -> Result<()> {
    let mut builder = RootDatabase::builder();
    if !gas {
        builder.skip_auto_withdraw_gas().with_cfg(CfgSet::from_iter([Cfg::kv("gas", "disabled")]));
    }
    let mut db = builder.build()?;
    init_dev_corelib(&mut db, corelib);
    validate_corelib(&db)?;
    let crates = setup_project(&mut db, &path).map_err(|err| anyhow!("{err:?}"))?;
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
    if !gas && program.requires_gas_counter() {
        bail!("program requires a gas counter");
    }
    if let Some(text) = text {
        std::fs::write(text, program.to_string())?;
    }
    let versioned = VersionedProgram::v1(ProgramArtifact::stripped(program));
    std::fs::write(out, serde_json::to_string_pretty(&versioned)? + "\n")?;
    Ok(())
}

fn load(path: &PathBuf) -> Result<cairo_lang_sierra::program::Program> {
    let bytes = std::fs::read_to_string(path).with_context(|| format!("{}", path.display()))?;
    let versioned: VersionedProgram = serde_json::from_str(&bytes)?;
    Ok(versioned.into_v1()?.program)
}

fn casm(path: PathBuf) -> Result<()> {
    let builder = RunnableBuilder::new(load(&path)?, None)?;
    print!("{}", builder.casm_program());
    Ok(())
}

fn run(path: PathBuf, args: Vec<String>, available_gas: Option<usize>, label: String) -> Result<()> {
    let program = load(&path)?;
    let metadata = available_gas.map(|_| MetadataComputationConfig::default());
    let bytecode_len = RunnableBuilder::new(program.clone(), metadata.clone())?
        .casm_program()
        .assemble()
        .bytecode
        .len();
    let runner = SierraCasmRunner::new(program, metadata, OrderedHashMap::default(), None)?;
    let function = runner.find_function("::main")?;
    let args = args
        .iter()
        .map(|a| Felt::from_dec_str(a).map(Arg::Value).map_err(|e| anyhow!("argument {a}: {e:?}")))
        .collect::<Result<Vec<_>>>()?;
    let result = runner
        .run_function_with_starknet_context(function, args, available_gas, StarknetState::default())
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
        "compiler": label,
        "gas": available_gas.is_some(),
        "status": status,
        "values": values.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "steps": basic.n_steps,
        "memory_holes": basic.n_memory_holes,
        "builtins": builtins,
        "bytecode_len": bytecode_len,
        "gas_counter": result.gas_counter.as_ref().map(ToString::to_string),
        "gas_consumed": available_gas.zip(result.gas_counter.as_ref()).map(|(available, left)| {
            (Felt::from(available) - left).to_string()
        }),
    });
    println!("{}", serde_json::to_string(&out)?);
    Ok(())
}
