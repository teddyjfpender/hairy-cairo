//! `o2-run`: the O2 pilot's oracle driver (bench/o2/README.md).
//!
//! * `casm <program.sierra.json> -o <casm.json> [--gas]` writes the selected upstream lowering
//!   with operands and hints in `cairo-lang-casm`'s serde shape, every Sierra function's entry
//!   offset and any metered ordinary constant segments.
//! * `run <program.sierra.json> [--casm <casm.json>] [--arg N]...` runs `::main`. Without
//!   `--casm` it runs upstream's own lowering (as `o1-run run`). With `--casm` it runs the given
//!   CASM under the same upstream entry wrapper, hint processor and VM. Sierra supplies
//!   `main`'s signature and the entry code, and binds constant data to a fresh lowering.
//!   It prints status, values and resources as one JSON line.
//! * `check-contracts <program.sierra.json> --artifact <casm.json> ...` runs `::main` and checks
//!   the opt-in external contracts on that run (checks.rs, docs/spec/02-trust-base.md).

#[cfg(feature = "contract")]
mod checks;
mod constants;
mod profile;
#[cfg(feature = "contract")]
mod contract;
mod standalone;

use std::path::PathBuf;

use anyhow::{Context, Result, anyhow, bail};
use cairo_lang_casm::hints::Hint;
use cairo_lang_casm::instructions::{
    AddApInstruction, AssertEqInstruction, CallInstruction, Instruction, InstructionBody,
    JnzInstruction, JumpInstruction, RetInstruction,
};
use cairo_lang_casm::operand::{CellRef, DerefOrImmediate, ResOperand};
use cairo_lang_runnable_utils::builder::{
    EntryCodeConfig, RunnableBuilder, create_code_footer, create_entry_code_from_params,
};
use cairo_lang_runner::{
    Arg, PreparedStarknetContext, RunResultValue, SierraCasmRunner, StarknetState,
    build_hints_dict,
};
use cairo_lang_sierra::program::{Program, VersionedProgram};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use clap::{Parser, Subcommand};
use serde_json::{Value, json};
use starknet_types_core::felt::Felt;

#[derive(Debug, Parser)]
#[command(version = cairo_lang_filesystem::db::CORELIB_VERSION)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    #[cfg(feature = "contract")]
    /// Derive addresses and selectors for the pinned ERC20 storage test.
    TokenLayout,
    #[cfg(feature = "contract")]
    /// Execute Starknet ABI calldata on a pinned class under local VM state.
    Contract {
        path: PathBuf,
        #[arg(long)]
        class: PathBuf,
        #[arg(long)]
        stock: PathBuf,
        #[arg(long)]
        entry_costs: PathBuf,
        #[arg(long)]
        scenario: PathBuf,
        /// Replayed, gas-preserving CASM IR to compare with fresh upstream output.
        #[arg(long)]
        casm: Option<PathBuf>,
        /// Accept a decrease in ordinary range checks. All other builtins must match.
        #[arg(long, requires = "casm")]
        compact_products: bool,
        /// Report the calls of both programs without comparing them, for code with other prices or
        /// with operations that are not part of Cairo.
        #[arg(long, requires = "casm", conflicts_with = "compact_products")]
        separate: bool,
        /// Model all CallContract targets as undeployed. Requires include_effects and no registry.
        #[arg(long)]
        empty_deployments: bool,
    },
    /// Wrap a replayed scalar benchmark for the Stwo-Zig Cairo executable adapter.
    Standalone {
        path: PathBuf,
        #[arg(long)]
        casm: PathBuf,
        #[arg(long)]
        arg: u32,
        #[arg(long)]
        expected: String,
        #[arg(short, long)]
        out: PathBuf,
    },
    /// Lower Sierra with upstream and write structural CASM, including metered boxed constants.
    Casm {
        path: PathBuf,
        #[arg(short, long)]
        out: PathBuf,
        /// Lower with gas metadata (upstream's cost solver), for a program compiled with gas.
        #[arg(long)]
        gas: bool,
    },
    /// Write a CASM JSON (`o2-run casm` shape) as the CASM artifact `hc-check sierra-casm` reads
    /// (bytecode words and per-instruction hints, as conformance/corpus/*/program.casm.json).
    Artifact {
        path: PathBuf,
        #[arg(short, long)]
        out: PathBuf,
    },
    #[cfg(feature = "contract")]
    /// Run `::main` once and check the opt-in external contracts on that execution
    /// (issue #44). Prints a contract-checks/v1 report and writes the relocated memory
    /// and its builtin segment table for `hc-check qualify`. Covers this run only.
    CheckContracts {
        path: PathBuf,
        /// The checked CASM artifact (`program.casm.json` shape) the run must execute.
        #[arg(long)]
        artifact: PathBuf,
        /// Gas to provide, for a program lowered with gas metadata.
        #[arg(long)]
        available_gas: Option<usize>,
        /// production (no cheatcode may execute) or test.
        #[arg(long, default_value = "production")]
        profile: checks::Profile,
        /// Where to write the relocated memory (hc-execution/closed/v1), bound to the
        /// artifact. Not written above hc-check's image limit.
        #[arg(long)]
        execution: PathBuf,
        /// Where to write the builtin segment table (hc-builtin-segments/v1), bound to
        /// the execution file. Written exactly when the execution file is.
        #[arg(long)]
        segments: PathBuf,
        /// Also write the unrelocated memory (for the cairo-vm-lean differential).
        #[arg(long)]
        store: Option<PathBuf>,
    },
    /// Run `::main` of a Sierra JSON program, on upstream's CASM or on `--casm`.
    Run {
        path: PathBuf,
        /// CASM JSON to run instead of upstream's lowering (`o2-run casm` shape).
        #[arg(long)]
        casm: Option<PathBuf>,
        /// A runtime argument of `::main` (decimal felt252), in order.
        #[arg(long = "arg")]
        args: Vec<String>,
        /// Gas to provide (the program was compiled with gas; its CASM is lowered with gas
        /// metadata). Omit for a program compiled without gas.
        #[arg(long)]
        available_gas: Option<usize>,
        /// Repeat on the same VM with and without the runtime cost table.
        #[arg(long, conflicts_with = "available_gas")]
        memory_profile: bool,
        /// Run without a cost table. Only supported for unmetered code.
        #[arg(long, conflicts_with_all = ["available_gas", "memory_profile"])]
        standalone: bool,
        /// Label printed in the output.
        #[arg(long, default_value = "")]
        label: String,
    },
}

fn main() -> Result<()> {
    match Cli::parse().command {
        #[cfg(feature = "contract")]
        Command::TokenLayout => contract::token_layout(),
        #[cfg(feature = "contract")]
        Command::Contract {
            path, class, stock, entry_costs, scenario, casm, compact_products, separate,
            empty_deployments,
        } => contract::run(
            path, class, stock, entry_costs, scenario, casm, compact_products, separate,
            empty_deployments,
        ),
        Command::Standalone { path, casm, arg, expected, out } =>
            standalone::export(path, casm, arg, expected, out),
        Command::Casm { path, out, gas } => casm(path, out, gas),
        Command::Run { path, casm, args, available_gas, label, memory_profile, standalone } =>
            run(path, casm, args, available_gas, label, memory_profile, standalone),
        Command::Artifact { path, out } => artifact(path, out),
        #[cfg(feature = "contract")]
        Command::CheckContracts { path, artifact, available_gas, profile, execution, segments, store } =>
            checks::run(path, artifact, available_gas, profile, execution, segments, store),
    }
}

fn load(path: &PathBuf) -> Result<Program> {
    let bytes = std::fs::read_to_string(path).with_context(|| format!("{}", path.display()))?;
    let versioned: VersionedProgram = serde_json::from_str(&bytes)?;
    Ok(versioned.into_v1()?.program)
}

fn function_name(f: &cairo_lang_sierra::program::Function) -> String {
    f.id.debug_name.as_ref().map(ToString::to_string).unwrap_or_else(|| format!("F{}", f.id.id))
}

fn metadata(gas: bool) -> Option<MetadataComputationConfig> {
    gas.then(MetadataComputationConfig::default)
}

fn casm(path: PathBuf, out: PathBuf, gas: bool) -> Result<()> {
    let builder = RunnableBuilder::new(load(&path)?, metadata(gas))?;
    let doc = casm_document(&builder, gas)?;
    std::fs::write(out, serde_json::to_string_pretty(&doc)? + "\n")?;
    Ok(())
}

fn casm_document(builder: &RunnableBuilder, gas: bool) -> Result<Value> {
    let program = builder.sierra_program();
    let cairo = builder.casm_program();
    let tail = constants::lowered(builder, gas)?;
    let mut pc = 0;
    let mut instructions = vec![];
    for instruction in &cairo.instructions {
        let mut v = instruction_json(instruction)?;
        v["pc"] = json!(pc);
        v["text"] = json!(instruction.body.to_string() + if instruction.inc_ap { ", ap++" } else { "" });
        pc += instruction.body.op_size();
        instructions.push(v);
    }
    let info = &cairo.debug_info.sierra_statement_info;
    let functions: Vec<Value> = program
        .funcs
        .iter()
        .map(|f| {
            let size = |tys| -> i64 {
                builder.generic_id_and_size_from_concrete(tys).iter().map(|(_, s)| i64::from(*s)).sum()
            };
            json!({
                "name": function_name(f),
                "entry": info[f.entry_point.0].start_offset,
                "entry_statement": f.entry_point.0,
                "params": size(&f.signature.param_types),
                "returns": size(&f.signature.ret_types),
            })
        })
        .collect();
    let statements: Vec<usize> = info.iter().map(|s| s.start_offset).collect();
    let mut doc = json!({
        "format": "o2-casm/v0",
        "producer": format!("cairo-lang {} (o2-run casm, {})",
            cairo_lang_filesystem::db::CORELIB_VERSION,
            if gas { "gas" } else { "no gas" }),
        "gas": gas,
        "code_size": pc,
        "functions": functions,
        "statements": statements,
        "instructions": instructions,
    });
    if !tail.is_empty() {
        doc["constant_words"] = json!(tail.iter().map(ToString::to_string).collect::<Vec<_>>());
    }
    Ok(doc)
}

fn artifact(path: PathBuf, out: PathBuf) -> Result<()> {
    let doc: Value = serde_json::from_str(&std::fs::read_to_string(&path)?)?;
    let result = assemble_artifact(&doc)?;
    std::fs::write(out, serde_json::to_string_pretty(&result)? + "\n")?;
    Ok(())
}

fn assemble_artifact(doc: &Value) -> Result<Value> {
    let instructions = doc["instructions"]
        .as_array()
        .ok_or_else(|| anyhow!("no instructions"))?
        .iter()
        .map(instruction_from_json)
        .collect::<Result<Vec<_>>>()?;
    let mut bytecode = vec![];
    let mut listing = vec![];
    let tail = constants::parse(doc, &instructions)?;
    for instruction in &instructions {
        let pc = bytecode.len();
        let words = instruction.assemble().encode();
        listing.push(json!({
            "pc": pc,
            "size": words.len(),
            "text": instruction.to_string(),
            "hints": instruction.hints.iter().map(|h| format!("{h:?}")).collect::<Vec<_>>(),
        }));
        bytecode.extend(words.iter().map(ToString::to_string));
    }
    bytecode.extend(tail.iter().map(ToString::to_string));
    Ok(json!({
        "producer": doc["producer"].as_str().unwrap_or("o2-run artifact"),
        "bytecode": bytecode,
        "instructions": listing,
    }))
}

fn instruction_json(i: &Instruction) -> Result<Value> {
    let body = match &i.body {
        InstructionBody::AssertEq(x) => json!({ "AssertEq": { "a": x.a, "b": x.b } }),
        InstructionBody::Jump(x) => json!({ "Jump": { "target": x.target, "relative": x.relative } }),
        InstructionBody::Jnz(x) => {
            json!({ "Jnz": { "jump_offset": x.jump_offset, "condition": x.condition } })
        }
        InstructionBody::Call(x) => json!({ "Call": { "target": x.target, "relative": x.relative } }),
        InstructionBody::Ret(_) => json!({ "Ret": {} }),
        InstructionBody::AddAp(x) => json!({ "AddAp": x.operand }),
        other => bail!("unsupported instruction in the O2 pilot: {other}"),
    };
    Ok(json!({ "body": body, "inc_ap": i.inc_ap, "hints": i.hints }))
}

fn instruction_from_json(v: &Value) -> Result<Instruction> {
    let body = &v["body"];
    if body.as_object().is_none_or(|fields| fields.len() != 1) {
        bail!("expected a single instruction body");
    }
    let de = |x: &Value| -> Result<Value> { Ok(x.clone()) };
    let cell = |x: &Value| -> Result<CellRef> { Ok(serde_json::from_value(de(x)?)?) };
    let res = |x: &Value| -> Result<ResOperand> { Ok(serde_json::from_value(de(x)?)?) };
    let doi = |x: &Value| -> Result<DerefOrImmediate> { Ok(serde_json::from_value(de(x)?)?) };
    let flag = |x: &Value| -> Result<bool> { x.as_bool().ok_or_else(|| anyhow!("bool expected")) };
    let parsed = if let Some(x) = body.get("AssertEq") {
        InstructionBody::AssertEq(AssertEqInstruction { a: cell(&x["a"])?, b: res(&x["b"])? })
    } else if let Some(x) = body.get("Jump") {
        InstructionBody::Jump(JumpInstruction { target: doi(&x["target"])?, relative: flag(&x["relative"])? })
    } else if let Some(x) = body.get("Jnz") {
        InstructionBody::Jnz(JnzInstruction {
            jump_offset: doi(&x["jump_offset"])?,
            condition: cell(&x["condition"])?,
        })
    } else if let Some(x) = body.get("Call") {
        InstructionBody::Call(CallInstruction { target: doi(&x["target"])?, relative: flag(&x["relative"])? })
    } else if body.get("Ret").is_some() {
        InstructionBody::Ret(RetInstruction {})
    } else if let Some(x) = body.get("AddAp") {
        InstructionBody::AddAp(AddApInstruction { operand: res(x)? })
    } else {
        bail!("unknown instruction {body}");
    };
    let inc_ap = flag(&v["inc_ap"])?;
    // The upstream assembler asserts this invariant.
    if inc_ap && matches!(parsed, InstructionBody::Call(_) | InstructionBody::AddAp(_) | InstructionBody::Ret(_)) {
        bail!("unexpected ap++");
    }
    let hints: Vec<Hint> = serde_json::from_value(v["hints"].clone())?;
    Ok(Instruction { body: parsed, inc_ap, hints })
}

fn run(
    path: PathBuf,
    casm: Option<PathBuf>,
    args: Vec<String>,
    available_gas: Option<usize>,
    label: String,
    memory_profile: bool,
    standalone: bool,
) -> Result<()> {
    let program = load(&path)?;
    // Dictionaries and syscalls can thread a gas token even in unmetered
    // Sierra. Preserve and compare its value. The table itself is optional.
    if (standalone || memory_profile) && program.libfunc_declarations.iter().any(|decl|
        matches!(decl.long_id.generic_id.0.as_str(), "withdraw_gas" | "withdraw_gas_all" | "get_builtin_costs")
    ) {
        bail!("standalone measurements require an unmetered program without runtime cost access");
    }
    let meta = metadata(available_gas.is_some());
    let builder = RunnableBuilder::new(program.clone(), meta.clone())?;
    let runner = SierraCasmRunner::new(program, meta, OrderedHashMap::default(), None)?;
    let function = runner.find_function("::main")?;
    let args = args
        .iter()
        .map(|a| Felt::from_dec_str(a).map(Arg::Value).map_err(|e| anyhow!("argument {a}: {e:?}")))
        .collect::<Result<Vec<_>>>()?;
    let (mut hint_processor, ctx) =
        runner.prepare_starknet_context(function, args.clone(), available_gas, StarknetState::default())?;
    let (ctx, bytecode_len) = match &casm {
        None => {
            let len = builder.casm_program().assemble().bytecode.len();
            (ctx, len)
        }
        Some(casm) => {
            let doc: Value = serde_json::from_str(&std::fs::read_to_string(casm)?)?;
            let instructions = doc["instructions"]
                .as_array()
                .ok_or_else(|| anyhow!("no instructions"))?
                .iter()
                .map(instruction_from_json)
                .collect::<Result<Vec<_>>>()?;
            let main_name = function_name(function);
            let entry = doc["functions"]
                .as_array()
                .and_then(|fs| fs.iter().find(|f| f["name"] == json!(main_name)))
                .and_then(|f| f["entry"].as_u64())
                .ok_or_else(|| anyhow!("{main_name} has no entry in {}", casm.display()))?;
            let params = builder.generic_id_and_size_from_concrete(&function.signature.param_types);
            let rets = builder.generic_id_and_size_from_concrete(&function.signature.ret_types);
            let (header, builtins) =
                create_entry_code_from_params(&params, &rets, entry as usize, EntryCodeConfig::testing())?;
            let mut bytecode = vec![];
            let mut hints = vec![];
            for instruction in header.iter().chain(&instructions) {
                if !instruction.hints.is_empty() {
                    hints.push((bytecode.len(), instruction.hints.clone()));
                }
                bytecode.extend(instruction.assemble().encode());
            }
            bytecode.extend(constants::checked(&doc, &instructions, &builder, available_gas.is_some())?);
            let len = bytecode.len() - header.iter().map(|i| i.body.op_size()).sum::<usize>();
            for instruction in create_code_footer() {
                bytecode.extend(instruction.assemble().encode());
            }
            let (hints_dict, string_to_hint) = build_hints_dict(&hints);
            hint_processor.string_to_hint = string_to_hint;
            if builtins != ctx.builtins {
                bail!("builtins differ: {builtins:?} != {:?}", ctx.builtins);
            }
            (PreparedStarknetContext { hints_dict, bytecode, builtins }, len)
        }
    };
    let measurements = memory_profile
        .then(|| profile::measure(&builder, &runner, function, &args, &ctx, &hint_processor))
        .transpose()?;
    let (value, steps, holes, builtins, gas_counter) = if standalone {
        let run = profile::execute(&builder, &runner, function, &args, &ctx, &hint_processor, false)?;
        (run.value, run.steps, run.holes, run.counts, run.gas)
    } else {
        let result = runner
            .run_function_with_prepared_starknet_context(function, &mut hint_processor, ctx)
            .context("run failed")?;
        let basic = &result.used_resources.basic_resources;
        let builtins = basic.builtin_instance_counter.iter()
            .filter(|(_, count)| **count > 0)
            .map(|(name, count)| (name.to_string(), Value::from(*count)))
            .collect();
        (result.value, basic.n_steps, basic.n_memory_holes, builtins, result.gas_counter)
    };
    let (status, values) = match &value {
        RunResultValue::Success(values) => ("success", values),
        RunResultValue::Panic(values) => ("panic", values),
    };
    let mut out = json!({
        "compiler": label,
        "casm": casm.as_ref().map(|p| p.display().to_string()),
        "status": status,
        "values": values.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "steps": steps,
        "memory_holes": holes,
        "builtins": builtins,
        "bytecode_len": bytecode_len,
        "gas": available_gas.is_some(),
        // A private dictionary may refund gas even in a program built
        // without withdrawals. Expose that ABI value for differential tests.
        "gas_counter": gas_counter.as_ref().map(ToString::to_string),
        "gas_consumed": available_gas.zip(gas_counter.as_ref()).map(|(available, left)| {
            (Felt::from(available) - left).to_string()
        }),
    });
    if standalone {
        out["runtime"] = json!("standalone");
    }
    if let Some((stock, standalone)) = measurements {
        out["memory_profile"] = stock.compare(
            &value, gas_counter.as_ref(), steps, holes, &builtins, standalone.as_ref(),
        )?;
    }
    println!("{}", serde_json::to_string(&out)?);
    Ok(())
}
