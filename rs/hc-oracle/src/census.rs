//! Overhead census: a step-exact profile of one upstream run, attributed to Sierra statements and
//! CASM instructions.
//!
//! The run is the one `SierraCasmRunner::run_function_with_starknet_context` performs
//! (`cairo-lang-runner-2.22.0/src/lib.rs`), split into its two public halves
//! (`prepare_starknet_context`, then `casm_run::run_function`) so the relocated trace is kept.
//! Header and footer steps (the runner's entry code) are skipped exactly as
//! `ProfilingInfo::from_trace` does (`cairo-lang-runner-2.22.0/src/profiling.rs`): the program is
//! loaded right after the last trace pc, and pcs at or past the bytecode end are the footer.
//!
//! Memory holes are attributed to the statement whose instruction moved `ap` past the unwritten
//! cell. Classification into overhead classes is not done here; it is a table over this raw data
//! (see `docs/research/overhead-census.md`).

use std::collections::BTreeMap;

use anyhow::{Result, anyhow};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::casm_run::run_function;
use cairo_lang_runner::{RunResultValue, SierraCasmRunner, StarknetState, initialize_vm};
use cairo_lang_sierra::program::{GenStatement, GenericArg, Program};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use serde::Serialize;

use crate::run::AVAILABLE_GAS;

/// Compiles like [`crate::compile::cairo_to_sierra`], optionally without the automatic
/// `withdraw_gas` the lowering inserts into every cycle of the call graph
/// (`cairo-lang-lowering-2.22.0/src/add_withdraw_gas/mod.rs`). Without it the program is what an
/// off-chain `#[executable]` gets; it is not a valid Starknet contract.
pub fn cairo_to_sierra(
    path: &std::path::Path,
    corelib_src: &std::path::Path,
    auto_withdraw_gas: bool,
) -> Result<Program> {
    use cairo_lang_compiler::db::{RootDatabase, validate_corelib};
    use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
    use cairo_lang_compiler::project::setup_project;
    use cairo_lang_compiler::{CompilerConfig, compile_prepared_db_program};
    use cairo_lang_filesystem::db::init_dev_corelib;
    use cairo_lang_filesystem::ids::CrateInput;

    let mut builder = RootDatabase::builder();
    if !auto_withdraw_gas {
        builder.skip_auto_withdraw_gas();
    }
    let mut db = builder.build()?;
    init_dev_corelib(&mut db, corelib_src.to_path_buf());
    validate_corelib(&db)?;
    let crates = setup_project(&mut db, path).map_err(|err| anyhow!("{err:?}"))?;
    let mut diagnostics = String::new();
    compile_prepared_db_program(
        &db,
        CrateInput::into_crate_ids(&db, crates),
        CompilerConfig {
            diagnostics_reporter: DiagnosticsReporter::write_to_string(&mut diagnostics),
            replace_ids: true,
            ..CompilerConfig::default()
        },
    )
    .map_err(|err| anyhow!("{err}\n{diagnostics}"))
}

/// Pseudo instruction key for steps spent in code appended past the program's bytecode.
const FOOTER: usize = usize::MAX;

/// One executed CASM instruction.
#[derive(Debug, Clone, Serialize)]
pub struct InstructionWeight {
    /// Offset of the instruction inside its statement's CASM block (0 = first instruction).
    pub offset: usize,
    /// Upstream rendering of the instruction.
    pub text: String,
    /// Steps spent on it.
    pub steps: u64,
}

/// One Sierra statement that executed at least once.
#[derive(Debug, Clone, Serialize)]
pub struct StatementWeight {
    /// Statement index in the Sierra program.
    pub idx: usize,
    /// Concrete libfunc debug name, or `return`.
    pub libfunc: String,
    /// Generic libfunc id, or `return`.
    pub generic: String,
    /// Generic type id (e.g. `Enum`, `Struct`, `u32`) of the libfunc's first type argument, if any.
    pub arg_type_generic: String,
    /// User function containing the statement.
    pub function: String,
    /// CASM instructions emitted for the statement (static size).
    pub casm_len: usize,
    /// Times control entered the statement's CASM block at its first instruction.
    pub invocations: u64,
    /// Steps spent in the statement's CASM block.
    pub steps: u64,
    /// Unwritten execution-segment cells that this statement's instructions skipped `ap` over.
    pub holes: u64,
    /// Per-instruction steps (only instructions that executed).
    pub instructions: Vec<InstructionWeight>,
}

/// The census of one run.
#[derive(Debug, Clone, Serialize)]
pub struct Census {
    /// Entry function.
    pub entry: String,
    /// `success` or `panic`.
    pub status: &'static str,
    /// Returned values.
    pub values: Vec<String>,
    /// VM steps reported by the runner (header and footer removed).
    pub steps: u64,
    /// Steps attributed to statements (must equal `steps`).
    pub attributed_steps: u64,
    /// Memory holes reported by the VM.
    pub memory_holes: u64,
    /// Holes attributed to statements by the `ap`-advance rule.
    pub attributed_holes: u64,
    /// Builtin instances used.
    pub builtins: BTreeMap<String, u64>,
    /// Bytecode length of the program (words), excluding entry code.
    pub bytecode_len: usize,
    /// Executed statements in program order.
    pub statements: Vec<StatementWeight>,
}

fn function_of(program: &Program) -> impl Fn(usize) -> String + '_ {
    let mut entries: Vec<(usize, String)> =
        program.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
    entries.sort();
    move |idx| {
        let pos = entries.partition_point(|(entry, _)| *entry <= idx);
        entries.get(pos.wrapping_sub(1)).map_or_else(String::new, |(_, name)| name.clone())
    }
}

/// Concrete libfunc name, generic libfunc id and first type argument's generic type id of a
/// statement (`return` for return statements).
fn describe(program: &Program, idx: usize) -> Result<(String, String, String)> {
    Ok(match &program.statements[idx] {
        GenStatement::Invocation(inv) => {
            let decl = program
                .libfunc_declarations
                .iter()
                .find(|d| d.id == inv.libfunc_id)
                .ok_or_else(|| anyhow!("undeclared libfunc {}", inv.libfunc_id))?;
            let arg_type = decl.long_id.generic_args.iter().find_map(|arg| match arg {
                GenericArg::Type(ty) => program
                    .type_declarations
                    .iter()
                    .find(|t| t.id == *ty)
                    .map(|t| t.long_id.generic_id.to_string()),
                _ => None,
            });
            (
                inv.libfunc_id.to_string(),
                decl.long_id.generic_id.to_string(),
                arg_type.unwrap_or_default(),
            )
        }
        GenStatement::Return(_) => ("return".to_string(), "return".to_string(), String::new()),
    })
}

/// Maps each instruction-start pc to (statement idx, instruction offset in statement,
/// instruction index); also returns each statement's instruction count and the bytecode length.
#[allow(clippy::type_complexity)]
fn pc_owners(
    casm: &cairo_lang_sierra_to_casm::compiler::CairoProgram,
) -> (Vec<Option<(usize, usize, usize)>>, Vec<usize>, usize) {
    let infos = &casm.debug_info.sierra_statement_info;
    let bytecode_len = infos.last().map_or(0, |info| info.end_offset);
    let mut pc_owner: Vec<Option<(usize, usize, usize)>> = vec![None; bytecode_len];
    let mut instr_pc = Vec::with_capacity(casm.instructions.len());
    let mut pc = 0;
    for instruction in &casm.instructions {
        instr_pc.push(pc);
        pc += instruction.body.op_size();
    }
    // Statements are contiguous in bytecode; the owner of a pc is the first whose end is past it.
    let mut casm_len = vec![0usize; infos.len()];
    for (i, ipc) in instr_pc.iter().enumerate() {
        let idx = infos.partition_point(|info| info.end_offset <= *ipc);
        if idx < infos.len() {
            pc_owner[*ipc] = Some((idx, casm_len[idx], i));
            casm_len[idx] += 1;
        }
    }

    (pc_owner, casm_len, bytecode_len)
}

/// The two registers of a relocated trace entry the census needs.
#[derive(Debug, Clone, Copy)]
struct Registers {
    pc: usize,
    ap: usize,
}

/// Per-statement and per-instruction weights of one trace.
#[derive(Debug)]
struct Walk {
    stmt_steps: BTreeMap<usize, u64>,
    stmt_inv: BTreeMap<usize, u64>,
    stmt_holes: BTreeMap<usize, u64>,
    instr_steps: BTreeMap<(usize, usize, usize), u64>,
    attributed: u64,
    attributed_holes: u64,
}

/// Walks the relocated trace, skipping the runner's entry code, and charges every step (and every
/// hole `ap` skips over) to its statement.
fn walk(
    trace: &[Registers],
    written: &[bool],
    pc_owner: &[Option<(usize, usize, usize)>],
    bytecode_len: usize,
) -> Result<Walk> {
    let header_end = trace.last().ok_or_else(|| anyhow!("empty trace"))?.pc;
    let load_offset = header_end + 1;
    let mut stmt_steps: BTreeMap<usize, u64> = BTreeMap::new();
    let mut stmt_inv: BTreeMap<usize, u64> = BTreeMap::new();
    let mut stmt_holes: BTreeMap<usize, u64> = BTreeMap::new();
    let mut instr_steps: BTreeMap<(usize, usize, usize), u64> = BTreeMap::new();
    let mut attributed = 0u64;
    let mut attributed_holes = 0u64;
    let mut last: Option<(usize, usize, usize)> = None;
    for (i, step) in trace.iter().enumerate() {
        let Some(real_pc) = step.pc.checked_sub(load_offset) else { continue };
        // Past the bytecode end lies code the builder appends (the builtin cost table getter,
        // const segments). The runner counts those steps; charge them to the calling statement.
        let (idx, offset, instr) = if real_pc >= bytecode_len {
            let (idx, _, _) =
                last.ok_or_else(|| anyhow!("footer pc {real_pc} before any statement"))?;
            (idx, FOOTER, FOOTER)
        } else {
            pc_owner[real_pc].ok_or_else(|| anyhow!("pc {real_pc} is not an instruction start"))?
        };
        last = Some((idx, offset, instr));
        attributed += 1;
        *stmt_steps.entry(idx).or_default() += 1;
        *instr_steps.entry((idx, offset, instr)).or_default() += 1;
        if offset == 0 {
            *stmt_inv.entry(idx).or_default() += 1;
        }
        if let Some(next) = trace.get(i + 1)
            && next.ap > step.ap
        {
            let holes = (step.ap..next.ap)
                .filter(|addr| !written.get(*addr).copied().unwrap_or(false))
                .count() as u64;
            *stmt_holes.entry(idx).or_default() += holes;
            attributed_holes += holes;
        }
    }

    Ok(Walk { stmt_steps, stmt_inv, stmt_holes, instr_steps, attributed, attributed_holes })
}

/// Runs the entry whose name ends with `entry_suffix` and returns its census.
///
/// With `gas` false the program is lowered without gas metadata, as `cairo-run` without
/// `--available-gas` does; that only succeeds for programs compiled without automatic gas.
pub fn census(program: &Program, entry_suffix: &str, gas: bool) -> Result<Census> {
    let metadata = gas.then(MetadataComputationConfig::default);
    let available_gas = gas.then_some(AVAILABLE_GAS);
    let runner =
        SierraCasmRunner::new(program.clone(), metadata.clone(), OrderedHashMap::default(), None)?;
    let func = runner.find_function(entry_suffix)?;
    let entry = func.id.to_string();
    let (mut hint_processor, ctx) =
        runner.prepare_starknet_context(func, vec![], available_gas, StarknetState::default())?;
    let data_len = ctx.bytecode.len();
    let result = run_function(
        ctx.bytecode.iter(),
        ctx.builtins,
        |vm| initialize_vm(vm, data_len),
        &mut hint_processor,
        ctx.hints_dict,
    )
    .map_err(|err| anyhow!("run of {entry} failed: {err}"))?;
    // Recompute the runner's reported value and step count through the public path, so the
    // census total is checked against the number every other tool quotes.
    let reported = runner
        .run_function_with_starknet_context(func, vec![], available_gas, StarknetState::default())
        .map_err(|err| anyhow!("run of {entry} failed: {err}"))?;
    let basic = &reported.used_resources.basic_resources;
    let (status, values) = match &reported.value {
        RunResultValue::Success(values) => ("success", values),
        RunResultValue::Panic(values) => ("panic", values),
    };

    let builder = RunnableBuilder::new(program.clone(), metadata)?;
    let casm = builder.casm_program();
    let (pc_owner, casm_len, bytecode_len) = pc_owners(casm);
    let trace: Vec<Registers> =
        result.relocated_trace.iter().map(|e| Registers { pc: e.pc, ap: e.ap }).collect();
    let written: Vec<bool> = result.memory.iter().map(Option::is_some).collect();
    let Walk { stmt_steps, stmt_inv, stmt_holes, instr_steps, attributed, attributed_holes } =
        walk(&trace, &written, &pc_owner, bytecode_len)?;

    let function = function_of(program);
    let mut statements = Vec::with_capacity(stmt_steps.len());
    for (idx, steps) in &stmt_steps {
        let (libfunc, generic, arg_type_generic) = describe(program, *idx)?;
        let instructions = instr_steps
            .range((*idx, 0, 0)..(*idx + 1, 0, 0))
            .map(|((_, offset, instr), steps)| InstructionWeight {
                offset: *offset,
                text: casm.instructions.get(*instr).map_or_else(
                    || "<appended code past the bytecode end: builtin cost table>".to_string(),
                    ToString::to_string,
                ),
                steps: *steps,
            })
            .collect();
        statements.push(StatementWeight {
            idx: *idx,
            libfunc,
            generic,
            arg_type_generic,
            function: function(*idx),
            casm_len: casm_len[*idx],
            invocations: stmt_inv.get(idx).copied().unwrap_or(0),
            steps: *steps,
            holes: stmt_holes.get(idx).copied().unwrap_or(0),
            instructions,
        });
    }
    Ok(Census {
        entry,
        status,
        values: values.iter().map(ToString::to_string).collect(),
        steps: u64::try_from(basic.n_steps)?,
        attributed_steps: attributed,
        memory_holes: u64::try_from(basic.n_memory_holes)?,
        attributed_holes,
        builtins: basic
            .builtin_instance_counter
            .iter()
            .filter(|(_, count)| **count > 0)
            .map(|(name, count)| Ok((name.to_string(), u64::try_from(*count)?)))
            .collect::<Result<_>>()?,
        bytecode_len,
        statements,
    })
}
