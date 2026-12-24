//! Runs entry points of a contract class on the official runner (`hc-test/class-run/v1`), to test
//! the limits of `hc bound` with `tools/test_bound.py`.
//!
//! The input is a list of sequences, and the state goes from one call of a sequence to the next.
//! The class can deploy and call itself with the class hash [`CLASS_HASH`]. The runner has its own prices for
//! system calls, which are not those of Starknet. `calls` counts how often each call of a
//! function ran, by its statement, without the functions of called contracts.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, ensure};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::casm_run::run_function;
use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState, initialize_vm};
use cairo_lang_sierra::ids::FunctionId;
use cairo_lang_sierra::program::{GenericArg, Program, Statement};
use cairo_lang_starknet::contract::ContractInfo;
use cairo_lang_starknet_classes::contract_class::ContractClass;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::Felt252;
use serde::Deserialize;
use serde_json::{Value, json};

/// Format tag of [`class_run`].
pub const CLASS_RUN_FORMAT: &str = "hc-test/class-run/v1";

/// The class hash of the class: the text `hc-bound`. Random input does not hit it by chance.
pub const CLASS_HASH: &str = "0x68632d626f756e64";

/// One call of an entry point.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Call {
    selector: String,
    calldata: Vec<String>,
    gas: usize,
}

fn felt(text: &str) -> Result<Felt252> {
    let value = if text.starts_with("0x") {
        Felt252::from_hex(text).ok()
    } else {
        Felt252::from_dec_str(text).ok()
    };
    value.with_context(|| format!("{text} is not a felt"))
}

/// The runner finds the result of an entry point by the name of its type, which a class can leave
/// out. Every entry point returns this enum.
fn name_results(program: &mut Program) {
    let results: BTreeSet<u64> =
        program.funcs.iter().flat_map(|f| &f.signature.ret_types).map(|ty| ty.id).collect();
    for declared in &mut program.type_declarations {
        if declared.long_id.generic_id.0 == "Enum"
            && results.contains(&declared.id.id)
            && let Some(GenericArg::UserType(name)) = declared.long_id.generic_args.first_mut()
            && name.debug_name.is_none()
        {
            name.debug_name = Some("core::panics::PanicResult::".into());
        }
    }
}

/// Run every sequence with a new state.
pub fn class_run(source: &[u8], sequences: &[Vec<Call>]) -> Result<Value> {
    let class: ContractClass = serde_json::from_slice(source).context("not a contract class")?;
    let mut program = class.extract_sierra_program(false)?.program;
    name_results(&mut program);
    let program = program;
    let trial = crate::backend::Trial::extract_class(source)?;
    let config = crate::casm::entry_config(&program, &trial.entries)?;
    let points = &class.entry_points_by_type;
    let id = |index: usize| -> Result<FunctionId> {
        Ok(program.funcs.get(index).context("invalid entry index")?.id.clone())
    };
    let table = |points: &[cairo_lang_starknet_classes::contract_class::ContractEntryPoint]| {
        points
            .iter()
            .map(|point| Ok((Felt252::from(&point.selector), id(point.function_idx)?)))
            .collect::<Result<OrderedHashMap<Felt252, FunctionId>>>()
    };
    let info = ContractInfo {
        constructor: points.constructor.first().map(|p| id(p.function_idx)).transpose()?,
        externals: table(&points.external)?,
        l1_handlers: table(&points.l1_handler)?,
    };
    let mut entries: BTreeMap<Felt252, FunctionId> = BTreeMap::new();
    for point in points.external.iter().chain(&points.l1_handler).chain(&points.constructor) {
        entries.insert(Felt252::from(&point.selector), id(point.function_idx)?);
    }
    let contracts = std::iter::once((felt(CLASS_HASH)?, info)).collect();
    let builder = RunnableBuilder::new(program.clone(), Some(config.clone()))?;
    let runner = SierraCasmRunner::new(program.clone(), Some(config), contracts, None)?;
    let rows = &builder.casm_program().debug_info.sierra_statement_info;
    let direct: BTreeSet<_> = program
        .libfunc_declarations
        .iter()
        .filter(|declared| declared.long_id.generic_id.0 == "function_call")
        .map(|declared| declared.id.id)
        .collect();
    let calls: BTreeMap<usize, usize> = program
        .statements
        .iter()
        .enumerate()
        .filter(|(_, statement)| {
            matches!(statement, Statement::Invocation(call) if direct.contains(&call.libfunc_id.id))
        })
        .map(|(at, _)| (rows[at].start_offset, at))
        .collect();
    let mut out = Vec::new();
    for sequence in sequences {
        let mut state = StarknetState::default();
        let mut rows = Vec::new();
        for call in sequence {
            let entry = entries.get(&felt(&call.selector)?).context("unknown selector")?;
            let function =
                program.funcs.iter().find(|f| f.id == *entry).context("unknown function")?;
            let data = call.calldata.iter().map(|x| Ok(Arg::Value(felt(x)?)));
            let args = vec![Arg::Array(data.collect::<Result<_>>()?)];
            let count = trace(&runner, function, args.clone(), call.gas, state.clone(), &calls)?;
            let result = runner
                .run_function_with_starknet_context(function, args, Some(call.gas), state)
                .map_err(|err| anyhow!("run of {} failed: {err}", call.selector))?;
            let left = result.gas_counter.context("no gas counter")?;
            let left = usize::try_from(left.to_biguint()).context("a negative gas counter")?;
            ensure!(left <= call.gas, "the call gave back more gas than it had");
            rows.push(json!({
                "status": match result.value {
                    RunResultValue::Success(_) => "success",
                    RunResultValue::Panic(_) => "panic",
                },
                "gas": call.gas - left, "calls": count,
            }));
            state = result.starknet_state;
        }
        out.push(rows);
    }
    Ok(json!({
        "format": CLASS_RUN_FORMAT, "upstream": format!("cairo-lang-{}", crate::UPSTREAM_VERSION),
        "class_sha256": hc_core::digest::sha256_hex(source), "sequences": out,
    }))
}

/// Run once more to count the calls.
fn trace(
    runner: &SierraCasmRunner,
    function: &cairo_lang_sierra::program::Function,
    args: Vec<Arg>,
    gas: usize,
    state: StarknetState,
    calls: &BTreeMap<usize, usize>,
) -> Result<BTreeMap<usize, u64>> {
    let (mut processor, ctx) = runner.prepare_starknet_context(function, args, Some(gas), state)?;
    let length = ctx.bytecode.len();
    let trace = run_function(
        ctx.bytecode.iter(),
        ctx.builtins,
        |vm| initialize_vm(vm, length),
        &mut processor,
        ctx.hints_dict,
    )
    .map_err(|err| anyhow!("VM trace replay failed: {err}"))?
    .relocated_trace;
    // The program ends with a return to its header, right before the code of the class.
    let base = trace.last().context("empty VM trace")?.pc + 1;
    let mut out = BTreeMap::new();
    for step in &trace {
        if let Some(statement) = step.pc.checked_sub(base).and_then(|pc| calls.get(&pc)) {
            *out.entry(*statement).or_default() += 1;
        }
    }
    Ok(out)
}
