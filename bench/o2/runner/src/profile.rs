//! Paired resource measurements on the pinned VM. The normal execution
//! remains the reference. For unmetered programs we can often omit the
//! runtime cost table entirely. Count holes by executing that VM as well,
//! without subtracting or marking any memory as accessed.

use anyhow::{Context, Result, ensure};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::casm_run::{build_cairo_runner, run_function_with_runner};
use cairo_lang_runner::{
    Arg, PreparedStarknetContext, RunResultValue, SierraCasmRunner, StarknetState, initialize_vm,
};
use cairo_lang_sierra::program::{Function, GenericArg};
use serde_json::{Value, json};
use starknet_types_core::felt::Felt;

pub struct Profile {
    pub value: RunResultValue,
    pub gas: Option<Felt>,
    pub steps: usize,
    pub holes: usize,
    pub counts: serde_json::Map<String, Value>,
    accessed: bool,
}

impl Profile {
    pub fn compare(
        &self,
        value: &RunResultValue,
        gas: Option<&Felt>,
        steps: usize,
        holes: usize,
        counts: &serde_json::Map<String, Value>,
        standalone: Option<&Self>,
    ) -> Result<Value> {
        ensure!(
            &self.value == value && self.steps == steps && self.holes == holes,
            "reference VM replay differs"
        );
        ensure!(self.gas.as_ref() == gas, "reference gas counter differs");
        ensure!(&self.counts == counts, "reference builtin counts differ");
        if let Some(other) = standalone {
            ensure!(!self.accessed, "cost pointer in use");
            ensure!(other.gas == self.gas, "standalone gas counter differs");
            ensure!(other.value == self.value, "standalone result differs");
            ensure!(
                other.counts == self.counts,
                "standalone builtin counts differ"
            );
            ensure!(other.steps == self.steps, "standalone step count differs");
        }
        Ok(json!({
            "cost_pointer_accessed": self.accessed,
            "stock_holes": self.holes,
            "standalone_holes": standalone.map(|p| p.holes),
        }))
    }
}

pub fn measure(
    builder: &RunnableBuilder,
    runner: &SierraCasmRunner,
    func: &Function,
    args: &[Arg],
    ctx: &PreparedStarknetContext,
    hints: &cairo_lang_runner::casm_run::CairoHintProcessor<'_>,
) -> Result<(Profile, Option<Profile>)> {
    let run = |stock| execute(builder, runner, func, args, ctx, hints, stock);
    let stock = run(true)?;
    let standalone = if stock.accessed {
        None
    } else {
        Some(run(false)?)
    };
    Ok((stock, standalone))
}

pub fn execute(
    builder: &RunnableBuilder,
    runner: &SierraCasmRunner,
    func: &Function,
    args: &[Arg],
    ctx: &PreparedStarknetContext,
    hints: &cairo_lang_runner::casm_run::CairoHintProcessor<'_>,
    stock: bool,
) -> Result<Profile> {
    let (mut hp, _) =
        runner.prepare_starknet_context(func, args.to_vec(), None, StarknetState::default())?;
    hp.string_to_hint = hints.string_to_hint.clone();
    let data = ctx
        .bytecode
        .iter()
        .map(Felt::from)
        .map(Into::into)
        .collect();
    let mut vm = build_cairo_runner(data, ctx.builtins.clone(), ctx.hints_dict.clone())?;
    let mut ptr = None;
    run_function_with_runner(
        |raw| {
            let end = ctx.bytecode.len();
            ptr = (raw.get_pc() + end).ok();
            if stock {
                initialize_vm(raw, end)
            } else {
                Ok(())
            }
        },
        &mut hp,
        &mut vm,
    )?;
    let addr = ptr.context("missing address after bytecode")?;
    let accessed = if stock {
        vm.vm.is_accessed(&addr)?
    } else {
        ensure!(
            vm.vm.get_maybe(&addr).is_none(),
            "program wrote the omitted cost pointer"
        );
        false
    };
    let trace = vm.relocated_trace.as_ref().context("missing trace")?;
    let last = trace.last().context("empty execution")?;
    let first_call = trace
        .iter()
        .position(|r| r.pc > last.pc)
        .context("missing function call")?;
    let last_ret = trace
        .iter()
        .rposition(|r| r.pc > last.pc)
        .context("missing function return")?;
    let mut used = vm.get_execution_resources()?;
    used.n_steps = last_ret + 1 - first_call;
    used += &hp.syscalls_used_resources.basic_resources;
    let returns = builder.generic_id_and_size_from_concrete(&func.signature.ret_types);
    let (results, gas) = runner.get_results_data(&returns, &vm.relocated_memory, last.ap);
    ensure!(results.len() <= 1, "unexpected unmetered ABI");
    let value = match results.into_iter().next() {
        None => RunResultValue::Success(vec![]),
        Some((ty, values)) => {
            let decl = func
                .signature
                .ret_types
                .iter()
                .map(|t| builder.type_long_id(t))
                .find(|d| d.generic_id == ty)
                .context("unknown result type")?;
            let inner = match decl.generic_args.as_slice() {
                [GenericArg::UserType(id), GenericArg::Type(inner), ..]
                    if ty.0.as_str() == "Enum"
                        && id
                            .debug_name
                            .as_ref()
                            .is_some_and(|n| n.starts_with("core::panics::PanicResult::")) =>
                {
                    Some(builder.type_size(inner))
                }
                _ => None,
            };
            SierraCasmRunner::handle_main_return_value(inner, values, &vm.relocated_memory)
        }
    };
    let counts = used
        .builtin_instance_counter
        .into_iter()
        .filter(|(_, k)| *k > 0)
        .map(|(b, k)| (b.to_string(), json!(k)))
        .collect();
    Ok(Profile {
        value,
        steps: used.n_steps,
        gas,
        holes: used.n_memory_holes,
        counts,
        accessed,
    })
}
