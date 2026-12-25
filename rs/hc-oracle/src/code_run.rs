//! Runs plain CASM on the upstream VM, for the operation workbench `hc op`.
//!
//! The other runners of this crate start from Sierra that upstream accepts. A new operation has
//! no such Sierra. Here the input is the code of one function with its arguments, one per cell
//! and pointers for builtins. A run can also go without hints, with the memory that a dishonest
//! prover would choose. The VM then checks every assertion and every range check itself.

use std::collections::BTreeSet;

use anyhow::{Context, Result, anyhow, bail};
use cairo_lang_runner::casm_run::build_cairo_runner;
use cairo_lang_runner::{
    CairoHintProcessor, StarknetExecutionResources, StarknetState, build_hints_dict,
};
use cairo_vm::Felt252;
use cairo_vm::types::builtin_name::BuiltinName;
use cairo_vm::types::relocatable::{MaybeRelocatable, Relocatable};
use cairo_vm::vm::runners::cairo_runner::{CairoRunner, RunResources};
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

use crate::run::hint_from_debug;

/// In the order that the VM demands.
const BUILTINS: [(&str, BuiltinName); 6] = [
    ("Pedersen", BuiltinName::pedersen),
    ("RangeCheck", BuiltinName::range_check),
    ("Bitwise", BuiltinName::bitwise),
    ("EcOp", BuiltinName::ec_op),
    ("Poseidon", BuiltinName::poseidon),
    ("RangeCheck96", BuiltinName::range_check96),
];
const MAX_STEPS: usize = 1_000_000;

/// A cell chosen by the prover: its segment (`stack`, relative to the frame, or a builtin), its
/// offset and its value.
#[derive(Debug, Deserialize)]
struct Preset(String, usize, String);

/// One run of the function at the start of the code.
#[derive(Debug, Deserialize)]
struct Call {
    /// A felt, or `@Builtin` for the start of a builtin's segment.
    args: Vec<String>,
    /// Without it, no hint runs.
    honest: bool,
    #[serde(default)]
    preset: Vec<Preset>,
}

/// The code and its runs.
#[derive(Debug, Deserialize)]
pub struct Input {
    bytecode: Vec<String>,
    /// The hints at a word, in their `Debug` rendering.
    hints: Vec<(usize, Vec<String>)>,
    /// How many cells the function returns.
    outputs: usize,
    runs: Vec<Call>,
}

/// What the VM says.
#[derive(Debug, Serialize)]
pub struct Outcome {
    /// Why the VM refused the run.
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
    /// The word at which it stopped.
    pc: usize,
    steps: usize,
    /// Felts, or `@Builtin+n`.
    outputs: Vec<String>,
    /// The frame, from its first cell up to `ap`. Pointers and holes are empty.
    stack: Vec<Option<String>>,
    /// Which word ran after which, each pair once.
    ways: BTreeSet<(usize, usize)>,
}

/// Runs every call on its own VM.
pub fn run(input: &Input) -> Result<Vec<Outcome>> {
    let hints = input
        .hints
        .iter()
        .map(|(pc, texts)| {
            Ok((*pc, texts.iter().map(|t| hint_from_debug(t)).collect::<Result<_>>()?))
        })
        .collect::<Result<Vec<_>>>()?;
    let data = input
        .bytecode
        .iter()
        .map(|w| Ok(MaybeRelocatable::from(felt(w)?)))
        .collect::<Result<Vec<_>>>()?;
    input.runs.iter().map(|call| one(input, &data, &hints, call)).collect()
}

fn felt(text: &str) -> Result<Felt252> {
    let n: BigInt = text.parse().with_context(|| format!("not a number: {text}"))?;
    Ok(Felt252::from(&n))
}

fn segment(runner: &CairoRunner, name: &str) -> Result<isize> {
    let (_, builtin) = BUILTINS
        .iter()
        .find(|(n, _)| *n == name)
        .ok_or_else(|| anyhow!("no runs with builtin {name}"))?;
    let found = runner.vm.builtin_runners.iter().find(|b| b.name() == *builtin);
    Ok(isize::try_from(found.context("missing builtin")?.base())?)
}

fn one(
    input: &Input,
    data: &[MaybeRelocatable],
    hints: &[(usize, Vec<cairo_lang_casm::hints::Hint>)],
    call: &Call,
) -> Result<Outcome> {
    let (dict, string_to_hint) = build_hints_dict(if call.honest { hints } else { &[] });
    let used = |(name, _): &&(&str, BuiltinName)| {
        call.args.iter().any(|a| a.strip_prefix('@') == Some(*name))
    };
    let builtins = BUILTINS.iter().filter(used).map(|(_, b)| *b).collect();
    let mut runner =
        build_cairo_runner(data.to_vec(), builtins, dict).map_err(|e| anyhow!("VM setup: {e}"))?;
    let mut processor = CairoHintProcessor {
        runner: None,
        user_args: vec![],
        starknet_state: StarknetState::default(),
        string_to_hint,
        run_resources: RunResources::new(MAX_STEPS),
        syscalls_used_resources: StarknetExecutionResources::default(),
        no_temporary_segments: false,
        markers: vec![],
        panic_traceback: vec![],
    };
    runner.initialize_builtins(true)?;
    runner.initialize_segments(None);
    let mut stack = Vec::new();
    for arg in &call.args {
        stack.push(match arg.strip_prefix('@') {
            Some(name) => MaybeRelocatable::from((segment(&runner, name)?, 0)),
            None => felt(arg)?.into(),
        });
    }
    let frame = stack.len() + 2;
    let return_fp = runner.vm.add_memory_segment();
    let end = runner.initialize_function_entrypoint(0, stack, return_fp.into())?;
    let execution = 1;
    for Preset(place, offset, value) in &call.preset {
        let at = if place == "stack" {
            Relocatable::from((execution, frame + offset))
        } else {
            Relocatable::from((segment(&runner, place)?, *offset))
        };
        runner.vm.insert_value(at, felt(value)?)?;
    }
    let refused = |runner: &CairoRunner, e: String| Outcome {
        error: Some(e),
        pc: runner.vm.get_pc().offset,
        steps: 0,
        outputs: vec![],
        stack: vec![],
        ways: BTreeSet::new(),
    };
    if let Err(e) = runner.initialize_vm() {
        return Ok(refused(&runner, e.to_string()));
    }
    // A hint with impossible inputs, such as a division by zero, panics.
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        runner.run_until_pc(end, &mut processor).map_err(|e| e.to_string())
    }));
    std::panic::set_hook(hook);
    if let Err(e) = ran.unwrap_or_else(|_| Err("a hint fails on its inputs".to_owned())) {
        return Ok(refused(&runner, e));
    }
    if let Err(e) = runner.vm.verify_auto_deductions() {
        return Ok(refused(&runner, e.to_string()));
    }
    let ap = runner.vm.get_ap();
    let mut outputs = Vec::new();
    for i in (1..=input.outputs).rev() {
        let at = (ap - i).map_err(|e| anyhow!("missing outputs: {e}"))?;
        outputs.push(match runner.vm.get_maybe(&at) {
            Some(MaybeRelocatable::Int(v)) => v.to_string(),
            Some(MaybeRelocatable::RelocatableValue(p)) => {
                let name = BUILTINS.iter().map(|(n, _)| *n);
                let name = name
                    .into_iter()
                    .find(|n| segment(&runner, n).is_ok_and(|s| s == p.segment_index));
                match name {
                    Some(name) => format!("@{name}+{}", p.offset),
                    None => bail!("an output points to segment {}", p.segment_index),
                }
            }
            None => bail!("an output cell without a value"),
        });
    }
    let stack = (frame..ap.offset)
        .map(|i| match runner.vm.get_maybe(&Relocatable::from((execution, i))) {
            Some(MaybeRelocatable::Int(v)) => Some(v.to_string()),
            _ => None,
        })
        .collect();
    let (pc, steps) = (runner.vm.get_pc().offset, runner.vm.get_current_step());
    // The code is the first segment, which starts at address 1.
    runner.relocate(false, true).map_err(|e| anyhow!("reading the trace: {e}"))?;
    let trace = runner.relocated_trace.context("the VM kept no trace")?;
    let ways = trace.windows(2).map(|w| (w[0].pc - 1, w[1].pc - 1)).collect();
    Ok(Outcome { error: None, pc, steps, outputs, stack, ways })
}
