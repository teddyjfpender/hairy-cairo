//! Running a Sierra entry point on the upstream VM and reporting resources.

use anyhow::{Context, Result, anyhow, ensure};
use cairo_lang_casm::instructions::Instruction;
use cairo_lang_runnable_utils::builder::{EntryCodeConfig, RunnableBuilder, create_code_footer};
use cairo_lang_runner::casm_run::run_function;
use cairo_lang_runner::{
    Arg, CairoHintProcessor, PreparedStarknetContext, RunResultStarknet, RunResultValue,
    SierraCasmRunner, StarknetExecutionResources, StarknetState, build_hints_dict, initialize_vm,
};
use cairo_lang_sierra::program::{Function, Program};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::vm::runners::cairo_runner::RunResources;
use hc_core::ResourceReport;
use num_bigint::BigInt;
use serde::Serialize;

/// Gas made available to the entry point. Large enough never to bind for corpus programs.
pub const AVAILABLE_GAS: usize = 1 << 40;

/// Outcome of a run.
#[derive(Debug, Clone, Serialize)]
pub struct RunReport {
    /// Entry point that ran.
    pub entry: String,
    /// `success` or `panic`.
    pub status: &'static str,
    /// Returned (or panic) values as decimal felts.
    pub values: Vec<String>,
    /// Resources consumed.
    pub resources: ResourceReport,
    /// Opt-in metered comparison only: counter on entry after the function charge.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub entry_gas: Option<String>,
    /// Opt-in metered comparison only: final implicit gas counter.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gas: Option<String>,
    /// Opt-in program-relative instruction PCs from a fresh VM replay.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pcs: Option<Vec<usize>>,
}

/// Runs the function whose name ends with `entry_suffix` with no user arguments.
pub fn run(program: &Program, entry_suffix: &str, bytecode_len: u64) -> Result<RunReport> {
    run_with(program, entry_suffix, bytecode_len, &[], true)
}

/// Runs the function whose name ends with `entry_suffix` with `args` (decimal felts, one per
/// cell), with [`AVAILABLE_GAS`] when `gas`, otherwise without gas metadata (a program compiled
/// with `compile::cairo_to_sierra_with(.., false)`).
pub fn run_with(
    program: &Program,
    entry_suffix: &str,
    bytecode_len: u64,
    args: &[String],
    gas: bool,
) -> Result<RunReport> {
    run_budget(program, entry_suffix, bytecode_len, args, gas, Observations::default())
}

// Keep the public runner as the result authority. Like census::walk, the
// second execution excludes bootstrap PCs and retains runtime helper PCs.
fn relative_pcs(
    runner: &SierraCasmRunner,
    function: &Function,
    args: Vec<Arg>,
    available: Option<usize>,
) -> Result<Vec<usize>> {
    let (mut processor, ctx) =
        runner.prepare_starknet_context(function, args, available, StarknetState::default())?;
    let data_len = ctx.bytecode.len();
    let trace = run_function(
        ctx.bytecode.iter(),
        ctx.builtins,
        |vm| initialize_vm(vm, data_len),
        &mut processor,
        ctx.hints_dict,
    )
    .map_err(|err| anyhow!("VM trace replay failed: {err}"))?
    .relocated_trace;
    let base =
        trace.last().context("empty VM trace")?.pc.checked_add(1).context("invalid trace base")?;
    Ok(trace.iter().filter_map(|step| step.pc.checked_sub(base)).collect())
}

/// Optional extra observations for differential tests.
#[derive(Clone, Copy, Debug, Default)]
pub struct Observations {
    /// A specific entry budget also requests the final gas counter.
    pub available_gas: Option<usize>,
    /// Replay execution and include program-relative PCs.
    pub trace: bool,
}

/// Explicit budgets expose entry and return counters for differential tests.
/// Without one, preserve the default run and the original artifact format.
pub fn run_budget(
    program: &Program,
    entry_suffix: &str,
    bytecode_len: u64,
    args: &[String],
    gas: bool,
    Observations { available_gas, trace }: Observations,
) -> Result<RunReport> {
    ensure!(gas || available_gas.is_none(), "explicit budget requires metered execution");
    let args = args
        .iter()
        .map(|a| {
            cairo_vm::Felt252::from_dec_str(a)
                .map(Arg::Value)
                .map_err(|_| anyhow!("argument {a} is not a decimal felt"))
        })
        .collect::<Result<Vec<_>>>()?;
    let runner = SierraCasmRunner::new(
        program.clone(),
        gas.then(MetadataComputationConfig::default),
        OrderedHashMap::default(),
        None,
    )?;
    let function = runner.find_function(entry_suffix)?;
    let entry = function.id.to_string();
    let entry_gas = available_gas
        .map(|n| runner.get_initial_available_gas(function, Some(n)))
        .transpose()?
        .map(|n| n.to_string());
    let budget = gas.then_some(available_gas.unwrap_or(AVAILABLE_GAS));
    let pcs = trace.then(|| relative_pcs(&runner, function, args.clone(), budget)).transpose()?;
    let result = runner
        .run_function_with_starknet_context(function, args, budget, StarknetState::default())
        .map_err(|err| anyhow!("run of {entry} failed: {err}"))?;
    let basic = &result.used_resources.basic_resources;
    ensure!(
        pcs.as_ref().is_none_or(|rows| rows.len() == basic.n_steps),
        "VM replay step count differs from public runner"
    );
    let remaining = result.gas_counter.as_ref().map(ToString::to_string);
    ensure!(available_gas.is_none() || remaining.is_some(), "expected an implicit gas result");
    let (status, values) = match &result.value {
        RunResultValue::Success(values) => ("success", values),
        RunResultValue::Panic(values) => ("panic", values),
    };
    Ok(RunReport {
        entry,
        entry_gas,
        gas: available_gas.and(remaining),
        pcs,
        status,
        values: values.iter().map(ToString::to_string).collect(),
        resources: ResourceReport {
            steps: u64::try_from(basic.n_steps)?,
            memory_holes: u64::try_from(basic.n_memory_holes)?,
            builtins: basic
                .builtin_instance_counter
                .iter()
                .filter(|(_, count)| **count > 0)
                .map(|(name, count)| Ok((name.to_string(), u64::try_from(*count)?)))
                .collect::<Result<_>>()?,
            bytecode_len,
        },
    })
}

/// Words and hints of a CASM program to run in place of the one upstream compiles from the
/// Sierra: the bytecode as the artifact prints it (signed decimals), and each instruction's hints
/// by pc in their `Debug` rendering (the artifact's `hints`).
#[derive(Debug, Clone, Default)]
pub struct CasmProgram {
    /// Program words, constant segments included.
    pub bytecode: Vec<String>,
    /// `(pc, hints)` for every instruction that has hints.
    pub hints: Vec<(usize, Vec<String>)>,
}

/// How a run of (possibly forged) CASM ended.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "outcome", rename_all = "kebab-case")]
pub enum CasmRun {
    /// The entry point returned.
    Returned {
        /// `success` or `panic`.
        status: &'static str,
        /// Returned (or panic) values.
        values: Vec<String>,
        /// VM steps of the program (header and footer excluded).
        steps: u64,
        /// The gas counter left when the entry point returned (decimal), if the program has one.
        gas: Option<String>,
    },
    /// The VM stopped with an error (an assertion failed, an unknown hint, ...).
    VmError(String),
    /// The step limit was reached.
    StepLimit,
    /// The upstream runner panicked while reading the result (e.g. the return frame is garbage).
    RunnerPanic,
}

/// The runner's inputs for `casm` in place of the program upstream compiles from `program`: the
/// hint processor, the prepared program behind the same entry header and footer, and the length
/// of that header. The entry header calls the function at the pc upstream placed it, so code
/// inserted before an entry is executed.
pub(crate) fn prepare_casm<'a>(
    runner: &'a SierraCasmRunner,
    function: &Function,
    program: &Program,
    casm: &CasmProgram,
    max_steps: usize,
) -> Result<(CairoHintProcessor<'a>, PreparedStarknetContext, usize)> {
    let limits = Limits { gas: Some(AVAILABLE_GAS), steps: max_steps };
    prepare_call(runner, function, program, casm, vec![], &limits)
}

/// What a run may use. A program without a gas counter has no gas.
pub(crate) struct Limits {
    pub(crate) gas: Option<usize>,
    pub(crate) steps: usize,
}

/// As [`prepare_casm`], with arguments, and without gas metadata if there is no gas.
pub(crate) fn prepare_call<'a>(
    runner: &'a SierraCasmRunner,
    function: &Function,
    program: &Program,
    casm: &CasmProgram,
    args: Vec<Arg>,
    limits: &Limits,
) -> Result<(CairoHintProcessor<'a>, PreparedStarknetContext, usize)> {
    let config = limits.gas.map(|_| MetadataComputationConfig::default());
    let builder = RunnableBuilder::new(program.clone(), config)?;
    let (processor, prepared) =
        runner.prepare_starknet_context(function, args, limits.gas, StarknetState::default())?;
    let header = builder.create_wrapper_info(function, EntryCodeConfig::testing())?.header;
    splice(&builder, &header, processor, prepared, casm, limits.steps)
}

/// As [`prepare_casm`], behind upstream's executable wrapper and with an empty input. The wrapper
/// passes its own gas counter. It is configured to emulate the system builtin, which some corpus
/// programs need.
pub(crate) fn prepare_executable<'a>(
    runner: &'a SierraCasmRunner,
    program: &Program,
    entry_suffix: &str,
    casm: &CasmProgram,
    max_steps: usize,
) -> Result<(CairoHintProcessor<'a>, PreparedStarknetContext, usize)> {
    let builder =
        RunnableBuilder::new(program.clone(), Some(MetadataComputationConfig::default()))?;
    let function = builder.find_function(entry_suffix)?;
    crate::wrapper::executable_signature(&builder, function)?;
    let config = EntryCodeConfig::executable(true, None);
    let header = builder.create_wrapper_info(function, config.clone())?.header;
    let (assembled, builtins) = builder.assemble_function_program(function, config)?;
    let (hints_dict, string_to_hint) = build_hints_dict(&assembled.hints);
    let processor = CairoHintProcessor {
        runner: Some(runner),
        user_args: vec![vec![Arg::Array(vec![])]],
        starknet_state: StarknetState::default(),
        string_to_hint,
        run_resources: RunResources::default(),
        syscalls_used_resources: StarknetExecutionResources::default(),
        no_temporary_segments: false,
        markers: vec![],
        panic_traceback: vec![],
    };
    let prepared = PreparedStarknetContext { hints_dict, bytecode: assembled.bytecode, builtins };
    splice(&builder, &header, processor, prepared, casm, max_steps)
}

/// Puts `casm` where `prepared` has the program upstream compiled, between `header` and the footer.
fn splice<'a>(
    builder: &RunnableBuilder,
    header: &[Instruction],
    mut processor: CairoHintProcessor<'a>,
    prepared: PreparedStarknetContext,
    casm: &CasmProgram,
    max_steps: usize,
) -> Result<(CairoHintProcessor<'a>, PreparedStarknetContext, usize)> {
    let genuine_len = builder.casm_program().assemble().bytecode.len();
    let footer: Vec<BigInt> =
        create_code_footer().iter().flat_map(|i| i.assemble().encode()).collect();
    let header_len = prepared
        .bytecode
        .len()
        .checked_sub(genuine_len + footer.len())
        .ok_or_else(|| anyhow!("entry header has negative length"))?;

    // Hints by rendering: the genuine program's, then any other parsed from its rendering.
    let known: std::collections::HashMap<String, cairo_lang_casm::hints::Hint> = builder
        .casm_program()
        .instructions
        .iter()
        .flat_map(|i| i.hints.iter())
        .map(|h| (h.representing_string(), h.clone()))
        .collect();
    let mut hints = Vec::with_capacity(casm.hints.len());
    for (pc, texts) in &casm.hints {
        let list = texts
            .iter()
            .map(|t| match known.get(t) {
                Some(h) => Ok(h.clone()),
                None => hint_from_debug(t).with_context(|| format!("hint at pc {pc}")),
            })
            .collect::<Result<Vec<_>>>()?;
        hints.push((header_len + pc, list));
    }
    // The header's own hints are kept.
    let header_hints: Vec<_> = header
        .iter()
        .scan(0, |pc, i| {
            let at = *pc;
            *pc += i.body.op_size();
            Some((at, i.hints.clone()))
        })
        .filter(|(_, h)| !h.is_empty())
        .collect();
    hints.extend(header_hints);
    let (hints_dict, string_to_hint) = build_hints_dict(&hints);
    processor.string_to_hint = string_to_hint;
    processor.run_resources = RunResources::new(max_steps);

    let mut bytecode: Vec<BigInt> = prepared.bytecode[..header_len].to_vec();
    for word in &casm.bytecode {
        bytecode.push(word.parse().map_err(|_| anyhow!("bad word {word}"))?);
    }
    bytecode.extend(footer);
    let prepared = PreparedStarknetContext { hints_dict, bytecode, builtins: prepared.builtins };
    Ok((processor, prepared, header_len))
}

/// Runs `casm` in place of the program upstream compiles from `program`, behind the same entry
/// header and footer, with at most `max_steps` VM steps.
pub fn run_casm(
    program: &Program,
    entry_suffix: &str,
    casm: &CasmProgram,
    max_steps: usize,
) -> Result<CasmRun> {
    let runner = SierraCasmRunner::new(
        program.clone(),
        Some(MetadataComputationConfig::default()),
        OrderedHashMap::default(),
        None,
    )?;
    let function = runner.find_function(entry_suffix)?;
    let (processor, prepared, _) = prepare_casm(&runner, function, program, casm, max_steps)?;
    Ok(match finish(&runner, function, processor, prepared) {
        Ended::RunnerPanic => CasmRun::RunnerPanic,
        Ended::StepLimit => CasmRun::StepLimit,
        Ended::VmError(why) => CasmRun::VmError(why),
        Ended::Returned(result) => returned(&result)?,
    })
}

/// How a prepared run ended.
pub(crate) enum Ended {
    Returned(Box<RunResultStarknet>),
    VmError(String),
    StepLimit,
    RunnerPanic,
}

/// Runs a prepared program to its end.
pub(crate) fn finish(
    runner: &SierraCasmRunner,
    function: &Function,
    mut processor: CairoHintProcessor<'_>,
    prepared: PreparedStarknetContext,
) -> Ended {
    // A forged frame can make the runner's result reader panic; that is an outcome, not a crash,
    // so the panic message is silenced for the duration of the run.
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        runner.run_function_with_prepared_starknet_context(function, &mut processor, prepared)
    }));
    std::panic::set_hook(hook);
    match outcome {
        Err(_) => Ended::RunnerPanic,
        Ok(Err(err)) => {
            let text = err.to_string();
            if text.contains("RunResources has no remaining steps") {
                Ended::StepLimit
            } else {
                Ended::VmError(text.lines().next().unwrap_or_default().to_owned())
            }
        }
        Ok(Ok(result)) => Ended::Returned(Box::new(result)),
    }
}

/// The outcome of a run that returned: status, values, steps and the gas counter left.
fn returned(result: &RunResultStarknet) -> Result<CasmRun> {
    let (status, values) = match &result.value {
        RunResultValue::Success(values) => ("success", values),
        RunResultValue::Panic(values) => ("panic", values),
    };
    Ok(CasmRun::Returned {
        status,
        values: values.iter().map(ToString::to_string).collect(),
        steps: u64::try_from(result.used_resources.basic_resources.n_steps)?,
        gas: result.gas_counter.as_ref().map(ToString::to_string),
    })
}

/// Rebuilds an upstream hint from its `Debug` rendering (`Hint::representing_string`, the form the
/// CASM artifact stores), for hints a forgery rewrote. The rendering is read as a value tree and
/// handed to the hint's serde `Deserialize`; the result must render back to `text` exactly.
pub fn hint_from_debug(text: &str) -> Result<cairo_lang_casm::hints::Hint> {
    let mut parser = DebugParser { s: text.as_bytes(), i: 0 };
    let value = parser.value()?;
    parser.ws();
    anyhow::ensure!(parser.i == parser.s.len(), "trailing text in hint {text}");
    let hint: cairo_lang_casm::hints::Hint =
        serde_json::from_value(value).with_context(|| format!("reading hint {text}"))?;
    anyhow::ensure!(hint.representing_string() == text, "hint does not round-trip: {text}");
    Ok(hint)
}

/// Variants of upstream's `#[serde(untagged)]` hint enums: their name is not part of the serde form.
const UNTAGGED: [&str; 4] = ["Core", "Deprecated", "Starknet", "External"];
/// Plain structs (serialised as maps, not as externally tagged enum variants).
const STRUCTS: [&str; 2] = ["CellRef", "BinOpOperand"];

struct DebugParser<'a> {
    s: &'a [u8],
    i: usize,
}

impl DebugParser<'_> {
    fn ws(&mut self) {
        while self.s.get(self.i).is_some_and(u8::is_ascii_whitespace) {
            self.i += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.ws();
        self.s.get(self.i).copied()
    }

    fn expect(&mut self, c: u8) -> Result<()> {
        anyhow::ensure!(self.peek() == Some(c), "expected `{}` at {}", c as char, self.i);
        self.i += 1;
        Ok(())
    }

    fn take(&mut self, f: impl Fn(u8) -> bool) -> &str {
        let start = self.i;
        while self.s.get(self.i).copied().is_some_and(&f) {
            self.i += 1;
        }
        std::str::from_utf8(&self.s[start..self.i]).unwrap_or_default()
    }

    fn list(&mut self, close: u8, mut item: impl FnMut(&mut Self) -> Result<()>) -> Result<()> {
        if self.peek() == Some(close) {
            self.i += 1;
            return Ok(());
        }
        loop {
            item(self)?;
            match self.peek() {
                Some(b',') => {
                    self.i += 1;
                    if self.peek() == Some(close) {
                        self.i += 1;
                        return Ok(());
                    }
                }
                Some(c) if c == close => {
                    self.i += 1;
                    return Ok(());
                }
                _ => anyhow::bail!("bad list at {}", self.i),
            }
        }
    }

    fn value(&mut self) -> Result<serde_json::Value> {
        use serde_json::{Map, Value};
        match self.peek() {
            Some(b'[') => {
                self.i += 1;
                let mut items = Vec::new();
                self.list(b']', |p| {
                    items.push(p.value()?);
                    Ok(())
                })?;
                Ok(Value::Array(items))
            }
            Some(b'"') => {
                self.i += 1;
                let text = self.take(|c| c != b'"').to_owned();
                self.expect(b'"')?;
                Ok(Value::String(text))
            }
            Some(c) if c == b'-' || c.is_ascii_digit() => {
                let text = self.take(|c| c == b'-' || c.is_ascii_digit()).to_owned();
                Ok(text.parse::<i64>().map_or_else(|_| Value::String(text), Value::from))
            }
            Some(c) if c.is_ascii_alphabetic() => {
                let name = self.take(|c| c.is_ascii_alphanumeric() || c == b'_').to_owned();
                match self.peek() {
                    Some(b'(') => {
                        self.i += 1;
                        let mut items = Vec::new();
                        self.list(b')', |p| {
                            items.push(p.value()?);
                            Ok(())
                        })?;
                        let inner =
                            if items.len() == 1 { items.remove(0) } else { Value::Array(items) };
                        Ok(match name.as_str() {
                            "Some" => inner,
                            n if UNTAGGED.contains(&n) => inner,
                            _ => Value::Object(Map::from_iter([(name, inner)])),
                        })
                    }
                    Some(b'{') => {
                        self.i += 1;
                        let mut fields = Map::new();
                        self.list(b'}', |p| {
                            p.ws();
                            let key = p.take(|c| c.is_ascii_alphanumeric() || c == b'_').to_owned();
                            p.expect(b':')?;
                            fields.insert(key, p.value()?);
                            Ok(())
                        })?;
                        if name == "BigIntAsHex" {
                            let n: BigInt = match fields.get("value") {
                                Some(Value::Number(n)) => n.to_string().parse()?,
                                Some(Value::String(s)) => s.parse()?,
                                _ => anyhow::bail!("BigIntAsHex without value"),
                            };
                            let sign = if n.sign() == num_bigint::Sign::Minus { "-" } else { "" };
                            return Ok(Value::String(format!("{sign}{:#x}", n.magnitude())));
                        }
                        Ok(if STRUCTS.contains(&name.as_str()) {
                            Value::Object(fields)
                        } else {
                            Value::Object(Map::from_iter([(name, Value::Object(fields))]))
                        })
                    }
                    _ if name == "None" => Ok(Value::Null),
                    _ if name == "true" || name == "false" => Ok(Value::Bool(name == "true")),
                    _ => Ok(Value::String(name)),
                }
            }
            other => anyhow::bail!("unexpected {:?} at {}", other.map(char::from), self.i),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::hint_from_debug;

    #[test]
    fn hints_round_trip_through_their_debug_rendering() {
        for text in [
            "Core(Core(TestLessThan { lhs: BinOp(BinOpOperand { op: Add, a: CellRef { register: AP, offset: -24 }, b: Deref(CellRef { register: AP, offset: -1 }) }), rhs: Immediate(BigIntAsHex { value: 4294967296 }), dst: CellRef { register: AP, offset: 0 } }))",
            "Starknet(SystemCall { system: Deref(CellRef { register: FP, offset: -3 }) })",
            "Core(Core(AllocSegment { dst: CellRef { register: AP, offset: 0 } }))",
        ] {
            assert_eq!(hint_from_debug(text).expect(text).representing_string(), text);
        }
    }
}
