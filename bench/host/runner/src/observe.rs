//! Write requests to, and read replies from, the memory that upstream's hint processor works on.
use super::*;
use cairo_lang_casm::hints::{Hint, StarknetHint};
use cairo_lang_casm::operand::{CellRef, Register, ResOperand};
use cairo_lang_runner::casm_run::{StarknetHintProcessor, extract_relocatable};
use cairo_lang_runner::{CairoHintProcessor, RunResultValue, StarknetExecutionResources};
use cairo_lang_utils::bigint::BigIntAsHex;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use cairo_vm::hint_processor::hint_processor_definition::{HintProcessorLogic, HintReference};
use cairo_vm::serde::deserialize_program::ApTracking;
use cairo_vm::types::exec_scope::ExecutionScopes;
use cairo_vm::types::relocatable::Relocatable;
use cairo_vm::vm::errors::hint_errors::HintError;
use cairo_vm::vm::errors::vm_errors::VirtualMachineError;
use cairo_vm::vm::runners::cairo_runner::{ResourceTracker, RunResources};
use cairo_vm::vm::vm_core::VirtualMachine;
use num_bigint::{BigInt, Sign};
use starknet_types_core::hash::Poseidon;
use std::{
    any::Any,
    collections::{BTreeSet, HashMap},
    sync::Arc,
};

/// Arguments and results of the recorded system calls: `f` a word, `s` a span, `i` execution info.
const LAYOUTS: [(&str, &str, &str); 12] = [
    ("StorageRead", "ff", "f"),
    ("StorageWrite", "fff", ""),
    ("EmitEvent", "ss", ""),
    ("SendMessageToL1", "fs", ""),
    ("GetExecutionInfo", "", "i"),
    ("CallContract", "ffs", "s"),
    ("LibraryCall", "ffs", "s"),
    ("Deploy", "ffsf", "fs"),
    ("ReplaceClass", "f", ""),
    ("GetClassHashAt", "f", "f"),
    ("GetBlockHash", "f", "f"),
    ("MetaTxV0", "ffss", "s"),
];

fn layout(name: &str) -> Result<(&'static str, &'static str)> {
    let row = LAYOUTS.iter().find(|r| r.0 == name);
    row.map(|r| (r.1, r.2)).with_context(|| format!("unrecorded system call {name}"))
}

/// Read consecutive cells.
struct Cursor<'a> {
    vm: &'a VirtualMachine,
    at: Relocatable,
}

impl Cursor<'_> {
    fn next(&mut self) -> Result<Relocatable> {
        let p = self.at;
        self.at = (p + 1usize)?;
        Ok(p)
    }
    fn word(&mut self) -> Result<Felt> {
        let p = self.next()?;
        Ok(*self.vm.get_integer(p)?)
    }
    fn pointer(&mut self) -> Result<Self> {
        let p = self.next()?;
        Ok(Self { vm: self.vm, at: self.vm.get_relocatable(p)? })
    }
    fn words(&mut self, n: usize) -> Result<Value> {
        Ok(words(&(0..n).map(|_| self.word()).collect::<Result<Vec<_>>>()?))
    }
    fn span(&mut self) -> Result<Value> {
        let (mut start, end) = (self.pointer()?, self.pointer()?);
        start.words((end.at - start.at)?)
    }
    /// All lists of `ExecutionInfo` in version 3.
    fn info(&mut self) -> Result<Vec<Value>> {
        let mut info = self.pointer()?;
        let (mut block, mut tx) = (info.pointer()?, info.pointer()?);
        Ok(vec![
            block.words(3)?,
            tx.words(3)?,
            tx.span()?,
            tx.words(3)?,
            tx.span()?,
            tx.words(1)?,
            tx.span()?,
            tx.words(2)?,
            tx.span()?,
            tx.span()?,
            info.words(3)?,
        ])
    }
    fn group(&mut self, kinds: &str) -> Result<Vec<Value>> {
        let mut out = vec![];
        for k in kinds.chars() {
            match k {
                'f' => out.push(self.words(1)?),
                's' => out.push(self.span()?),
                _ => out.extend(self.info()?),
            }
        }
        Ok(out)
    }
}

/// One finished system call: name, gas, arguments, gas after it, `done` or `failed`, and data.
fn event(vm: &VirtualMachine, at: Relocatable) -> Result<Value> {
    let mut c = Cursor { vm, at };
    let name =
        String::from_utf8(c.word()?.to_bytes_be().into_iter().skip_while(|b| *b == 0).collect())?;
    let (inputs, outputs) = layout(&name)?;
    let gas = c.word()?.to_string();
    let args = c.group(inputs)?;
    let after = c.word()?.to_string();
    let (flag, data) = match c.word()? {
        f if f == Felt::ZERO => ("done", json!(c.group(outputs)?)),
        f if f == Felt::ONE => ("failed", c.span()?),
        f => bail!("flag {f}"),
    };
    Ok(json!([name, gas, args, after, flag, data]))
}

fn ap(offset: i16) -> CellRef {
    CellRef { register: Register::AP, offset }
}

fn processor<'a>(
    runner: &'a SierraCasmRunner,
    state: &mut StarknetState,
) -> CairoHintProcessor<'a> {
    CairoHintProcessor {
        runner: Some(runner),
        user_args: vec![],
        string_to_hint: Default::default(),
        starknet_state: std::mem::take(state),
        run_resources: RunResources::default(),
        syscalls_used_resources: Default::default(),
        no_temporary_segments: true,
        markers: vec![],
        panic_traceback: vec![],
    }
}

fn machine() -> VirtualMachine {
    let mut vm = VirtualMachine::new(false, false);
    vm.add_memory_segment();
    vm.add_memory_segment();
    vm
}

/// A segment with these words, and its end.
fn segment(vm: &mut VirtualMachine, values: &[Felt]) -> Result<(Relocatable, Relocatable)> {
    let start = vm.add_memory_segment();
    for (i, v) in values.iter().enumerate() {
        vm.insert_value((start + i)?, *v)?;
    }
    Ok((start, (start + values.len())?))
}

/// Use one of upstream's test commands, which set the context and read the logs.
fn command(
    runner: &SierraCasmRunner,
    state: &mut StarknetState,
    name: &str,
    values: &[Felt],
) -> Result<Vec<Felt>> {
    let mut vm = machine();
    let (start, end) = segment(&mut vm, values)?;
    let frame = vm.get_ap();
    vm.insert_value(frame, start)?;
    vm.insert_value((frame + 1usize)?, end)?;
    let selector = BigIntAsHex { value: BigInt::from_bytes_be(Sign::Plus, name.as_bytes()) };
    let hint: Box<dyn Any> = Box::new(Hint::Starknet(StarknetHint::Cheatcode {
        selector,
        input_start: ResOperand::Deref(ap(0)),
        input_end: ResOperand::Deref(ap(1)),
        output_start: ap(2),
        output_end: ap(3),
    }));
    let mut p = processor(runner, state);
    p.execute_hint(&mut vm, &mut ExecutionScopes::new(), &hint)?;
    *state = p.starknet_state;
    let start = vm.get_relocatable((frame + 2usize)?)?;
    let end = vm.get_relocatable((frame + 3usize)?)?;
    let mut c = Cursor { vm: &vm, at: start };
    (0..(end - start)?).map(|_| c.word()).collect()
}

/// The fields of block and transaction that upstream lets a test set. The others stay empty.
pub fn context(runner: &SierraCasmRunner, state: &mut StarknetState, spec: &Value) -> Result<()> {
    let tx = spec["tx"].as_object().context("missing tx")?;
    for (name, value) in tx {
        let values = if value.is_array() { felts(value)? } else { vec![felt(value)?] };
        command(runner, state, name, &values)?;
    }
    for pair in list(spec, "blocks")? {
        command(runner, state, "set_block_hash", &felts(pair)?)?;
    }
    Ok(())
}

/// Set the contract that acts and its caller.
pub fn invocation(
    runner: &SierraCasmRunner,
    state: &mut StarknetState,
    address: Felt,
    caller: Felt,
) -> Result<()> {
    command(runner, state, "set_contract_address", &[address])?;
    command(runner, state, "set_caller_address", &[caller])?;
    Ok(())
}

/// Execute one request, `[name, gas, args]`, with every argument given as a list of words.
fn request(runner: &SierraCasmRunner, state: &mut StarknetState, call: &Value) -> Result<Value> {
    let name = call[0].as_str().context("expected a name")?;
    let (inputs, _) = layout(name)?;
    let args = call[2].as_array().context("expected arguments")?;
    ensure!(args.len() == inputs.len(), "wrong number of arguments for {name}");
    let mut vm = machine();
    let start = vm.add_memory_segment();
    vm.insert_value(start, Felt::from_bytes_be_slice(name.as_bytes()))?;
    vm.insert_value((start + 1usize)?, felt(&call[1])?)?;
    let mut at = (start + 2usize)?;
    for (kind, arg) in inputs.chars().zip(args) {
        let values = felts(arg)?;
        if kind == 's' {
            let (from, to) = segment(&mut vm, &values)?;
            vm.insert_value(at, from)?;
            vm.insert_value((at + 1usize)?, to)?;
            at = (at + 2usize)?;
        } else {
            ensure!(values.len() == 1, "expected one word");
            vm.insert_value(at, values[0])?;
            at = (at + 1usize)?;
        }
    }
    let frame = vm.get_ap();
    vm.insert_value(frame, start)?;
    let hint: Box<dyn Any> =
        Box::new(Hint::Starknet(StarknetHint::SystemCall { system: ResOperand::Deref(ap(0)) }));
    let mut p = processor(runner, state);
    p.execute_hint(&mut vm, &mut ExecutionScopes::new(), &hint)?;
    *state = p.starknet_state;
    event(&vm, start)
}

/// Execute requests one after another as the present contract.
pub fn direct(
    runner: &SierraCasmRunner,
    state: &mut StarknetState,
    calls: &[Value],
) -> Result<Vec<Value>> {
    calls.iter().map(|c| request(runner, state, c)).collect()
}

/// Upstream's processor, with a record of the system calls of the first frame.
pub struct Recorder<'a> {
    inner: CairoHintProcessor<'a>,
    pub events: Vec<Value>,
}

impl Recorder<'_> {
    pub fn into_state(self) -> StarknetState {
        self.inner.starknet_state
    }
}

/// A recorder for a program with these hints.
pub fn recorder<'a>(
    runner: &'a SierraCasmRunner,
    mut state: StarknetState,
    names: UnorderedHashMap<String, Hint>,
) -> Recorder<'a> {
    let mut inner = processor(runner, &mut state);
    inner.string_to_hint = names;
    Recorder { inner, events: vec![] }
}

impl HintProcessorLogic for Recorder<'_> {
    fn execute_hint(
        &mut self,
        vm: &mut VirtualMachine,
        scopes: &mut ExecutionScopes,
        data: &Box<dyn Any>,
    ) -> Result<(), HintError> {
        let at = match data.downcast_ref::<Hint>() {
            Some(Hint::Starknet(StarknetHint::SystemCall { system })) => {
                Some(extract_relocatable(vm, system)?)
            }
            Some(Hint::Starknet(StarknetHint::Cheatcode { .. })) => {
                return Err(HintError::CustomHint("test command inside a contract".into()));
            }
            _ => None,
        };
        self.inner.execute_hint(vm, scopes, data)?;
        if let Some(at) = at {
            let row = event(vm, at)
                .map_err(|e| HintError::CustomHint(format!("{e:#}").into_boxed_str()))?;
            self.events.push(row);
        }
        Ok(())
    }

    fn compile_hint(
        &self,
        code: &str,
        ap: &ApTracking,
        ids: &HashMap<String, usize>,
        refs: &[HintReference],
        scopes: &[String],
        constants: Arc<HashMap<String, Felt>>,
    ) -> Result<Box<dyn Any>, VirtualMachineError> {
        self.inner.compile_hint(code, ap, ids, refs, scopes, constants)
    }
}

impl ResourceTracker for Recorder<'_> {
    fn consumed(&self) -> bool {
        self.inner.consumed()
    }
    fn consume_step(&mut self) {
        self.inner.consume_step()
    }
    fn get_n_steps(&self) -> Option<usize> {
        self.inner.get_n_steps()
    }
    fn run_resources(&self) -> &RunResources {
        self.inner.run_resources()
    }
}

impl StarknetHintProcessor for Recorder<'_> {
    fn take_starknet_state(&mut self) -> StarknetState {
        self.inner.take_starknet_state()
    }
    fn take_syscalls_used_resources(&mut self) -> StarknetExecutionResources {
        self.inner.take_syscalls_used_resources()
    }
}

/// Run a function with upstream's entry code, exactly as a call from a contract does. With `span` its
/// result is the list that it points to, which is the case for every contract entry. The memory of the
/// run comes last. Cells that were not written are empty.
pub fn entry(
    runner: &SierraCasmRunner,
    f: &Function,
    args: Vec<Arg>,
    gas: usize,
    state: StarknetState,
    span: bool,
) -> Result<(Value, StarknetState, Vec<Option<Felt>>)> {
    let (inner, ctx) = runner.prepare_starknet_context(f, args, Some(gas), state)?;
    let mut recorder = Recorder { inner, events: vec![] };
    let run = runner.run_function_with_prepared_starknet_context(f, &mut recorder, ctx)?;
    let (ending, data) = match run.value {
        RunResultValue::Panic(data) => ("panicked", data),
        RunResultValue::Success(value) if !span => ("returned", value),
        RunResultValue::Success(value) => {
            let [start, end] = value.as_slice() else { bail!("expected one span") };
            let place = |x: &Felt| -> Result<usize> { Ok(usize::try_from(x.to_biguint())?) };
            let cells = run.memory.get(place(start)?..place(end)?).context("bad result span")?;
            let data = cells.iter().copied().collect::<Option<Vec<_>>>().context("empty cell")?;
            ("returned", data)
        }
    };
    let left = run.gas_counter.context("no gas counter")?.to_string();
    let row =
        json!({ "calls": recorder.events, "ending": ending, "data": words(&data), "left": left });
    Ok((row, run.starknet_state, run.memory))
}

fn permuted(x: &[Felt]) -> Vec<Felt> {
    let mut state = [x[0], x[1], x[2]];
    Poseidon::hades_permutation(&mut state);
    state.to_vec()
}

fn bits(x: &[Felt]) -> Vec<Felt> {
    let (a, b) = (x[0].to_biguint(), x[1].to_biguint());
    [&a & &b, &a ^ &b, &a | &b].map(Felt::from).to_vec()
}

/// Write the results that a program did not read. The VM leaves such cells empty and a proof has them.
/// A record is completed only if a result that was read agrees with it. The end of the last record of a
/// segment is lost, because the VM starts the next segment there.
pub fn complete(memory: &mut [Option<Felt>]) {
    for (inputs, f) in [(3, permuted as fn(&[Felt]) -> Vec<Felt>), (2, bits)] {
        for at in 0..memory.len().saturating_sub(inputs + 2) {
            let (x, y) = memory[at..at + inputs + 3].split_at(inputs);
            if y.iter().all(Option::is_some) || y.iter().all(Option::is_none) {
                continue;
            }
            let Some(x) = x.iter().copied().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let z = f(&x);
            if y.iter().zip(&z).all(|(a, b)| a.is_none_or(|a| a == *b)) {
                memory[at + inputs..at + inputs + 3]
                    .copy_from_slice(&z.into_iter().map(Some).collect::<Vec<_>>());
            }
        }
    }
}

/// Every place of a memory where a hash follows its inputs. The hash is computed here again, so each row
/// is true whatever the memory holds.
pub fn hashes(memory: &[Option<Felt>]) -> Value {
    let window = |w: &[Option<Felt>]| w.iter().copied().collect::<Option<Vec<Felt>>>();
    let (mut pedersen, mut poseidon) = (BTreeSet::new(), BTreeSet::new());
    for w in memory.windows(3).filter_map(window) {
        // Results are large. This leaves out most of the memory before a hash is computed.
        if w[2] > Felt::from(u128::MAX) && Pedersen::hash(&w[0], &w[1]) == w[2] {
            pedersen.insert(w);
        }
    }
    for w in memory.windows(6).filter_map(window) {
        if w[3..].iter().any(|x| *x > Felt::from(u128::MAX)) && permuted(&w[..3]) == w[3..] {
            poseidon.insert(w);
        }
    }
    let table = |t: BTreeSet<Vec<Felt>>| t.iter().map(|w| words(w)).collect::<Vec<_>>();
    json!({ "pedersen": table(pedersen), "poseidon": table(poseidon) })
}

/// The final state, as far as upstream shows it: cells, classes, events and messages by contract.
pub fn world(runner: &SierraCasmRunner, state: &mut StarknetState, watch: &Value) -> Result<Value> {
    let (mut cells, mut classes, mut events, mut messages) = (vec![], vec![], vec![], vec![]);
    let ask = |state: &mut StarknetState, name: &str, args: Value| -> Result<Value> {
        let row = request(runner, state, &json!([name, "1000000", args]))?;
        ensure!(row[4] == "done", "cannot read the final state");
        Ok(row[5][0][0].clone())
    };
    for a in list(watch, "addresses")? {
        invocation(runner, state, felt(a)?, Felt::ZERO)?;
        classes.push(json!([a, ask(state, "GetClassHashAt", json!([[a]]))?]));
        for k in list(watch, "keys")? {
            cells.push(json!([a, k, ask(state, "StorageRead", json!([["0"], [k]]))?]));
        }
        for (name, out) in [("pop_log", &mut events), ("pop_l2_to_l1_message", &mut messages)] {
            let mut rows = vec![];
            loop {
                let row = command(runner, state, name, &[felt(a)?])?;
                if row.is_empty() {
                    break;
                }
                rows.push(words(&row));
            }
            out.push(json!([a, rows]));
        }
    }
    Ok(json!({ "cells": cells, "classes": classes, "events": events, "messages": messages }))
}
