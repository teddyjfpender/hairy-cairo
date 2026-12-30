//! Several contract entries in one run of the VM, called by a small program that treats the builtin
//! pointers as the conditions O1 to O6 of docs/spec/02-trust-base.md ask. It is NOT the Starknet
//! operating system. It gives tools/check_contract_class.py one memory with a whole chain of calls.
//!
//! The first range-check cells are its own: cell 0 holds the length of the part of the contracts, and
//! cell `1 + count * i + k` the number of instances that call `i` used of segment `k`.
use super::*;
use cairo_lang_casm::{casm_extend, inline::CasmContext, instructions::Instruction};
use cairo_lang_runnable_utils::builder::{RunnableBuilder, create_code_footer};
use cairo_lang_runner::casm_run::run_function;
use cairo_lang_runner::{build_hints_dict, initialize_vm};
use cairo_vm::types::builtin_name::BuiltinName;
use cairo_vm::types::relocatable::Relocatable;
use cairo_vm::vm::errors::cairo_run_errors::CairoRunError;
use cairo_vm::vm::vm_core::VirtualMachine;

/// Types of builtin pointers in the order of the VM, with the cells of an instance.
const SEGMENTS: [(&str, BuiltinName, i32); 8] = [
    ("Pedersen", BuiltinName::pedersen, 3),
    ("RangeCheck", BuiltinName::range_check, 1),
    ("Bitwise", BuiltinName::bitwise, 5),
    ("EcOp", BuiltinName::ec_op, 7),
    ("Poseidon", BuiltinName::poseidon, 6),
    ("RangeCheck96", BuiltinName::range_check96, 1),
    ("AddMod", BuiltinName::add_mod, 7),
    ("MulMod", BuiltinName::mul_mod, 7),
];
const PLAIN: usize = 6;
const RANGE: usize = 1;

/// One entry to call.
struct Entry {
    /// Offset of the function in the code of the class.
    offset: usize,
    /// The segment of each builtin parameter, in the order of the signature.
    builtins: Vec<usize>,
    calldata: Vec<Felt>,
    gas: i32,
}

/// Places in the frame of the calling program: the arguments of `main` are below `fp`, then come the
/// System pointer, two calldata pointers for each call, the pointers after each call, and the start of
/// the part of the contracts.
struct Frame {
    calls: usize,
    count: usize,
}

impl Frame {
    fn given(&self, k: usize) -> i16 {
        k as i16 - 2 - self.count as i16
    }
    fn data(i: usize) -> i16 {
        1 + 2 * i as i16
    }
    /// The pointer after call `i`. The last place is that of the System pointer.
    fn after(&self, i: usize, k: usize) -> i16 {
        (1 + 2 * self.calls + i * (self.count + 1) + k) as i16
    }
    fn split(&self) -> i16 {
        self.after(self.calls, 0)
    }
    fn before(&self, i: usize, k: usize) -> i16 {
        match (i, k) {
            (0, n) if n == self.count => 0,
            (0, RANGE) => self.split(),
            (0, _) => self.given(k),
            _ => self.after(i - 1, k),
        }
    }
}

/// The calling program for code that starts at `code`, and the offset of each call.
fn header(entries: &[Entry], code: usize, count: usize) -> (CasmContext, Vec<usize>) {
    let frame = Frame { calls: entries.len(), count };
    let (range, split) = (frame.given(RANGE), frame.split());
    let (mut ctx, mut calls) = (CasmContext::default(), vec![]);
    let locals = i32::from(split) + 1;
    let own = (1 + count * entries.len()) as i32;
    casm_extend! { ctx,
        ap += locals;
        [fp + split] = [fp + range] + own;
    }
    for (i, entry) in entries.iter().enumerate() {
        for k in &entry.builtins {
            let from = frame.before(i, *k);
            casm_extend! { ctx, [ap] = [fp + from], ap++; }
        }
        let (gas, system, data) = (entry.gas, frame.before(i, count), Frame::data(i));
        casm_extend! { ctx,
            [ap] = gas, ap++;
            [ap] = [fp + system], ap++;
            [ap] = [fp + data], ap++;
            [ap] = [fp + (data + 1)], ap++;
        }
        calls.push(ctx.current_code_offset);
        let target = (code + entry.offset) as i32 - ctx.current_code_offset as i32;
        casm_extend! { ctx, call rel target; }
        // The results are the same builtins, gas, System and three cells.
        let width = entry.builtins.len() as i16 + 5;
        for k in 0..=count {
            let (old, new) = (frame.before(i, k), frame.after(i, k));
            let place = match entry.builtins.iter().position(|b| *b == k) {
                Some(at) => Some(at as i16),
                None => (k == count).then_some(width - 4),
            };
            if let Some(at) = place {
                let back = width - at;
                casm_extend! { ctx, [fp + new] = [ap - back]; }
            } else {
                casm_extend! { ctx, [fp + new] = [fp + old]; }
            }
        }
        // `validate_builtin`: the advance is a range-checked number of instances.
        for (k, (_, _, size)) in SEGMENTS.into_iter().take(count).enumerate() {
            let (old, new) = (frame.before(i, k), frame.after(i, k));
            let cell = (1 + i * count + k) as i16;
            casm_extend! { ctx,
                [fp + new] = [ap] + [fp + old], ap++;
                [ap - 1] = [ap] * size, ap++;
                [ap - 1] = [[fp + range] + cell];
            }
        }
    }
    // The end of `main` of the operating system: the pointer moved, and the first cell is the length of
    // the part of the contracts.
    let last = frame.after(entries.len() - 1, RANGE);
    casm_extend! { ctx,
        [fp + last] = [ap] + [fp + range], ap++;
        jmp rel 4 if [ap - 1] != 0;
        [fp + last] = [fp + last] + 1;
        [fp + last] = [ap] + [fp + split], ap++;
        [ap - 1] = [[fp + range] + 0];
        ret;
    }
    (ctx, calls)
}

/// Run the entries in `calls` one after another as the present contract.
pub fn run(
    class: &Class,
    runner: &SierraCasmRunner,
    state: StarknetState,
    calls: &[Value],
) -> Result<(Value, StarknetState)> {
    ensure!(!calls.is_empty(), "an empty chain");
    let builder = RunnableBuilder::new(class.program.clone(), Some(class.config()))?;
    let statements = &builder.casm_program().debug_info.sierra_statement_info;
    let entry = |call: &Value| -> Result<Entry> {
        let f = class.function(class.entry(&call["entry"])?)?;
        let types = builder.generic_id_and_size_from_concrete(&f.signature.param_types);
        let mut builtins = vec![];
        for (t, _) in types.iter().take_while(|(t, _)| t.0 != "GasBuiltin") {
            let k = SEGMENTS.iter().position(|s| t.0 == s.0);
            builtins.push(k.with_context(|| format!("no segment for {}", t.0))?);
        }
        let gas = i32::try_from(number(&call["gas"])?)? - ENTRY_COST;
        ensure!(gas >= 0, "less gas than the entry charge");
        let offset = statements.get(f.entry_point.0).context("no such statement")?.start_offset;
        Ok(Entry { offset, builtins, calldata: felts(&call["calldata"])?, gas })
    };
    let entries = calls.iter().map(entry).collect::<Result<Vec<_>>>()?;
    // Keep the original six-pointer layout when no entry uses modular arithmetic.
    let modular = entries.iter().any(|e| e.builtins.iter().any(|k| *k >= PLAIN));
    let count = if modular { SEGMENTS.len() } else { PLAIN };
    ensure!(entries.len() <= (i16::MAX as usize - 1) / (count + 3), "chain frame too big");
    let size = header(&entries, 0, count).0.current_code_offset;
    let (ctx, places) = header(&entries, size, count);
    let instructions: &[Instruction] = &ctx.instructions;
    let code = builder.casm_program().assemble_ex(instructions, &create_code_footer());

    let prepare = |vm: &mut VirtualMachine| -> Result<(), Box<CairoRunError>> {
        initialize_vm(vm, code.bytecode.len())?;
        let frame = vm.get_ap();
        let put = |vm: &mut VirtualMachine, at: i16, pointer: Relocatable| {
            let at = Relocatable { offset: frame.offset + at as usize, ..frame };
            vm.insert_value(at, pointer).map_err(|e| Box::new(CairoRunError::from(e)))
        };
        let system = vm.add_memory_segment();
        put(vm, 0, system)?;
        for (i, e) in entries.iter().enumerate() {
            let start = vm.add_memory_segment();
            for (j, x) in e.calldata.iter().enumerate() {
                let at = Relocatable { offset: j, ..start };
                vm.insert_value(at, *x).map_err(|e| Box::new(CairoRunError::from(e)))?;
            }
            put(vm, Frame::data(i), start)?;
            put(vm, Frame::data(i) + 1, Relocatable { offset: e.calldata.len(), ..start })?;
        }
        Ok(())
    };
    let (hints, names) = build_hints_dict(&code.hints);
    let mut recorder = observe::recorder(runner, state, names);
    let builtins = SEGMENTS.iter().take(count).map(|s| s.1).collect();
    let done = run_function(code.bytecode.iter(), builtins, prepare, &mut recorder, hints)?;

    let (mut memory, trace) = (done.memory, done.relocated_trace);
    let mut rows = vec![];
    for at in places {
        // The program is loaded at address 1.
        let call = trace.iter().position(|e| e.pc == 1 + at).context("no call")?;
        let back = trace.iter().find(|e| e.pc == 1 + at + 2).context("no return")?;
        let cell = |a: usize| memory.get(a).copied().flatten().context("empty cell");
        let place = |a: usize| -> Result<usize> { Ok(usize::try_from(cell(a)?.to_biguint())?) };
        let data = (place(back.ap - 2)?..place(back.ap - 1)?).map(cell);
        let ending = if cell(back.ap - 3)? == Felt::ZERO { "returned" } else { "panicked" };
        rows.push(json!({
            "fp": trace[call + 1].fp, "ending": ending,
            "data": words(&data.collect::<Result<Vec<_>>>()?), "left": cell(back.ap - 5)?.to_string(),
        }));
    }
    observe::complete(&mut memory);
    let row = json!({
        "chain": rows, "calls": recorder.events, "base": 1 + size, "own": 1 + count * entries.len(),
        "hashes": observe::hashes(&memory),
        "memory": memory.iter().map(|c| c.map(|v| v.to_string())).collect::<Vec<_>>(),
    });
    Ok((row, recorder.into_state()))
}
