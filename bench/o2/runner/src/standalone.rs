//! Fixed-input standalone executable for a *replayed* one-argument benchmark.
//! The wrapper binds both the input and the expected result in public code.
//! It never passes arbitrary CASM off as a Cairo executable.
use super::{function_name, instruction_from_json, load};
use anyhow::{Context, Result, ensure};
use cairo_lang_casm::{assembler::AssembledCairoProgram, casm};
use cairo_lang_runnable_utils::builder::{RunnableBuilder, create_code_footer};
use num_bigint::BigInt;
use serde_json::{Value, json};
use std::path::PathBuf;

pub(super) fn export(
    path: PathBuf,
    ir: PathBuf,
    arg: u32,
    expected: String,
    out: PathBuf,
) -> Result<()> {
    let program = load(&path)?;
    let builder = RunnableBuilder::new(program.clone(), None)?;
    let mut mains = program
        .funcs
        .iter()
        .filter(|f| function_name(f).ends_with("::main"));
    let main = mains.next().context("missing main")?;
    ensure!(mains.next().is_none(), "ambiguous main");
    let types = |ids| {
        builder
            .generic_id_and_size_from_concrete(ids)
            .into_iter()
            .map(|(ty, n)| (ty.0.to_string(), n))
            .collect::<Vec<_>>()
    };
    let inputs = types(&main.signature.param_types);
    let outputs = types(&main.signature.ret_types);
    let felt = ("felt252".to_owned(), 1);
    let rc = ("RangeCheck".to_owned(), 1);
    let range = inputs == [rc.clone(), ("u32".to_owned(), 1)] && outputs == [rc, felt.clone()];
    ensure!(
        range || (inputs == [felt.clone()] && outputs == [felt]),
        "unsupported scalar ABI"
    );
    let answer = expected.parse::<BigInt>()?;
    let prime = (BigInt::from(1) << 251) + (BigInt::from(17) << 192) + 1;
    ensure!(
        answer >= BigInt::from(0) && answer < prime,
        "noncanonical result"
    );
    let doc: Value = serde_json::from_slice(&std::fs::read(ir)?)?;
    ensure!(
        doc["format"] == "o2-casm/v0" && doc.get("gas").is_none_or(|gas| gas == false),
        "expected unmetered IR"
    );
    ensure!(
        doc.get("constant_words").is_none() && builder.casm_program().consts_info.segments.is_empty(),
        "unmetered constant segments are not supported"
    );
    let mut entries = doc["functions"]
        .as_array()
        .context("functions")?
        .iter()
        .filter(|f| f["name"] == function_name(main));
    let entry = entries.next().context("missing entry")?["entry"]
        .as_u64()
        .context("bad entry")?;
    ensure!(
        entries.next().is_none() && entry == 0,
        "requires unique main at pc zero"
    );
    let code = doc["instructions"]
        .as_array()
        .context("instructions")?
        .iter()
        .map(instruction_from_json)
        .collect::<Result<Vec<_>>>()?;
    // As in Executable::new the first six words are ap += builtins, call rel 4,
    // jmp rel 0. The nested call skips its own two words, the two-word
    // expected-value assertion, output write, pointer advances and ret.
    // The official Cairo AIR requires a public output segment. Write
    // the actual return value and return all builtin pointers in order.
    let wrapper = if range {
        casm! {
            ap += 2; call rel 4; jmp rel 0;
            [ap] = [fp - 3], ap++;
            [ap] = (arg), ap++;
            call rel 9;
            [ap - 1] = (answer);
            [ap - 1] = [[fp - 4] + 0];
            [ap] = [fp - 4] + 1, ap++;
            [ap] = [ap - 3], ap++;
            ret;
        }
    } else {
        casm! {
            ap += 1; call rel 4; jmp rel 0;
            [ap] = (arg), ap++;
            call rel 8;
            [ap - 1] = (answer);
            [ap - 1] = [[fp - 3] + 0];
            [ap] = [fp - 3] + 1, ap++;
            ret;
        }
    };
    let mut assembly = AssembledCairoProgram {
        bytecode: vec![],
        hints: vec![],
    };
    let start = wrapper.current_code_offset;
    for inst in wrapper
        .instructions
        .into_iter()
        .chain(code)
        .chain(create_code_footer())
    {
        if !inst.hints.is_empty() {
            assembly
                .hints
                .push((assembly.bytecode.len(), inst.hints.clone()));
        }
        assembly.bytecode.extend(inst.assemble().encode());
    }
    ensure!(
        doc["code_size"] == assembly.bytecode.len() - start - 1,
        "changed code size"
    );
    let builtins = if range {
        vec!["output", "range_check"]
    } else {
        vec!["output"]
    };
    let artifact = json!({"program":assembly,
        "entrypoints":[{"kind":"Standalone","offset":0,"builtins":builtins}]});
    // Exercise the serialized envelope with the VM in proof mode before publication.
    let steps = validate(&artifact)?;
    println!("{}", json!({"vm_steps":steps}));
    use std::io::Write;
    std::fs::File::create_new(out)?.write_all(&serde_json::to_vec(&artifact)?)?;
    Ok(())
}

fn validate(artifact: &Value) -> Result<usize> {
    use cairo_lang_runner::{CairoHintProcessor, build_hints_dict};
    use cairo_vm::Felt252;
    use cairo_vm::cairo_run::{CairoRunConfig, cairo_run_program};
    use cairo_vm::serde::deserialize_program::ReferenceManager;
    use cairo_vm::types::{layout_name::LayoutName, program::Program};
    use cairo_vm::vm::runners::cairo_runner::RunResources;

    let assembled: AssembledCairoProgram = serde_json::from_value(artifact["program"].clone())?;
    let (hints, string_to_hint) = build_hints_dict(&assembled.hints);
    let program = Program::new_for_proof(
        serde_json::from_value(artifact["entrypoints"][0]["builtins"].clone())?,
        assembled
            .bytecode
            .into_iter()
            .map(|x| Felt252::from(x).into())
            .collect(),
        0,
        4,
        hints,
        ReferenceManager { references: vec![] },
        Default::default(),
        vec![],
        None,
    )?;
    let mut processor = CairoHintProcessor {
        runner: None,
        user_args: vec![],
        string_to_hint,
        starknet_state: Default::default(),
        run_resources: RunResources::new(10_000_000),
        syscalls_used_resources: Default::default(),
        no_temporary_segments: false,
        markers: vec![],
        panic_traceback: vec![],
    };
    let config = CairoRunConfig {
        layout: LayoutName::all_cairo_stwo,
        proof_mode: true,
        trace_enabled: true,
        disable_trace_padding: true,
        ..Default::default()
    };
    let runner = cairo_run_program(&program, &config, &mut processor)?;
    Ok(runner.get_execution_resources()?.n_steps)
}
