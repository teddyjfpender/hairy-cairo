//! Replay a Cairo PIE with the pinned upstream VM and write the complete unrelocated
//! instruction trace. tools/check_os_replay.py separately reads the supplied memory.
use cairo_vm::cairo_run::{CairoRunConfig, cairo_run_pie};
use cairo_vm::hint_processor::builtin_hint_processor::builtin_hint_processor_definition::BuiltinHintProcessor;
use cairo_vm::types::layout_name::LayoutName;
use cairo_vm::vm::runners::{cairo_pie::CairoPie, cairo_runner::RunResources};
use std::io::{self, BufWriter, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let path = args.next().ok_or("usage: os-replay PIE.zip")?;
    if args.next().is_some() {
        return Err("usage: os-replay PIE.zip".into());
    }
    let pie = CairoPie::read_zip_file(path.as_ref())?;
    let steps = pie.execution_resources.n_steps;
    let cfg = CairoRunConfig {
        trace_enabled: true,
        relocate_trace: false,
        layout: LayoutName::all_cairo,
        secure_run: Some(true),
        ..Default::default()
    };
    let mut hints = BuiltinHintProcessor::new(Default::default(), RunResources::new(steps));
    let runner = cairo_run_pie(&pie, &cfg, &mut hints)?;
    let trace = runner.get_relocatable_trace()?;
    if trace.len() != steps {
        return Err("the trace length differs from the PIE".into());
    }
    let mut out = BufWriter::new(io::stdout().lock());
    for step in trace {
        for word in [
            usize::try_from(step.pc.segment_index)?,
            step.pc.offset,
            step.ap,
            step.fp,
        ] {
            out.write_all(&u64::try_from(word)?.to_le_bytes())?;
        }
    }
    out.flush()?;
    Ok(())
}
