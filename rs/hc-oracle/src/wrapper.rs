//! The code upstream puts around a program for a proof: the executable entry header.
//!
//! Upstream's `create_entry_code_from_params` (`cairo-lang-runnable-utils`) calls the entry
//! function, checks the segment arena it returned (`validate_segment_arena`) and passes on the
//! builtin pointers. The header is no part of the CASM artifact that `hc-check` certifies, so
//! this module writes it out for `tools/check_arena_validation.py`, which compares it with the
//! code `HairyCairoSpec.Refine.ArenaCheck` is about.

use anyhow::{Result, ensure};
use cairo_lang_runnable_utils::builder::{EntryCodeConfig, RunnableBuilder};
use cairo_lang_sierra::extensions::NamedType;
use cairo_lang_sierra::extensions::array::ArrayType;
use cairo_lang_sierra::extensions::segment_arena::SegmentArenaType;
use cairo_lang_sierra::program::{Function, Program};
use serde::Serialize;

use crate::casm::PlacedInstruction;

/// An assembled executable: header, program and footer.
#[derive(Debug, Serialize)]
pub struct Executable {
    /// `hc-test/executable/v1`.
    pub format: &'static str,
    /// Producer and version, e.g. `cairo-lang 2.22.0`.
    pub producer: String,
    /// Every word, as signed decimal integers.
    pub bytecode: Vec<String>,
    /// Instructions of the header. The program starts behind the last one.
    pub header: Vec<PlacedInstruction>,
    /// Where the entry function returns the segment arena: `[ap - arena]` after the call, by the
    /// types of its signature. Absent if it has none.
    pub arena: Option<i16>,
}

/// Requires the signature of an executable, `(Span<felt252>, Array<felt252>) -> Array<felt252>`.
/// Upstream indexes the last two parameters and panics on other signatures.
pub(crate) fn executable_signature(builder: &RunnableBuilder, function: &Function) -> Result<()> {
    let params = builder.generic_id_and_size_from_concrete(&function.signature.param_types);
    let explicit: Vec<_> = params
        .iter()
        .filter(|(ty, _)| builder.is_user_arg_type(ty))
        .map(|(_, size)| *size)
        .collect();
    ensure!(
        explicit == [2, 2] && params.last().is_some_and(|(ty, _)| ty == &ArrayType::ID),
        "{} does not have the signature of an executable",
        function.id
    );
    Ok(())
}

/// Assembles `program` with upstream's executable wrapper around `entry`, without gas. The entry
/// must have the signature of an executable, `(Span<felt252>, Array<felt252>) -> Array<felt252>`.
pub fn executable(program: &Program, entry: &str) -> Result<Executable> {
    let builder = RunnableBuilder::new(program.clone(), None)?;
    let function = builder.find_function(entry)?;
    executable_signature(&builder, function)?;
    let returns = builder.generic_id_and_size_from_concrete(&function.signature.ret_types);
    let arena = returns
        .iter()
        .position(|(ty, _)| ty == &SegmentArenaType::ID)
        .map(|at| returns[at..].iter().map(|(_, size)| size).sum());
    let config = EntryCodeConfig::executable(false, None);
    let info = builder.create_wrapper_info(function, config.clone())?;
    let (assembled, _) = builder.assemble_function_program(function, config)?;
    let mut pc = 0;
    let header = info
        .header
        .iter()
        .map(|instruction| {
            let placed = PlacedInstruction {
                pc,
                size: instruction.body.op_size(),
                text: instruction.to_string(),
                hints: instruction.hints.iter().map(|hint| format!("{hint:?}")).collect(),
            };
            pc += placed.size;
            placed
        })
        .collect();
    Ok(Executable {
        format: "hc-test/executable/v1",
        producer: format!("cairo-lang {}", crate::UPSTREAM_VERSION),
        bytecode: assembled.bytecode.iter().map(ToString::to_string).collect(),
        header,
        arena,
    })
}
