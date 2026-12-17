//! Cairo to Sierra, via the upstream front end.

use std::path::Path;

use anyhow::{Context, Result, anyhow};
use cairo_lang_compiler::db::{RootDatabase, validate_corelib};
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_compiler::project::setup_project;
use cairo_lang_compiler::{CompilerConfig, compile_prepared_db_program};
use cairo_lang_filesystem::db::init_dev_corelib;
use cairo_lang_filesystem::ids::CrateInput;
use cairo_lang_sierra::program::Program;

/// Compiles a single `.cairo` file (or a directory with `cairo_project.toml`) to Sierra with
/// human-readable identifiers.
pub fn cairo_to_sierra(path: &Path, corelib_src: &Path) -> Result<Program> {
    let mut db = RootDatabase::builder().build()?;
    init_dev_corelib(&mut db, corelib_src.to_path_buf());
    validate_corelib(&db)?;
    let crates = setup_project(&mut db, path)
        .map_err(|err| anyhow!("{err:?}"))
        .with_context(|| format!("setting up project {}", path.display()))?;
    let mut diagnostics = String::new();
    let result = compile_prepared_db_program(
        &db,
        CrateInput::into_crate_ids(&db, crates),
        CompilerConfig {
            diagnostics_reporter: DiagnosticsReporter::write_to_string(&mut diagnostics),
            replace_ids: true,
            ..CompilerConfig::default()
        },
    );
    result.map_err(|err| anyhow!("{err}\n{diagnostics}"))
}
