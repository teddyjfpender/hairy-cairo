//! Cairo to Sierra, via the upstream front end.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, ensure};
use cairo_lang_compiler::db::{RootDatabase, validate_corelib};
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_compiler::project::setup_project;
use cairo_lang_compiler::{CompilerConfig, compile_prepared_db_program};
use cairo_lang_filesystem::cfg::{Cfg, CfgSet};
pub use cairo_lang_filesystem::db::Edition;
use cairo_lang_filesystem::db::{CrateConfiguration, FilesGroup, init_dev_corelib};
use cairo_lang_filesystem::ids::{CrateId, CrateInput, Directory, FileLongId, SmolStrId};
use cairo_lang_filesystem::{override_file_content, set_crate_config};
use cairo_lang_sierra::program::Program;
use cairo_lang_utils::Intern;

/// Where a single `.cairo` file is mounted. Upstream embeds source locations in some debug names
/// (closure types, `{closure@<path>:<line>:<col>: ...}`); mounting every file at the same
/// virtual directory keeps the Sierra independent of where the checkout lives.
pub const VIRTUAL_ROOT: &str = "/hc-oracle";

/// Compiles a single `.cairo` file (mounted at [`VIRTUAL_ROOT`]) or a directory with
/// `cairo_project.toml` to Sierra with human-readable identifiers.
pub fn cairo_to_sierra(path: &Path, corelib_src: &Path) -> Result<Program> {
    cairo_to_sierra_with(path, corelib_src, true)
}

/// [`cairo_to_sierra`]; without `gas`, compiled as upstream `cairo-run` does without
/// `--available-gas`: no automatic `withdraw_gas` and `cfg(gas: "disabled")`
/// (`cairo-lang-compiler-2.22.0/src/db.rs` `skip_auto_withdraw_gas`).
pub fn cairo_to_sierra_with(path: &Path, corelib_src: &Path, gas: bool) -> Result<Program> {
    let settings = Settings { gas, ..Settings::default() };
    compile(path, corelib_src, &settings).map(|(program, _)| program)
}

/// How to read a program. The default is what `cairo-compile` does: a gas counter, no warnings and
/// the first edition.
#[derive(Debug, Clone, Copy)]
pub struct Settings {
    /// Withdraw gas automatically.
    pub gas: bool,
    /// Compile a program that has warnings, as `cairo-compile --allow-warnings` does.
    pub allow_warnings: bool,
    /// The edition of a single file. A directory names its own editions.
    pub edition: Option<Edition>,
}

impl Default for Settings {
    fn default() -> Self {
        Self { gas: true, allow_warnings: false, edition: None }
    }
}

/// The edition that a manifest calls `name`.
pub fn edition(name: &str) -> Result<Edition> {
    serde_json::from_value(name.into()).map_err(|_| {
        anyhow!("unknown edition {name}. Use 2023_01, 2023_10, 2023_11, 2024_07 or 2025_12")
    })
}

/// Compiles to Sierra, and returns the text of the allowed warnings too.
pub fn compile(path: &Path, corelib_src: &Path, settings: &Settings) -> Result<(Program, String)> {
    let mut builder = RootDatabase::builder();
    if !settings.gas {
        builder.skip_auto_withdraw_gas().with_cfg(CfgSet::from_iter([Cfg::kv("gas", "disabled")]));
    }
    let mut db = builder.build()?;
    init_dev_corelib(&mut db, corelib_src.to_path_buf());
    validate_corelib(&db)?;
    let crates = if path.is_file() {
        vec![mount_edition(&mut db, path, settings.edition.unwrap_or_default())?]
    } else {
        ensure!(settings.edition.is_none(), "the project file names the edition of a project");
        setup_project(&mut db, path)
            .map_err(|err| anyhow!("{err:?}"))
            .with_context(|| format!("setting up project {}", path.display()))?
    };
    let mut diagnostics = String::new();
    let mut reporter = DiagnosticsReporter::write_to_string(&mut diagnostics);
    if settings.allow_warnings {
        reporter = reporter.allow_warnings();
    }
    let result = compile_prepared_db_program(
        &db,
        CrateInput::into_crate_ids(&db, crates),
        CompilerConfig {
            diagnostics_reporter: reporter,
            replace_ids: true,
            ..CompilerConfig::default()
        },
    );
    if path.is_file() {
        // Name the file as the caller did, not the place where it is mounted.
        let file = path.file_name().unwrap_or_default().to_string_lossy();
        let mounted = format!("--> {VIRTUAL_ROOT}/{file}:");
        diagnostics = diagnostics.replace(&mounted, &format!("--> {}:", path.display()));
    }
    match result {
        Ok(program) => Ok((program, diagnostics)),
        Err(err) => Err(anyhow!("{err}\n{diagnostics}")),
    }
}

/// Upstream's `setup_single_file_project` (`cairo-lang-compiler-2.22.0/src/project.rs`) with the
/// crate rooted at [`VIRTUAL_ROOT`] and the file's content supplied as an override.
pub(crate) fn mount_single_file(db: &mut RootDatabase, path: &Path) -> Result<CrateInput> {
    mount_edition(db, path, Edition::default())
}

fn mount_edition(db: &mut RootDatabase, path: &Path, edition: Edition) -> Result<CrateInput> {
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|_| path.extension().is_some_and(|e| e == "cairo"))
        .ok_or_else(|| anyhow!("{} is not a .cairo file", path.display()))?
        .to_owned();
    let source =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let root = PathBuf::from(VIRTUAL_ROOT);

    let crate_id = CrateId::plain(db, SmolStrId::from(db, stem.as_str()));
    let mut config = CrateConfiguration::default_for_root(Directory::Real(root.clone()));
    config.settings.edition = edition;
    set_crate_config!(db, crate_id, Some(config));
    let lib = FileLongId::OnDisk(root.join("lib.cairo")).intern(db);
    override_file_content!(db, lib, Some(format!("mod {stem};").into()));
    let file = FileLongId::OnDisk(root.join(format!("{stem}.cairo"))).intern(db);
    override_file_content!(db, file, Some(source.into()));
    let crate_id = CrateId::plain(db, SmolStrId::from(db, stem.as_str()));
    Ok(crate_id.long(db).clone().into_crate_input(db))
}
