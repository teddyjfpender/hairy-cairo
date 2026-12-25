//! Cairo to Sierra for a program whose files the caller has read already.
//!
//! The input holds the text of every file, so the front end sees that text and never the disk. The files
//! are mounted at the paths that the input gives, and the Sierra does not depend on the place of
//! the program on this machine. The settings of a crate are upstream's own.
//!
//! Two things differ from [`crate::compile`]. Warnings do not stop the compilation, as in Scarb. And
//! `#[executable]` is accepted and has no effect: the wrapper that Scarb adds is not made.

use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::{Result, ensure};
use cairo_lang_compiler::db::{RootDatabase, validate_corelib};
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_compiler::{CompilerConfig, compile_prepared_db_program};
use cairo_lang_defs::plugin::{MacroPlugin, MacroPluginMetadata, PluginResult};
use cairo_lang_filesystem::cfg::{Cfg, CfgSet};
use cairo_lang_filesystem::db::{CrateConfiguration, CrateSettings, FilesGroup, init_dev_corelib};
use cairo_lang_filesystem::ids::{CrateInput, Directory, FileLongId, SmolStrId};
use cairo_lang_filesystem::{override_file_content, set_crate_config};
use cairo_lang_semantic::plugin::PluginSuite;
use cairo_lang_sierra::program::Program;
use cairo_lang_syntax::node::ast;
use cairo_lang_utils::Intern;
use salsa::Database;
use serde::{Deserialize, Serialize};

/// The name of the input format.
pub const FORMAT: &str = "hc-crates/v1";

/// The crates of a program. The first one is compiled, and the others are its dependencies.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Bundle {
    format: String,
    /// The options for `#[cfg(...)]` in every crate without its own.
    cfg: CfgSet,
    crates: Vec<Crate>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Crate {
    name: String,
    /// Tells apart two crates with one name.
    discriminator: Option<String>,
    settings: CrateSettings,
    /// Where the crate is mounted, with the first file as `lib.cairo`.
    root: PathBuf,
    /// The text of each file, by its path below the root.
    files: BTreeMap<PathBuf, String>,
}

/// One message of the front end, with the mounted path in its text.
#[derive(Debug, Serialize)]
pub struct Message {
    pub severity: String,
    pub code: Option<String>,
    pub text: String,
}

/// Accepts `#[executable]`, and does nothing.
#[derive(Debug, Default)]
struct Executable;

impl MacroPlugin for Executable {
    fn generate_code<'db>(
        &self,
        _db: &'db dyn Database,
        _item: ast::ModuleItem<'db>,
        _metadata: &MacroPluginMetadata<'_>,
    ) -> PluginResult<'db> {
        PluginResult::default()
    }

    fn declared_attributes<'db>(&self, db: &'db dyn Database) -> Vec<SmolStrId<'db>> {
        vec![SmolStrId::from(db, "executable")]
    }
}

fn mount(db: &mut RootDatabase, crates: Vec<Crate>) -> Result<Vec<CrateInput>> {
    let mut mounted = Vec::new();
    for Crate { name, discriminator, settings, root, files } in crates {
        ensure!(files.contains_key(&PathBuf::from("lib.cairo")), "{name} has no first file");
        let id = CrateInput::Real { name, discriminator };
        for (path, text) in files {
            let file = FileLongId::OnDisk(root.join(path)).intern(db);
            override_file_content!(db, file, Some(text.into()));
        }
        let config = CrateConfiguration { root: Directory::Real(root), settings, cache_file: None };
        let long = id.clone().into_crate_long_id(db).intern(db);
        set_crate_config!(db, long, Some(config));
        mounted.push(id);
    }
    ensure!(!mounted.is_empty(), "the input has no crate");
    Ok(mounted)
}

/// Compile the first crate. Without a program, one of the messages is an error.
pub fn compile(
    input: Bundle,
    corelib: PathBuf,
    gas: bool,
) -> Result<(Option<Program>, Vec<Message>)> {
    ensure!(input.format == FORMAT, "expected the format {FORMAT}, found {}", input.format);
    let mut plugins = PluginSuite::default();
    plugins.add_plugin::<Executable>();
    let mut builder = RootDatabase::builder();
    builder.with_default_plugin_suite(plugins);
    let mut cfg = input.cfg;
    if !gas {
        builder.skip_auto_withdraw_gas();
        cfg.insert(Cfg::kv("gas", "disabled"));
    }
    let mut db = builder.with_cfg(cfg).build()?;
    init_dev_corelib(&mut db, corelib);
    validate_corelib(&db)?;
    let mounted = mount(&mut db, input.crates)?;
    let mut messages = Vec::new();
    let reporter = DiagnosticsReporter::callback(|entry| {
        messages.push(Message {
            severity: entry.severity().to_string(),
            code: entry.error_code().map(|code| code.to_string()),
            text: entry.message().trim_end().to_owned(),
        });
    });
    let config = CompilerConfig {
        diagnostics_reporter: reporter
            .with_crates(&mounted)
            .with_ignore_warnings_crates(&mounted[1..])
            .allow_warnings(),
        replace_ids: true,
        ..CompilerConfig::default()
    };
    let main = CrateInput::into_crate_ids(&db, mounted[..1].to_vec());
    let result = compile_prepared_db_program(&db, main, config);
    let refused = messages.iter().any(|message| message.severity == "error");
    match result {
        Ok(program) => Ok((Some(program), messages)),
        // An error without a message is not an answer about the program.
        Err(_) if refused => Ok((None, messages)),
        Err(e) => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn run(main: &str, format: &str) -> Result<(Option<Program>, Vec<Message>)> {
        let settings = json!({"name": null, "edition": "2024_07", "version": null, "cfg_set": null,
                              "dependencies": {"b": {"discriminator": "1"}}});
        let input = json!({"format": format, "cfg": ["on"], "crates": [
            {"name": "a", "discriminator": null, "settings": settings, "root": "/a",
             "files": {"lib.cairo": main, "m.cairo": "pub fn one() -> u32 { b::ONE }"}},
            {"name": "b", "discriminator": "1", "settings": settings, "root": "/b",
             "files": {"lib.cairo": "pub const ONE: u32 = 1;\nfn unused() { let x = 1; }"}},
        ]});
        compile(serde_json::from_value(input)?, crate::corelib::resolve(None)?, false)
    }

    /// The text of the input is compiled, and nothing on the disk.
    #[test]
    fn a_program_of_two_crates() {
        let main = "mod m;\n#[cfg(on)]\n#[executable]\nfn f() -> u32 { let x = 5; m::one() }\n";
        let (program, messages) = run(main, FORMAT).expect("an answer");
        let program = program.expect("a program");
        let names: Vec<_> = program.funcs.iter().map(|f| f.id.to_string()).collect();
        assert_eq!(names, ["a::f", "a::m::one"]);
        // The other crate has a warning too, and it is not shown, as in Scarb.
        assert_eq!(messages.len(), 1);
        assert_eq!(
            (messages[0].severity.as_str(), messages[0].code.as_deref()),
            ("warning", Some("E0001"))
        );
        assert!(messages[0].text.contains("--> /a/lib.cairo:4:21"), "{}", messages[0].text);

        let (program, messages) = run("fn f() -> u32 { y }", FORMAT).expect("an answer");
        assert!(program.is_none() && messages[0].severity == "error");
        assert!(run(main, "hc-crates/v2").is_err());
    }
}
