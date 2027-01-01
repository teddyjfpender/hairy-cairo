//! The storage layout of contracts, read from their source (`hc-meta/storage/v1`), for `hc upgrade-check`.
//!
//! The pinned upstream compiler resolves all names, types and impls. Nothing is searched in the text of a
//! file. What this module does not understand is `unknown` and has a reason.

mod code;
mod errors;
mod known;
mod project;
mod rivals;
mod shape;
mod stored;
mod variables;

use std::path::Path;

use anyhow::{Context, Result};
use cairo_lang_compiler::CompilerConfig;
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_defs::ids::TopLevelLanguageElementId;
use cairo_lang_filesystem::ids::CrateInput;
use cairo_lang_starknet::compile::compile_prepared_db;
use cairo_lang_starknet::contract::{ContractDeclaration, find_contracts};
use serde_json::{Value, json};

use self::project::Project;
use self::variables::Reader;

/// Format tag of [`layouts`].
pub const STORAGE_FORMAT: &str = "hc-meta/storage/v1";
/// Lines of a compiler message in the answer.
const MESSAGE: usize = 12;

/// Read the project (`hc-meta/project/v1`), and write the layouts and the classes of its contracts into the
/// new directory `output`.
pub fn layouts(project: &Path, output: &Path) -> Result<()> {
    let text = std::fs::read(project).with_context(|| format!("reading {}", project.display()))?;
    let project: Project = serde_json::from_slice(&text).context("invalid project")?;
    let (db, crates) = project.load()?;
    let mut messages = String::new();
    let mut reporter = DiagnosticsReporter::write_to_string(&mut messages);
    reporter = reporter.allow_warnings().ignore_all_warnings().with_crates(&crates);
    let broken = reporter.check(&db);
    drop(reporter);
    std::fs::create_dir(output).with_context(|| format!("creating {}", output.display()))?;
    let ids = CrateInput::into_crate_ids(&db, crates);
    let all = find_contracts(&db, &ids);
    let path = |contract: &ContractDeclaration<'_>| contract.submodule_id.full_path(&db);
    let wanted = |contract: &&ContractDeclaration<'_>| project.wants(&path(contract));
    let chosen: Vec<&ContractDeclaration<'_>> = all.iter().filter(wanted).collect();
    let mut rows = vec![];
    let problem = broken.then(|| messages.lines().take(MESSAGE).collect::<Vec<_>>().join("\n"));
    let partial = broken && errors::harmless(&db, &project.inputs());
    for (at, contract) in chosen.iter().enumerate() {
        let mut row = if partial {
            // The compiler does not promise anything about a source with errors.
            let read = || Reader::new(&db, contract)?.variables();
            let found = std::panic::catch_unwind(std::panic::AssertUnwindSafe(read));
            match found {
                Ok(Ok(variables)) => {
                    json!({ "variables": variables, "problem": null, "class_problem": problem })
                }
                _ => json!({ "variables": null, "problem": problem }),
            }
        } else if broken {
            // A type that has an error can look like another one.
            json!({ "variables": null, "problem": problem })
        } else {
            let variables = Reader::new(&db, contract)?.variables()?;
            json!({ "variables": variables, "problem": null })
        };
        row["path"] = json!(path(contract));
        row["class"] = Value::Null;
        if !broken {
            let config = CompilerConfig {
                diagnostics_reporter: DiagnosticsReporter::ignoring()
                    .allow_warnings()
                    .with_crates(&[]),
                replace_ids: true,
                add_statements_code_locations: true,
                ..CompilerConfig::default()
            };
            match compile_prepared_db(&db, &[*contract], config) {
                Ok(classes) => {
                    let name = format!("{at}.contract_class.json");
                    let class = classes.first().context("no class")?;
                    std::fs::write(output.join(&name), serde_json::to_vec(class)?)?;
                    row["class"] = json!(name);
                }
                Err(error) => {
                    // The error is in another package, because the ones of the contracts have none.
                    let problem = format!("{error:#}");
                    if !errors::harmless(&db, &project.inputs()) {
                        row["variables"] = Value::Null;
                        row["problem"] = json!(problem);
                    }
                    row["class_problem"] = json!(problem);
                }
            }
        }
        rows.push(row);
    }
    let known = known::contracts(&db, &project.inputs());
    let answer = json!({
        "format": STORAGE_FORMAT, "cairo": crate::UPSTREAM_VERSION, "contracts": rows, "known": known,
        "problem": problem,
    });
    std::fs::write(output.join("layout.json"), serde_json::to_vec(&answer)?)?;
    Ok(())
}

/// Resolve free-function roots in a full Scarb unit. Never accept partial diagnostics here.
pub fn lowered_project(path: &Path, names: &[String]) -> Result<Value> {
    let project: Project = serde_json::from_slice(&std::fs::read(path)?)?;
    let (db, crates) = project.load()?;
    let mut messages = String::new();
    let mut reporter = DiagnosticsReporter::write_to_string(&mut messages)
        .allow_warnings()
        .ignore_all_warnings()
        .with_crates(&crates);
    let broken = reporter.check(&db);
    drop(reporter);
    anyhow::ensure!(!broken, "invalid project: {messages}");
    let main = crates.into_iter().find(|c| project.is_main(c)).context("missing main crate")?;
    crate::lowered::dump_db(&db, main, names)
}
